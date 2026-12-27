"""Truco Online: servidor e página no mesmo arquivo.

    python main.py             inicia o site (porta em $PORT, padrão 8080)
    python main.py --selftest  testa as regras do jogo

Nada é gravado em disco. Hash, mesa e mensagens vivem só na memória e somem
quando a partida termina ou o jogador sai. IPs não são lidos nem registrados.
Como o estado fica na memória, rode apenas uma instância.
"""

import asyncio
import base64
import hashlib
import json
import os
import random
import re
import secrets
import sys
import time
import unicodedata
from collections import deque

from aiohttp import WSMsgType, web

# --------------------------------------------------------------------------
# Configuração
# --------------------------------------------------------------------------

TURN_SECONDS = 30        # tempo para jogar ou responder
RECONNECT_SECONDS = 60   # tolerância para quem caiu no meio da partida
READY_SECONDS = 5        # confirmação automática antes de abrir a mesa
TRICK_PAUSE = 1.8        # pausa para ver a vaza completa
HAND_PAUSE = 4.0         # pausa para ver o resultado da mão
BOT_WAIT = 45            # espera na fila antes de completar a mesa com bots
BOT_DELAY = (0.9, 2.0)   # quanto um bot "pensa" antes de agir
CHAT_LIMIT = 250
CHAT_HISTORY = 50
MAX_CONNECTIONS = 2000

# --------------------------------------------------------------------------
# Regras do truco paulista
# --------------------------------------------------------------------------

RANKS = "4567QJKA23"     # da mais fraca para a mais forte
SUITS = "oecp"           # ouros < espadas < copas < paus (só vale na manilha)
STAKES = [1, 3, 6, 9, 12]
STAKE_NAMES = {3: "TRUCO!", 6: "SEIS!", 9: "NOVE!", 12: "DOZE!"}
GOAL = 12

rng = random.SystemRandom()


class RuleError(Exception):
    """Jogada não permitida; o texto é mostrado ao jogador."""


def manilha_for(vira):
    return RANKS[(RANKS.index(vira[0]) + 1) % len(RANKS)]


def strength(card, manilha):
    """Força da carta. None é carta coberta, que perde de todas."""
    if card is None:
        return -1
    if card[0] == manilha:
        return 100 + SUITS.index(card[1])
    return RANKS.index(card[0])


def trick_winner(table, manilha):
    """Assento vencedor da vaza, ou None se as duplas empataram."""
    best = max(strength(card, manilha) for _, card in table)
    seats = [seat for seat, card in table if strength(card, manilha) == best]
    return seats[0] if len({seat % 2 for seat in seats}) == 1 else None


def hand_winner(tricks):
    """(decidida?, dupla). Cada vaza é 0, 1 ou None (empate).

    Empatou uma vaza, vale quem fez a primeira; empatou a primeira, vale quem
    fizer a próxima; três empates, ninguém pontua.
    """
    for team in (0, 1):
        if tricks.count(team) == 2:
            return True, team
    won = [team for team in tricks if team is not None]
    if len(tricks) >= 2 and won and None in tricks:
        return True, won[0]
    return len(tricks) == 3, None


class Game:
    """Partida completa, sem rede nem relógio. Assentos 0 e 2 contra 1 e 3.

    Fases: play, respond (truco pedido), eleven (mão de onze),
    trick_end, hand_end e over.
    """

    def __init__(self):
        self.score = [0, 0]
        self.dealer = rng.randrange(4)
        self.event = {"n": 0}
        self.winner = None
        self.forfeit_seat = None
        self.deal()

    def deal(self):
        deck = [rank + suit for rank in RANKS for suit in SUITS]
        rng.shuffle(deck)
        # Posições fixas: carta jogada vira False, e as outras não se movem.
        self.hands = [[deck.pop() for _ in range(3)] for _ in range(4)]
        self.vira = deck.pop()
        self.manilha = manilha_for(self.vira)
        self.leader = self.turn = (self.dealer + 1) % 4
        self.table = []
        self.tricks = []
        self.trick_seat = None
        self.stake = 1
        self.pending = None       # valor pedido, aguardando resposta
        self.asker = None         # assento que pediu
        self.raised_by = None     # última dupla que aumentou
        self.result = None
        at_eleven = [team for team in (0, 1) if self.score[team] == GOAL - 1]
        self.special = bool(at_eleven)
        self.blind = len(at_eleven) == 2
        self.eleven_team = at_eleven[0] if len(at_eleven) == 1 else None
        self.phase = "play" if self.eleven_team is None else "eleven"

    def say(self, seat, text):
        self.event = {"n": self.event["n"] + 1, "seat": seat, "text": text}

    # --- o que cada um pode fazer ---

    def next_stake(self, value):
        index = STAKES.index(value) + 1
        return STAKES[index] if index < len(STAKES) else None

    def can_ask(self, seat):
        return (self.phase == "play" and self.turn == seat and not self.special
                and self.raised_by != seat % 2
                and self.next_stake(self.stake) is not None)

    def can_cover(self, seat):
        return (self.phase == "play" and self.turn == seat
                and len(self.tricks) > 0 and not self.blind)

    def must_respond(self, seat):
        return self.phase == "respond" and seat % 2 != self.asker % 2

    def must_decide_eleven(self, seat):
        return self.phase == "eleven" and seat % 2 == self.eleven_team

    # --- ações ---

    def play(self, seat, slot, covered=False):
        if self.phase != "play" or self.turn != seat:
            raise RuleError("Não é a sua vez.")
        if type(slot) is not int or not 0 <= slot < 3 or not self.hands[seat][slot]:
            raise RuleError("Carta inválida.")
        if covered and not self.can_cover(seat):
            raise RuleError("Só dá para cobrir a partir da segunda vaza.")
        card = self.hands[seat][slot]
        self.hands[seat][slot] = False
        self.table.append((seat, None if covered else card))
        if len(self.table) < 4:
            self.turn = (seat + 1) % 4
            return
        self.trick_seat = trick_winner(self.table, self.manilha)
        self.tricks.append(None if self.trick_seat is None else self.trick_seat % 2)
        self.phase = "trick_end"

    def ask(self, seat):
        if not self.can_ask(seat):
            raise RuleError("Você não pode aumentar agora.")
        self._raise_to(seat, self.next_stake(self.stake))

    def _raise_to(self, seat, value):
        self.pending = value
        self.asker = seat
        self.raised_by = seat % 2
        self.phase = "respond"
        self.say(seat, STAKE_NAMES[value])

    def respond(self, seat, answer):
        if self.must_decide_eleven(seat):
            if answer == "accept":
                self.stake = 3
                self.phase = "play"
                self.say(seat, "Vamos jogar!")
            elif answer == "run":
                self.say(seat, "Corremos!")
                self._end_hand(1 - seat % 2, 1, "run")
            else:
                raise RuleError("Na mão de onze não se pede truco.")
            return
        if not self.must_respond(seat):
            raise RuleError("Não há nada para você responder.")
        if answer == "accept":
            self.stake, self.pending = self.pending, None
            self.phase = "play"
            self.say(seat, "Desce!")
        elif answer == "run":
            self.say(seat, "Corri!")
            self._end_hand(self.asker % 2, self.stake, "run")
        elif answer == "raise":
            higher = self.next_stake(self.pending)
            if higher is None:
                raise RuleError("Já está valendo doze.")
            self.stake = self.pending
            self._raise_to(seat, higher)
        else:
            raise RuleError("Resposta inválida.")

    def timeout(self):
        """Tempo esgotado: joga a carta mais fraca, ou corre."""
        if self.phase == "play":
            seat, hand = self.turn, self.hands[self.turn]
            slots = [slot for slot in range(3) if hand[slot]]
            if self.blind:
                slot = rng.choice(slots)
            else:
                slot = min(slots, key=lambda s: strength(hand[s], self.manilha))
            self.play(seat, slot)
        elif self.phase == "respond":
            self.respond((self.asker + 1) % 4, "run")
        elif self.phase == "eleven":
            self.respond(self.eleven_team, "run")

    def advance(self):
        """Segue o jogo depois das pausas de fim de vaza e de mão."""
        if self.phase == "trick_end":
            decided, team = hand_winner(self.tricks)
            if decided:
                self._end_hand(team, self.stake if team is not None else 0,
                               "won" if team is not None else "tie")
                return
            # No empate, quem abriu a vaza abre a próxima.
            if self.trick_seat is not None:
                self.leader = self.trick_seat
            self.turn = self.leader
            self.table = []
            self.trick_seat = None
            self.phase = "play"
        elif self.phase == "hand_end":
            self.dealer = (self.dealer + 1) % 4
            self.deal()

    def _end_hand(self, team, points, why):
        self.pending = None
        self.result = {"team": team, "points": points, "why": why}
        if team is not None:
            self.score[team] = min(GOAL, self.score[team] + points)
            if self.score[team] == GOAL:
                self.winner = team
                self.phase = "over"
                return
        self.phase = "hand_end"

    def forfeit(self, seat):
        self.forfeit_seat = seat
        self.winner = 1 - seat % 2
        self.pending = None
        self.phase = "over"

    # --- visão de um jogador: nunca inclui cartas que ele não pode ver ---

    def view(self, seat):
        team = seat % 2
        hand = [("back" if self.blind else card) if card else None
                for card in self.hands[seat]]
        higher = None
        if self.can_ask(seat):
            higher = self.next_stake(self.stake)
        elif self.must_respond(seat):
            higher = self.next_stake(self.pending)
        partner = None
        if self.must_decide_eleven(seat):
            partner = self.hands[(seat + 2) % 4]
        return {
            "seat": seat,
            "phase": self.phase,
            "score": [self.score[team], self.score[1 - team]],
            "stake": self.stake,
            "pending": self.pending,
            "asker": self.asker,
            "vira": self.vira,
            "manilha": self.manilha,
            "hand": hand,
            "partnerHand": partner,
            "counts": [sum(1 for card in h if card) for h in self.hands],
            "table": [{"seat": s, "card": c or "back"} for s, c in self.table],
            "trickSeat": self.trick_seat,
            "tricks": [None if t is None else ("us" if t == team else "them")
                       for t in self.tricks],
            "turn": self.turn,
            "dealer": self.dealer,
            "blind": self.blind,
            "special": self.special,
            "canAsk": self.can_ask(seat),
            "canCover": self.can_cover(seat),
            "mustRespond": self.must_respond(seat),
            "mustDecide": self.must_decide_eleven(seat),
            "higher": higher,
            "result": self.result and {
                "side": None if self.result["team"] is None
                else ("us" if self.result["team"] == team else "them"),
                "points": self.result["points"],
                "why": self.result["why"],
            },
            "won": None if self.winner is None else self.winner == team,
            "forfeitSeat": self.forfeit_seat,
            "event": self.event,
        }


# --------------------------------------------------------------------------
# Bots: decidem só com Game.view(), o mesmo que uma pessoa veria no assento
# --------------------------------------------------------------------------

BOT_NAMES = ["Bot Zeca", "Bot Dita", "Bot Tião", "Bot Lia", "Bot Juca", "Bot Nair"]
CARD_ODDS = {"3": .72, "2": .58, "A": .45, "K": .33, "J": .24, "Q": .16}


def card_odds(card, manilha):
    """Chance aproximada de a carta ganhar uma vaza."""
    if card[0] == manilha:
        return .9 + .033 * SUITS.index(card[1])
    return CARD_ODDS.get(card[0], .08)


def bot_odds(view):
    """Chance aproximada de a dupla ganhar a mão."""
    if view["blind"]:
        return .5
    seat, manilha, tricks = view["seat"], view["manilha"], view["tricks"]
    cards = [card for card in view["hand"] if card]
    cards += [entry["card"] for entry in view["table"]
              if entry["seat"] % 2 == seat % 2 and entry["card"] != "back"]
    cards += view["partnerHand"] or []
    top = sorted((card_odds(card, manilha) for card in cards), reverse=True)
    a, b = (top + [0, 0])[:2]
    if len(tricks) == 2:
        # Última vaza: se a carta deles já ganha das nossas, sobra pouco.
        theirs = [strength(entry["card"], manilha) for entry in view["table"]
                  if entry["seat"] % 2 != seat % 2 and entry["card"] != "back"]
        ours = [strength(card, manilha) for card in cards]
        if theirs and max(theirs) > max(ours, default=-1):
            a *= .2
    if len(tricks) == 2 or tricks == [None]:
        return 1 - (1 - a) * .78
    if tricks == ["us"]:
        return 1 - (1 - a) * (1 - b * .6) * .75
    if tricks == ["them"]:
        return a * b + .25 * (a * (1 - b) + b * (1 - a))
    return min(.97, a * b + .45 * (a * (1 - b) + b * (1 - a)) + .12)


def bot_card(view):
    """(posição, coberta?) da carta que o bot joga."""
    slots = [slot for slot in range(3) if view["hand"][slot]]
    if view["blind"]:
        return rng.choice(slots), False
    seat, manilha, tricks = view["seat"], view["manilha"], view["tricks"]
    power = {slot: strength(view["hand"][slot], manilha) for slot in slots}
    slots.sort(key=power.get)
    weakest, strongest = slots[0], slots[-1]
    table = [(entry["seat"], None if entry["card"] == "back" else entry["card"])
             for entry in view["table"]]
    if not table or tricks == [None] or tricks == [None, None]:
        return strongest, False
    best = {side: max((strength(card, manilha) for s, card in table
                       if (s % 2 == seat % 2) == (side == "us")), default=-1)
            for side in ("us", "them")}
    last = len(table) == 3
    # Com a primeira vaza ganha, empatar já basta.
    margin = 0 if tricks[:1] == ["us"] else 1
    if best["us"] >= best["them"] + margin and (last or best["us"] >= RANKS.index("3")):
        return weakest, view["canCover"] and rng.random() < .4
    enough = [slot for slot in slots
              if power[slot] >= max(best["them"] + margin, best["us"] if not last else -1)]
    if not enough:
        return weakest, False
    if last:
        return enough[0], False
    # Ainda faltam adversários: usa ao menos um ás, se tiver.
    firm = [slot for slot in enough if power[slot] >= RANKS.index("A")]
    return (firm or enough[-1:])[0], False


def bot_move(view):
    """Ação do bot: ("play", posição, coberta), ("ask",) ou ("respond", resposta)."""
    odds = bot_odds(view)
    if view["mustDecide"]:
        return "respond", "accept" if odds > .5 else "run"
    if view["mustRespond"]:
        # Aceitar compensa acima deste ponto; a folga cobre a força de quem pediu.
        fair = (1 - view["stake"] / view["pending"]) / 2 + .13
        if view["higher"] and odds > .85 and rng.random() < .5:
            return "respond", "raise"
        return "respond", "accept" if odds + rng.uniform(-.08, .08) > fair else "run"
    if view["canAsk"] and view["score"][0] + view["stake"] < GOAL:
        if rng.random() < (.65 if odds > .74 else .03):
            return ("ask",)
    return ("play", *bot_card(view))


# --------------------------------------------------------------------------
# Jogadores, fila e mesas (tudo síncrono, dentro do mesmo event loop)
# --------------------------------------------------------------------------

HASH_ALPHABET = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"  # sem 0/O e 1/I/L
BAD_WORDS = re.compile(
    r"\b(porra|caralho|puta|puto|merda|buceta|viado|viad[oa]s|arrombad[oa]|"
    r"cuz[ãa]o|foder|foda-se|fdp|vagabund[oa]|piranha|corn[oa])\b", re.I)


class Bucket:
    """Limite de frequência simples (token bucket)."""

    def __init__(self, rate, burst):
        self.rate, self.burst, self.tokens = rate, burst, burst
        self.last = time.monotonic()

    def take(self):
        now = time.monotonic()
        self.tokens = min(self.burst, self.tokens + (now - self.last) * self.rate)
        self.last = now
        if self.tokens < 1:
            return False
        self.tokens -= 1
        return True


class Connection:
    """Um WebSocket com fila de saída: quem envia nunca espera a rede."""

    def __init__(self, ws, transport):
        self.ws = ws
        self.transport = transport
        self.outbox = asyncio.Queue(maxsize=200)
        self.task = asyncio.create_task(self._writer())

    async def _writer(self):
        try:
            while True:
                item = await self.outbox.get()
                if isinstance(item, int):
                    await self.ws.close(code=item)
                    return
                await self.ws.send_str(item)
        except (ConnectionError, RuntimeError):
            pass

    def send(self, data):
        self._put(json.dumps(data, ensure_ascii=False, separators=(",", ":")))

    def close(self, code):
        self._put(code)

    def _put(self, item):
        try:
            self.outbox.put_nowait(item)
        except asyncio.QueueFull:  # cliente travado: derruba a conexão
            self.task.cancel()
            if self.transport is not None:
                self.transport.abort()


class Player:
    bot = False

    def __init__(self, tag):
        self.tag = tag
        self.token = secrets.token_urlsafe(24)
        self.conn = None
        self.match = None
        self.room = None
        self.seat = None
        self.drop_timer = None
        self.joined = None
        self.chat_bucket = Bucket(1, 4)

    @property
    def online(self):
        return self.bot or self.conn is not None

    def send(self, data):
        if self.conn is not None:
            self.conn.send(data)


class Bot(Player):
    bot = True


class Lobby:
    def __init__(self):
        self.players = {}   # token -> Player
        self.tags = set()
        self.queue = []
        self.bot_timer = None

    def new_player(self):
        while True:
            tag = "#" + "".join(secrets.choice(HASH_ALPHABET) for _ in range(6))
            if tag not in self.tags:
                break
        player = Player(tag)
        self.players[player.token] = player
        self.tags.add(tag)
        return player

    def forget(self, player):
        self.players.pop(player.token, None)
        self.tags.discard(player.tag)

    def connect(self, conn, token):
        player = self.players.get(token) if isinstance(token, str) else None
        resumed = player is not None
        if player is None:
            player = self.new_player()
        elif player.conn is not None:
            player.conn.close(4001)  # a mesma sessão abriu em outra aba
            if player.room is None:
                self.leave(player)
        player.conn = conn
        player.send({"t": "welcome", "tag": player.tag, "token": player.token,
                     "inGame": player.room is not None, "resumed": resumed})
        if player.room is not None:
            player.room.reconnected(player)
        return player

    def disconnect(self, player, conn):
        if player.conn is not conn:
            return  # já foi substituída por outra conexão
        player.conn = None
        if player.room is not None:
            player.room.disconnected(player)
        else:
            self.leave(player)
            self.forget(player)

    def join(self, player):
        if player.room or player.match or player in self.queue:
            return
        player.joined = time.monotonic()
        self.queue.append(player)
        self.update()

    def join_bots(self, player):
        """Mesa na hora, só com bots."""
        if player.room or player.match:
            return
        self.leave(player)
        Room(self, [player])

    def leave(self, player):
        if player.room is not None:
            player.room.leave(player)
        elif player.match is not None:
            player.match.cancel({player})
        elif player in self.queue:
            self.queue.remove(player)
            self.update()

    def update(self):
        while len(self.queue) >= 4:
            group, self.queue = self.queue[:4], self.queue[4:]
            Match(self, group)
        if self.bot_timer is not None:
            self.bot_timer.cancel()
            self.bot_timer = None
        if not self.queue:
            return
        # Conta a partir de quem está esperando há mais tempo.
        oldest = min(player.joined for player in self.queue)
        left = max(0, oldest + BOT_WAIT - time.monotonic())
        self.bot_timer = asyncio.get_running_loop().call_later(left, self.fill)
        for player in self.queue:
            player.send({"t": "queue", "n": len(self.queue), "left": round(left)})

    def fill(self):
        """Espera esgotada: quem está na fila joga, e bots completam a mesa."""
        group, self.queue = self.queue, []
        self.update()
        if group:
            Match(self, group)


class Match:
    """Confere se todos ainda respondem antes de abrir a mesa."""

    def __init__(self, lobby, players):
        self.lobby = lobby
        self.players = players
        self.waiting = set(players)
        for player in players:
            player.match = self
            player.send({"t": "queue", "n": 4})
            player.send({"t": "check"})
        self.timer = asyncio.get_running_loop().call_later(READY_SECONDS, self.expire)

    def ready(self, player):
        self.waiting.discard(player)
        if not self.waiting:
            self.timer.cancel()
            for p in self.players:
                p.match = None
            Room(self.lobby, self.players)

    def expire(self):
        absent = set(self.waiting)
        self.cancel(absent)
        for player in absent:
            if player.conn is not None:
                player.conn.close(4002)

    def cancel(self, gone):
        """Os que ficaram voltam para o começo da fila."""
        self.timer.cancel()
        for player in self.players:
            player.match = None
        self.lobby.queue[:0] = [p for p in self.players if p not in gone]
        self.lobby.update()


class Room:
    def __init__(self, lobby, players):
        self.lobby = lobby
        names = rng.sample(BOT_NAMES, 4 - len(players))
        self.players = list(players) + [Bot(name) for name in names]
        rng.shuffle(self.players)
        for seat, player in enumerate(self.players):
            player.room, player.seat = self, seat
        self.game = Game()
        self.chat = deque(maxlen=CHAT_HISTORY)
        self.timer = None
        self.bot_timer = None
        self.deadline = None
        self.step()

    # --- andamento ---

    def act(self, player, action, *args):
        try:
            action(player.seat, *args)
        except RuleError as error:
            player.send({"t": "error", "text": str(error)})
        else:
            self.step()

    def step(self):
        """Depois de cada mudança: agenda o próximo prazo e avisa a mesa."""
        if self.timer is not None:
            self.timer.cancel()
            self.timer = None
        self.deadline = None
        phase = self.game.phase
        if phase != "over":
            if phase == "trick_end":
                delay, action = TRICK_PAUSE, self.game.advance
            elif phase == "hand_end":
                delay, action = HAND_PAUSE, self.game.advance
            else:
                delay, action = TURN_SECONDS, self.game.timeout
                self.deadline = time.monotonic() + delay
            self.timer = asyncio.get_running_loop().call_later(
                delay, self.tick, action)
        self.plan_bot()
        self.broadcast()
        if phase == "over":
            self.close()

    def tick(self, action):
        action()
        self.step()

    def plan_bot(self):
        """Agenda a ação do bot da vez, se houver um."""
        if self.bot_timer is not None:
            self.bot_timer.cancel()
            self.bot_timer = None
        game = self.game
        if game.phase == "play":
            seats = [game.turn]
        else:
            seats = [seat for seat in range(4)
                     if game.must_respond(seat) or game.must_decide_eleven(seat)]
            # Truco e mão de onze quem responde é a pessoa da dupla, se houver.
            if any(not self.players[s].bot and self.players[s].online for s in seats):
                return
        seats = [seat for seat in seats if self.players[seat].bot]
        if seats:
            self.bot_timer = asyncio.get_running_loop().call_later(
                rng.uniform(*BOT_DELAY), self.run_bot, rng.choice(seats))

    def run_bot(self, seat):
        action, *args = bot_move(self.game.view(seat))
        getattr(self.game, action)(seat, *args)
        self.step()

    def broadcast(self):
        for player in self.players:
            if player.conn is not None:
                self.send_state(player)

    def send_state(self, player):
        view = self.game.view(player.seat)
        view["t"] = "state"
        view["players"] = [{"tag": p.tag, "online": p.online, "bot": p.bot}
                           for p in self.players]
        view["limit"] = TURN_SECONDS
        view["left"] = (None if self.deadline is None
                        else max(0, round(self.deadline - time.monotonic(), 1)))
        player.send(view)

    def close(self):
        """Fim: a mesa e o chat deixam de existir."""
        for player in self.players:
            if player.drop_timer is not None:
                player.drop_timer.cancel()
                player.drop_timer = None
            player.room = player.seat = None
            if player.conn is None:
                self.lobby.forget(player)
        self.chat.clear()

    # --- entradas e saídas ---

    def leave(self, player):
        self.game.forfeit(player.seat)
        self.step()

    def disconnected(self, player):
        player.drop_timer = asyncio.get_running_loop().call_later(
            RECONNECT_SECONDS, self.leave, player)
        self.plan_bot()  # se só sobrou o bot na dupla, ele passa a responder
        self.broadcast()

    def reconnected(self, player):
        if player.drop_timer is not None:
            player.drop_timer.cancel()
            player.drop_timer = None
        self.plan_bot()
        self.broadcast()
        for scope, author, text in self.chat:
            if scope == "all" or author.seat % 2 == player.seat % 2:
                player.send({"t": "chat", "scope": scope,
                             "tag": author.tag, "text": text})

    # --- chat ---

    def talk(self, player, scope, text):
        if scope not in ("all", "team") or not isinstance(text, str):
            return
        text = "".join(c for c in text if unicodedata.category(c) not in
                       ("Cc", "Cs", "Zl", "Zp") and c not in "\u202a\u202b\u202c"
                       "\u202d\u202e\u2066\u2067\u2068\u2069").strip()
        if not text:
            return
        if len(text) > CHAT_LIMIT:
            player.send({"t": "error",
                         "text": f"A mensagem passa de {CHAT_LIMIT} caracteres."})
            return
        if not player.chat_bucket.take():
            player.send({"t": "error", "text": "Calma! Espere um pouco para mandar outra."})
            return
        text = BAD_WORDS.sub(lambda m: "*" * len(m.group()), text)
        self.chat.append((scope, player, text))
        for other in self.players:
            if scope == "all" or other.seat % 2 == player.seat % 2:
                other.send({"t": "chat", "scope": scope,
                            "tag": player.tag, "text": text})


# --------------------------------------------------------------------------
# HTTP e WebSocket
# --------------------------------------------------------------------------

LOBBY = web.AppKey("lobby", Lobby)
CONNECTIONS = web.AppKey("connections", set)


def handle_message(lobby, player, data):
    kind = data.get("t")
    if kind == "join":
        lobby.join(player)
    elif kind == "bots":
        lobby.join_bots(player)
    elif kind == "leave":
        lobby.leave(player)
    elif kind == "ready":
        if player.match is not None:
            player.match.ready(player)
    elif player.room is None:
        return
    elif kind == "play":
        player.room.act(player, player.room.game.play,
                        data.get("slot"), data.get("covered") is True)
    elif kind == "ask":
        player.room.act(player, player.room.game.ask)
    elif kind == "respond":
        player.room.act(player, player.room.game.respond, data.get("answer"))
    elif kind == "chat":
        player.room.talk(player, data.get("scope"), data.get("text"))


def parse(message):
    if message.type is not WSMsgType.TEXT:
        return None
    try:
        data = json.loads(message.data)
    except (ValueError, RecursionError):
        return None
    return data if isinstance(data, dict) else None


async def websocket(request):
    lobby, connections = request.app[LOBBY], request.app[CONNECTIONS]
    if len(connections) >= MAX_CONNECTIONS:
        return web.Response(status=503, text="Servidor cheio.")
    ws = web.WebSocketResponse(heartbeat=25, max_msg_size=4096)
    await ws.prepare(request)
    connections.add(ws)
    conn = Connection(ws, request.transport)
    player = None
    bucket = Bucket(10, 30)
    try:
        hello = parse(await ws.receive(timeout=10))
        if hello is None or hello.get("t") != "hello":
            return ws
        player = lobby.connect(conn, hello.get("token"))
        async for message in ws:
            data = parse(message)
            if data is None or not bucket.take():
                break
            if player.conn is not conn:
                break
            handle_message(lobby, player, data)
    except asyncio.TimeoutError:
        pass
    finally:
        connections.discard(ws)
        if player is not None:
            lobby.disconnect(player, conn)
        conn.task.cancel()
        if not ws.closed:
            await ws.close()
    return ws


async def index(request):
    return web.Response(text=PAGE, content_type="text/html", headers=PAGE_HEADERS)


async def health(request):
    return web.Response(text="ok")


async def close_sockets(app):
    await asyncio.gather(*(ws.close(code=1012) for ws in list(app[CONNECTIONS])),
                         return_exceptions=True)


def make_app():
    app = web.Application()
    app[LOBBY] = Lobby()
    app[CONNECTIONS] = set()
    app.router.add_get("/", index)
    app.router.add_get("/ws", websocket)
    app.router.add_get("/healthz", health)
    app.on_shutdown.append(close_sockets)
    return app


# --------------------------------------------------------------------------
# Página
# --------------------------------------------------------------------------

CSS = r"""
:root {
  --floor: #123f39; --floor-2: #0f3631; --enamel: #f3b933; --enamel-edge: #c98a12;
  --paper: #fff8e6; --ink: #1f1a12; --soft: #6a5f4b; --red: #bf2a1c; --red-dark: #8f1c12;
  --blue: #1b5c94; --cw: 58px;
  --sign: Impact, Haettenschweiler, "Arial Narrow Bold", "Roboto Condensed", sans-serif;
  --body: "Segoe UI", system-ui, -apple-system, Roboto, sans-serif;
}
* { box-sizing: border-box; margin: 0; }
[hidden] { display: none !important; }
html, body { height: 100%; }
body {
  font: 16px/1.45 var(--body); color: var(--paper); overflow: hidden;
  background: repeating-conic-gradient(var(--floor) 0 25%, var(--floor-2) 0 50%) 0 0 / 72px 72px;
}
button { font: inherit; color: inherit; border: 0; cursor: pointer; }
button:focus-visible, input:focus-visible, summary:focus-visible {
  outline: 3px solid #fff; outline-offset: 2px; box-shadow: 0 0 0 5px var(--ink);
}
.btn {
  min-height: 44px; padding: 8px 18px; border-radius: 8px; font-weight: 700;
  background: var(--paper); color: var(--ink); box-shadow: 0 3px 0 #b9ab86;
}
.btn:active { transform: translateY(2px); box-shadow: 0 1px 0 #b9ab86; }
.btn.hot { background: var(--red); color: #fff; box-shadow: 0 3px 0 var(--red-dark); }
.btn[aria-pressed=true] { background: var(--ink); color: var(--paper); }
.btn:disabled { opacity: .55; cursor: default; }

/* menu e fila */
.screen { height: 100dvh; overflow: auto; display: grid; place-items: center; padding: 24px; }
.panel { width: min(460px, 100%); }
h1 { font: 400 clamp(76px, 24vw, 132px)/.86 var(--sign); color: var(--enamel);
  text-transform: uppercase; text-shadow: 4px 4px 0 var(--red); }
.lead { margin: 20px 0 24px; font-size: 18px; }
.modes { display: grid; gap: 12px; }
.mode { text-align: left; padding: 16px 18px; border-radius: 10px; background: var(--enamel);
  color: var(--ink); box-shadow: 0 4px 0 var(--enamel-edge); }
.mode strong { display: block; font: 400 28px/1.1 var(--sign); }
.mode:hover:enabled { background: #ffca4d; }
.mode.alt { background: var(--paper); box-shadow: 0 4px 0 #b9ab86; }
.mode.alt:hover:enabled { background: #fff; }
.mode:disabled { background: transparent; color: var(--paper); cursor: default;
  box-shadow: inset 0 0 0 2px #ffffff40; }
details { margin-top: 22px; }
summary { cursor: pointer; font-weight: 700; padding: 6px 0; }
details p { margin-top: 8px; }
.note { margin-top: 18px; font-size: 14px; color: #cfe0d8; }
.tag-big { font: 400 56px/1.1 var(--sign); color: var(--enamel); letter-spacing: .03em; }
.queue-acts { display: flex; flex-wrap: wrap; gap: 10px; margin-top: 22px; }
#queue-text { margin-bottom: 0; } #queue-left { margin-top: 6px; min-height: 42px; }
.slots { display: flex; gap: 10px; margin: 22px 0 12px; }
.slots i { width: 52px; height: 74px; border-radius: 7px; border: 2px dashed #ffffff59; }
.slots i.on { border: 3px solid var(--paper);
  background: repeating-linear-gradient(45deg, var(--red) 0 5px, var(--red-dark) 5px 10px); }

/* mesa */
#game { height: 100dvh; display: grid; grid-template-rows: auto 1fr auto; }
.bar { display: flex; align-items: center; gap: 12px; padding: 8px 12px; background: var(--ink); }
.score { flex: 1; display: flex; justify-content: center; gap: 18px; }
.side { display: grid; grid-template-columns: auto auto; column-gap: 8px; align-items: center; }
.side b { font: 400 30px/1 var(--sign); font-variant-numeric: tabular-nums; }
.side span { font-size: 14px; }
.pips { grid-column: 1 / 3; display: flex; gap: 3px; }
.pips i { width: 6px; height: 6px; border-radius: 50%; background: #ffffff33; }
.pips i.on { background: var(--enamel); }
.stake { text-align: center; line-height: 1.1; font-size: 13px; }
.stake b { display: block; font: 400 26px/1 var(--sign); color: var(--enamel); }
.quit { min-height: 44px; padding: 0 10px; background: none; text-decoration: underline; font-size: 14px; }

.table { position: relative; margin: 12px auto 4px; width: min(860px, calc(100% - 20px));
  border-radius: 26px; background: var(--enamel); color: var(--ink); min-height: 0;
  box-shadow: inset 0 0 0 6px var(--enamel), inset 0 0 0 9px #fff3cf, 0 6px 0 var(--enamel-edge), 0 14px 24px #0006; }
.corner { position: absolute; top: 18px; font-size: 13px; font-weight: 700; }
.vira { left: 20px; display: flex; gap: 8px; align-items: flex-start; --cw: 40px; }
.vira b { display: block; font: 400 26px/1 var(--sign); }
.tricks { right: 20px; text-align: right; }
.tricks div { display: flex; gap: 5px; margin-top: 4px; justify-content: flex-end; }
.tricks i { width: 18px; height: 18px; border-radius: 50%; border: 2px solid var(--ink);
  font: 700 11px/14px var(--body); text-align: center; }
.tricks i.us { background: var(--blue); color: #fff; }
.tricks i.them { background: var(--red); color: #fff; }
.tricks i.tie { background: var(--paper); }

.seat { position: absolute; width: 88px; text-align: center; font-size: 13px; }
.seat.p0 { bottom: 16px; left: 50%; transform: translateX(-50%); width: 200px; }
.seat.p1 { right: 14px; top: 50%; transform: translateY(-50%); }
.seat.p2 { top: 18px; left: 50%; transform: translateX(-50%); width: 110px; }
.seat.p3 { left: 14px; top: 50%; transform: translateY(-50%); }
.name { display: block; font-weight: 700; padding: 2px 6px; border-radius: 6px; }
.seat.turn .name { background: var(--ink); color: var(--paper); }
.seat small { font-size: 12px; display: block; }
.seat.off .name { text-decoration: line-through; }
.backs { display: flex; justify-content: center; gap: 2px; height: 26px; margin-bottom: 3px; }
.backs i { width: 18px; height: 26px; border-radius: 3px; border: 1px solid #fff;
  background: repeating-linear-gradient(45deg, var(--red) 0 3px, var(--red-dark) 3px 6px); }
.clock { height: 5px; margin-top: 3px; border-radius: 3px; background: #0002; overflow: hidden; }
.clock i { display: block; height: 100%; background: var(--red); transform-origin: left;
  animation: drain linear forwards; }
@keyframes drain { to { transform: scaleX(0); } }
.bubble { position: absolute; z-index: 5; left: 50%; bottom: calc(100% + 4px); transform: translateX(-50%);
  white-space: nowrap; background: #fff; color: var(--red); border: 3px solid var(--ink); border-radius: 12px;
  padding: 2px 12px; font: 400 24px/1.3 var(--sign); animation: pop .25s ease-out; }
.p1 .bubble { left: auto; right: 0; transform: none; }
.p3 .bubble { left: 0; transform: none; }
.p2 .bubble { bottom: auto; top: calc(100% + 4px); }
@keyframes pop { from { scale: .4; opacity: 0; } }

.card { position: relative; flex: none; width: var(--cw); height: calc(var(--cw) * 1.42); padding: 0;
  border-radius: calc(var(--cw) * .11); background: #fff; color: var(--ink); display: block;
  box-shadow: 0 1px 0 #0003, 0 2px 6px #0004; border: 1px solid #d8d0bd; font-family: var(--body); }
.card.red { color: #b8180d; }
.card b { position: absolute; left: 9%; top: 3%; font: 700 calc(var(--cw) * .36)/1.05 var(--body); }
.card u { position: absolute; right: 9%; bottom: 3%; text-decoration: none;
  font-size: calc(var(--cw) * .56); line-height: 1.1; }
.card.back { border: 3px solid #fff;
  background: repeating-linear-gradient(45deg, var(--red) 0 5px, var(--red-dark) 5px 10px); }
.card.man { box-shadow: 0 0 0 3px var(--blue), 0 2px 6px #0004; }
.card.best { box-shadow: 0 0 0 4px var(--ink), 0 6px 14px #0006; z-index: 2; }
.play { position: absolute; left: 50%; top: 50%; }
.play.p0 { transform: translate(-50%, 4%); } .play.p2 { transform: translate(-50%, -104%); }
.play.p1 { transform: translate(56%, -50%); } .play.p3 { transform: translate(-156%, -50%); }
.play.new { animation: drop .22s ease-out; }
@keyframes drop { from { opacity: 0; scale: 1.35; } }
.banner { position: absolute; z-index: 4; left: 50%; bottom: 14px; transform: translateX(-50%);
  background: var(--ink); color: var(--paper); padding: 8px 22px; border-radius: 12px; text-align: center;
  width: max-content; max-width: 84%; }
.banner b { display: block; font: 400 34px/1.1 var(--sign); color: var(--enamel); }

.foot { padding: 6px 12px 14px; display: grid; gap: 8px; justify-items: center; }
#status { min-height: 24px; font-weight: 700; text-align: center; }
.acts { display: flex; flex-wrap: wrap; justify-content: center; gap: 8px; min-height: 47px; }
.hand { display: flex; gap: 8px; height: calc(var(--cw) * 1.42); --cw: 70px; }
.hand .card:enabled { transition: transform .12s; }
.hand .card:enabled:hover { transform: translateY(-8px); }
.hand .card:disabled { cursor: default; }
.hand .gone { visibility: hidden; }
.hand.dim .card { filter: brightness(.78); }
.hand.cover .card { filter: grayscale(1) brightness(.7); }
.mates { flex: 1 0 100%; justify-content: center; display: flex; gap: 6px; align-items: center; font-size: 14px; --cw: 38px; }

/* chat */
#chat { position: fixed; left: 12px; bottom: 12px; z-index: 10; color: var(--ink); }
#chat-open { position: relative; min-height: 44px; padding: 6px 14px; }
#unread { position: absolute; top: -8px; right: -8px; min-width: 22px; height: 22px; padding: 0 5px;
  border-radius: 11px; background: var(--red); color: #fff; font: 700 13px/22px var(--body); }
#chat-box { width: min(300px, calc(100vw - 24px)); height: min(320px, 60dvh); display: flex; flex-direction: column;
  background: var(--paper); border-radius: 12px; overflow: hidden; box-shadow: 0 8px 24px #0008; }
.tabs { display: flex; background: var(--ink); color: var(--paper); }
.tabs button { min-height: 44px; padding: 0 14px; background: none; font-weight: 700; }
.tabs button[aria-selected=true] { background: var(--paper); color: var(--ink); }
.tabs .has::after { content: " •"; color: var(--enamel); }
#chat-close { margin-left: auto; }
#log { flex: 1; overflow-y: auto; padding: 8px 12px; font-size: 14px; }
#log p { overflow-wrap: anywhere; margin-bottom: 4px; }
#log button { padding: 0; background: none; font-weight: 700; color: var(--red); }
#log .mate { color: var(--blue); }
#log .empty { color: var(--soft); }
#chat form { display: flex; align-items: center; gap: 6px; padding: 8px; border-top: 1px solid #d9cca8; }
#chat input { flex: 1; min-width: 0; height: 40px; font: 16px var(--body); padding: 0 10px; border-radius: 7px;
  border: 1px solid #8d8064; background: #fff; color: var(--ink); }
#chat form .btn { padding: 0 12px; min-height: 40px; background: var(--ink); color: var(--paper); box-shadow: none; }
#count { font-size: 12px; color: var(--soft); min-width: 24px; text-align: right; font-variant-numeric: tabular-nums; }

#over { position: fixed; inset: 0; z-index: 20; display: grid; place-items: center; background: #000a; padding: 20px; }
#over div { background: var(--paper); color: var(--ink); padding: 28px; border-radius: 16px; text-align: center;
  width: min(380px, 100%); }
#over h2 { font: 400 48px/1 var(--sign); color: var(--red); }
#over p { margin: 12px 0 20px; }
#over .btn { margin: 4px; }
#toast { position: fixed; z-index: 30; top: 74px; left: 50%; transform: translateX(-50%); max-width: 90vw;
  background: var(--ink); color: var(--paper); padding: 10px 18px; border-radius: 8px; border: 2px solid var(--enamel); }

@media (min-width: 760px) and (min-height: 640px) {
  :root { --cw: 78px; } .hand { --cw: 92px; }
  .seat { font-size: 15px; width: 120px; } .seat.p2 { width: 140px; }
  .seat.p1 { right: 26px; } .seat.p3 { left: 26px; }
  .vira { --cw: 52px; } .pips i { width: 8px; height: 8px; }
}
@media (max-height: 620px) {
  :root { --cw: 46px; } .hand { --cw: 54px; } .foot { gap: 4px; padding-bottom: 8px; } .backs { display: none; }
}
@media (max-width: 480px) {
  :root { --cw: 50px; } .seat.p1 { right: 8px; } .seat.p3 { left: 8px; }
  #chat { left: 8px; } #chat-open { padding: 6px 9px; }
}
@media (max-width: 359px) {
  :root { --cw: 42px; } .seat.p2 { width: 84px; }
  .bar { gap: 4px; padding: 8px; } .score { gap: 10px; } .pips { gap: 2px; } .pips i { width: 5px; height: 5px; }
  .hand { --cw: 58px; gap: 5px; } }
@media (max-height: 620px) and (min-aspect-ratio: 4/3) {
  #game { grid-template: auto minmax(0, 1fr) / minmax(0, 1fr) 280px; }
  .bar { grid-column: 1 / 3; } .table { margin: 8px 10px 14px; width: auto; }
  .foot { align-content: center; } .hand { --cw: 70px; }
}
@media (prefers-reduced-motion: reduce) {
  .bubble, .play.new { animation: none; } .hand .card { transition: none !important; }
}
"""

BODY = r"""
<main id="menu" class="screen">
  <div class="panel">
    <h1>Truco</h1>
    <p class="lead">Quatro na mesa, dois contra dois. Escolha o modo e a gente acha o resto da turma.</p>
    <div class="modes">
      <button class="mode" id="join"><strong>Paulista</strong>A vira define a manilha. Vai a 12.</button>
      <button class="mode alt" id="join-bots"><strong>Paulista com bots</strong>Começa na hora: você e três bots.</button>
      <button class="mode" disabled><strong>Mineiro</strong>Em breve.</button>
    </div>
    <details>
      <summary>Como funciona o Paulista</summary>
      <p>Da mais fraca para a mais forte: 4, 5, 6, 7, Q, J, K, A, 2, 3. A manilha é a carta seguinte à vira e
      ganha de todas. Entre manilhas: ouros, espadas, copas e paus, o mais forte.</p>
      <p>Ganha a mão quem fizer duas de três vazas. A mão vale 1; truco vale 3, depois 6, 9 e 12.</p>
      <p>Com 11 pontos, a dupla vê as cartas um do outro e decide se joga valendo 3 ou se corre. Com 11 a 11,
      todos jogam sem ver as próprias cartas.</p>
    </details>
    <p class="note">Sem cadastro. Nada é gravado: seu código e suas mensagens somem no fim da sessão.</p>
  </div>
</main>

<main id="queue" class="screen" hidden>
  <div class="panel">
    <p>Seu código nesta sessão</p>
    <p class="tag-big" id="my-tag"></p>
    <div class="slots" id="slots" aria-hidden="true"><i></i><i></i><i></i><i></i></div>
    <p class="lead" id="queue-text" aria-live="polite"></p>
    <p class="note" id="queue-left"></p>
    <div class="queue-acts">
      <button class="btn hot" id="queue-bots">Jogar só com bots</button>
      <button class="btn" id="cancel">Sair da fila</button>
    </div>
  </div>
</main>

<main id="game" hidden>
  <div class="bar" id="bar"></div>
  <div class="table" id="table"></div>
  <div class="foot">
    <p id="status" aria-live="polite"></p>
    <div class="acts" id="acts"></div>
    <div class="hand" id="hand"></div>
  </div>
</main>

<aside id="chat" hidden aria-label="Chat">
  <button class="btn" id="chat-open">Chat<span id="unread" hidden></span></button>
  <div id="chat-box" hidden>
    <div class="tabs" role="tablist">
      <button role="tab" id="tab-all" aria-controls="log">Global</button>
      <button role="tab" id="tab-team" aria-controls="log">Dupla</button>
      <button id="chat-close" aria-label="Fechar chat">Fechar</button>
    </div>
    <div id="log" role="log"></div>
    <form id="chat-form" autocomplete="off">
      <input id="chat-text" maxlength="250" aria-label="Mensagem">
      <span id="count">250</span>
      <button class="btn">Enviar</button>
    </form>
  </div>
</aside>

<div id="over" hidden role="dialog" aria-modal="true" aria-labelledby="over-title">
  <div>
    <h2 id="over-title"></h2>
    <p id="over-text"></p>
    <button class="btn hot" id="again">Jogar de novo</button>
    <button class="btn" id="to-menu">Voltar ao menu</button>
  </div>
</div>
<div id="toast" role="status" hidden></div>
"""

JS = r"""
"use strict";
const $ = id => document.getElementById(id);
const SUIT = {o: ["♦", "ouros"], e: ["♠", "espadas"], c: ["♥", "copas"], p: ["♣", "paus"]};
const CALL = {3: "Truco!", 6: "Seis!", 9: "Nove!", 12: "Doze!"};

let ws, screen = "menu", tag = "", st = null, prev = null, retries = 0, stopped = false;
let mode = "join", fillAt = null;
let covering = false, bubble = null, bubbleTimer, toastTimer, lastEvent = 0;
let log = [], scope = "all", chatOpen = false, unread = {all: 0, team: 0};
const muted = new Set();

function el(name, props, ...kids) {
  const node = document.createElement(name);
  for (const [key, value] of Object.entries(props || {})) {
    if (key in node && key !== "role") node[key] = value; else node.setAttribute(key, value);
  }
  node.append(...kids.filter(kid => kid !== null && kid !== undefined && kid !== false));
  return node;
}
function toast(text, ms = 3000) {
  $("toast").textContent = text; $("toast").hidden = false;
  clearTimeout(toastTimer);
  if (ms) toastTimer = setTimeout(() => $("toast").hidden = true, ms);
}
function show(name) {
  screen = name;
  for (const id of ["menu", "queue", "game"]) $(id).hidden = id !== name;
  $("chat").hidden = name !== "game";
  $("over").hidden = true;
  if (name !== "game") { st = prev = null; document.title = "Truco Online"; }
}

/* ---- conexão ---- */
function store(token) { try { sessionStorage.setItem("token", token); } catch (e) {} }
function stored() { try { return sessionStorage.getItem("token"); } catch (e) { return null; } }
function send(data) {
  if (ws && ws.readyState === 1) { ws.send(JSON.stringify(data)); return true; }
  toast("Sem conexão. Tentando de novo…"); return false;
}
function connect() {
  ws = new WebSocket((location.protocol === "https:" ? "wss://" : "ws://") + location.host + "/ws");
  ws.onopen = () => ws.send(JSON.stringify({t: "hello", token: stored()}));
  ws.onmessage = event => receive(JSON.parse(event.data));
  ws.onclose = event => {
    if (event.code === 4001) {
      stopped = true; show("menu"); $("join").disabled = $("join-bots").disabled = true;
      toast("O jogo foi aberto em outra aba. Continue por lá.", 0); return;
    }
    if (stopped) return;
    if (screen !== "menu") toast("Conexão perdida. Reconectando…", 0);
    setTimeout(connect, Math.min(5000, 500 * 2 ** retries++));
  };
}
function receive(msg) {
  if (msg.t === "welcome") {
    if (retries) $("toast").hidden = true;
    retries = 0; tag = msg.tag; store(msg.token); $("my-tag").textContent = tag;
    if (msg.inGame) { newTable(); }
    else if (screen === "queue") send({t: "join"});
    else if (screen === "game" && (!st || st.phase !== "over")) {
      show("menu"); toast("A partida terminou enquanto você estava fora.", 6000);
    }
  } else if (msg.t === "queue") {
    if (screen !== "queue") show("queue");
    const n = Math.min(4, msg.n);
    [...$("slots").children].forEach((slot, i) => slot.className = i < n ? "on" : "");
    $("queue-text").textContent = n === 4 ? "Mesa completa. Embaralhando…"
      : `${n} de 4 jogadores. Faltam ${4 - n}.`.replace("Faltam 1.", "Falta 1.");
    $("queue-bots").disabled = n === 4;
    fillAt = n === 4 ? null : Date.now() + msg.left * 1000;
    countdown();
  } else if (msg.t === "check") {
    send({t: "ready"});
  } else if (msg.t === "state") {
    if (screen !== "game" || (st && st.phase === "over")) newTable();
    prev = st; st = msg; update();
    if (!prev) {
      // Só com bots na mesa não há com quem conversar.
      $("chat").hidden = st.players.every((player, seat) => player.bot || seat === st.seat);
      renderChat();
    }
  } else if (msg.t === "chat") {
    addChat(msg);
  } else if (msg.t === "error") {
    toast(msg.text);
  }
}
function countdown() {
  const left = fillAt === null ? null : Math.max(0, Math.round((fillAt - Date.now()) / 1000));
  $("queue-left").textContent = left === null ? ""
    : `Deixe esta aba aberta. Se ninguém mais entrar, bots completam a mesa em ${left} s.`;
}
setInterval(countdown, 1000);
function start(next) { mode = next; send({t: mode}); }
function newTable() {
  show("game"); st = prev = null; log = []; unread = {all: 0, team: 0}; muted.clear();
  lastEvent = 0; bubble = null; covering = false; $("chat-text").value = ""; $("count").textContent = 250;
  setScope("all"); openChat(innerWidth >= 1100);
}

/* ---- mesa ---- */
const pos = seat => (seat - st.seat + 4) % 4;
function cardName(card) {
  return card === "back" ? "Carta virada" : `${card[0]} de ${SUIT[card[1]][1]}`;
}
function card(code, tagName = "div", props = {}) {
  let cls = "card " + (props.className || "");
  if (code === "back") cls += " back";
  else {
    if ("oc".includes(code[1])) cls += " red";
    if (code[0] === st.manilha) cls += " man";
  }
  const label = cardName(code) + (code[0] === st.manilha ? ", manilha" : "");
  const extra = tagName === "div" ? {role: "img"} : {};
  const node = el(tagName, {...extra, ...props, className: cls, "aria-label": label});
  if (code !== "back") node.append(el("b", null, code[0]), el("u", null, SUIT[code[1]][0] + "\uFE0E"));
  return node;
}
function update() {
  if (st.event.n > lastEvent) {
    if (lastEvent || prev) {
      bubble = {seat: st.event.seat, text: st.event.text};
      clearTimeout(bubbleTimer);
      bubbleTimer = setTimeout(() => { bubble = null; document.querySelectorAll(".bubble").forEach(b => b.remove()); }, 2600);
    }
    lastEvent = st.event.n;
  }
  if (!st.canCover) covering = false;
  const focused = document.activeElement && document.activeElement.id;
  renderBar(); renderTable(); renderFoot();
  if (focused && $(focused) && document.activeElement !== $(focused)) $(focused).focus();
  if (st.phase === "over") renderOver();
}
function renderBar() {
  const side = (name, points) => el("div", {className: "side"}, el("span", null, name), el("b", null, points),
    el("div", {className: "pips", "aria-hidden": "true"},
      ...Array.from({length: 12}, (_, i) => el("i", {className: i < points ? "on" : ""}))));
  $("bar").replaceChildren(
    el("div", {className: "stake"}, "Vale", el("b", null, st.stake)),
    el("div", {className: "score"}, side("Nós", st.score[0]), side("Eles", st.score[1])),
    el("button", {className: "quit", id: "quit", onclick: quit}, "Sair"));
}
function quit() {
  if (confirm("Sair agora dá a vitória para a outra dupla. Sair mesmo?")) {
    if (send({t: "leave"})) show("menu");
  }
}
function waiting(seat) {
  if (st.phase === "play") return seat === st.turn;
  if (st.phase === "respond") return seat % 2 !== st.asker % 2;
  if (st.phase === "eleven") return !!st.mustDecide === (seat % 2 === st.seat % 2);
  return false;
}
function renderTable() {
  const seats = st.players.map((player, seat) => {
    const p = pos(seat), active = waiting(seat);
    const node = el("div", {className: `seat p${p}` + (active ? " turn" : "") + (player.online ? "" : " off")});
    if (p) node.append(el("div", {className: "backs", "aria-hidden": "true"},
      ...Array.from({length: st.counts[seat]}, () => el("i"))));
    node.append(el("span", {className: "name"}, player.tag));
    const notes = [["Você", "", "Sua dupla", ""][p], seat === st.dealer && "dá as cartas", !player.online && "caiu, 60 s para voltar"];
    node.append(el("small", null, notes.filter(Boolean).join(" · ")));
    if (active && st.left !== null) {
      const bar = el("i");
      bar.style.animationDuration = st.limit + "s";
      bar.style.animationDelay = (st.left - st.limit) + "s";
      node.append(el("div", {className: "clock"}, bar));
    }
    if (bubble && bubble.seat === seat) node.append(el("div", {className: "bubble"}, bubble.text));
    return node;
  });
  const before = prev ? prev.table.length : 0;
  const played = st.table.map((entry, i) => card(entry.card, "div", {className:
    `play p${pos(entry.seat)}` + (i >= before && i === st.table.length - 1 ? " new" : "")
    + (st.trickSeat === entry.seat ? " best" : "")}));
  const vira = el("div", {className: "corner vira"}, card(st.vira),
    el("div", null, "Manilha", el("b", null, st.manilha)));
  const tricks = el("div", {className: "corner tricks"}, "Vazas", el("div", null,
    ...[0, 1, 2].map(i => {
      const t = st.tricks[i];
      const [cls, mark, label] = t === undefined ? ["", "", "não jogada"] : t === null ? ["tie", "=", "empate"]
        : t === "us" ? ["us", "N", "nossa"] : ["them", "E", "deles"];
      return el("i", {className: cls, role: "img", "aria-label": `Vaza ${i + 1}: ${label}`}, mark);
    })));
  $("table").replaceChildren(vira, tricks, ...seats, ...played);
  if (st.phase === "hand_end") {
    const r = st.result, who = r.side === "us" ? "Nós" : "Eles";
    $("table").append(el("div", {className: "banner"},
      el("b", null, r.side ? `${who} +${r.points}` : "Ninguém pontua"),
      r.why === "run" ? (r.side === "us" ? "A outra dupla correu." : "Sua dupla correu.")
        : r.why === "tie" ? "As três vazas empataram." : r.side === "us" ? "Sua dupla levou a mão." : "A outra dupla levou a mão."));
  }
}
function renderFoot() {
  const mine = st.phase === "play" && st.turn === st.seat;
  const act = (id, text, fn, hot, extra) => el("button", {className: "btn" + (hot ? " hot" : ""), id, onclick: fn, ...extra}, text);
  const acts = [];
  let status = "";
  if (st.mustDecide) {
    status = "Mão de onze: jogar valendo 3 ou correr e dar 1 ponto?";
    acts.push(el("div", {className: "mates"}, "Sua dupla tem", ...st.partnerHand.map(c => card(c))),
      act("yes", "Jogar", () => send({t: "respond", answer: "accept"}), true),
      act("no", "Correr", () => send({t: "respond", answer: "run"})));
  } else if (st.mustRespond) {
    status = `${st.players[st.asker].tag} pediu ${CALL[st.pending].toLowerCase().replace("!", "")}. Aceita valendo ${st.pending}?`;
    acts.push(act("yes", "Aceitar", () => send({t: "respond", answer: "accept"})),
      act("no", "Correr", () => send({t: "respond", answer: "run"})));
    if (st.higher) acts.push(act("up", CALL[st.higher], () => send({t: "respond", answer: "raise"}), true));
  } else if (mine) {
    status = st.blind ? "Mão de ferro: escolha uma carta sem ver." : covering ? "Escolha a carta que vai coberta." : "Sua vez.";
    if (st.canAsk) acts.push(act("ask", CALL[st.higher], () => send({t: "ask"}), true));
    if (st.canCover) acts.push(act("cover", "Jogar coberta", () => { covering = !covering; update(); }, false, {"aria-pressed": covering}));
  } else if (st.phase === "respond") status = "Esperando a outra dupla responder…";
  else if (st.phase === "eleven") status = "Mão de onze: a outra dupla está decidindo.";
  else if (st.phase === "play") status = st.turn === (st.seat + 2) % 4 ? "Vez da sua dupla." : `Vez de ${st.players[st.turn].tag}.`;
  else if (st.phase === "trick_end") {
    const t = st.tricks[st.tricks.length - 1];
    status = t === null ? "Vaza empatada." : t === "us" ? "A vaza é nossa." : "A vaza é deles.";
  }
  if ($("status").textContent !== status) $("status").textContent = status;
  document.title = mine || st.mustRespond || st.mustDecide ? "Sua vez! · Truco" : "Truco Online";
  $("acts").replaceChildren(...acts);
  $("hand").className = "hand" + (mine || st.mustDecide || st.mustRespond ? "" : " dim") + (covering ? " cover" : "");
  $("hand").replaceChildren(...st.hand.map((code, slot) => code
    ? card(code, "button", {id: "card" + slot, disabled: !mine, onclick: () => send({t: "play", slot, covered: covering})})
    : el("div", {className: "card gone"})));
}
function renderOver() {
  $("over-title").textContent = st.won ? "Vocês ganharam!" : "Vocês perderam";
  const quitter = st.forfeitSeat;
  $("over-text").textContent = (quitter !== null ? `${st.players[quitter].tag} abandonou a partida. ` : "")
    + `Placar final: ${st.score[0]} a ${st.score[1]}.`;
  $("over").hidden = false; document.title = "Fim de jogo · Truco"; $("again").focus();
}

/* ---- chat ---- */
function addChat(msg) {
  if (muted.has(msg.tag)) return;
  log.push(msg);
  if (log.length > 200) log.shift();
  if (!chatOpen || msg.scope !== scope) unread[msg.scope]++;
  renderChat();
}
function setScope(next) { scope = next; if (chatOpen) unread[scope] = 0; renderChat(); }
function openChat(open) {
  chatOpen = open; $("chat-box").hidden = !open; $("chat-open").hidden = open;
  if (open) unread[scope] = 0;
  renderChat();
}
function mute(who) {
  if (who === tag || !confirm(`Silenciar ${who} até o fim da partida?`)) return;
  muted.add(who); log = log.filter(m => m.tag !== who); renderChat();
}
function renderChat() {
  for (const s of ["all", "team"]) {
    $("tab-" + s).setAttribute("aria-selected", s === scope);
    $("tab-" + s).className = unread[s] ? "has" : "";
  }
  const total = unread.all + unread.team;
  $("unread").hidden = !total; $("unread").textContent = total;
  $("chat-text").placeholder = scope === "all" ? "Para a mesa toda" : "Só para sua dupla";
  const partner = st && st.players[(st.seat + 2) % 4], mate = partner && partner.tag;
  const lines = log.filter(m => m.scope === scope).map(m => el("p", null,
    el("button", {type: "button", title: m.tag === tag ? "" : "Silenciar", className: m.tag === tag || m.tag === mate ? "mate" : "",
      onclick: () => mute(m.tag)}, m.tag === tag ? "Você" : m.tag), " " + m.text));
  if (!lines.length) lines.push(el("p", {className: "empty"}, scope === "all"
    ? "A mesa toda lê o que você escrever aqui." : partner && partner.bot ? "Sua dupla é um bot e não lê mensagens."
    : "Só a sua dupla lê o que você escrever aqui."));
  $("log").replaceChildren(...lines); $("log").scrollTop = $("log").scrollHeight;
}

$("join").onclick = () => start("join");
$("join-bots").onclick = $("queue-bots").onclick = () => start("bots");
$("cancel").onclick = () => { send({t: "leave"}); show("menu"); };
$("again").onclick = () => start(mode);
$("to-menu").onclick = () => show("menu");
$("tab-all").onclick = () => setScope("all");
$("tab-team").onclick = () => setScope("team");
$("chat-open").onclick = () => { openChat(true); $("chat-text").focus(); };
$("chat-close").onclick = () => { openChat(false); $("chat-open").focus(); };
$("chat-text").oninput = () => $("count").textContent = 250 - $("chat-text").value.length;
$("chat-form").onsubmit = event => {
  event.preventDefault();
  const text = $("chat-text").value.trim();
  if (text && send({t: "chat", scope, text})) { $("chat-text").value = ""; $("count").textContent = 250; }
};
connect();
"""


def _csp_hash(text):
    digest = hashlib.sha256(text.encode()).digest()
    return f"'sha256-{base64.b64encode(digest).decode()}'"


PAGE = (
    '<!doctype html><html lang="pt-BR"><head><meta charset="utf-8">'
    '<meta name="viewport" content="width=device-width, initial-scale=1">'
    '<title>Truco Online</title><link rel="icon" href="data:,">'
    f"<style>{CSS}</style></head><body>{BODY}<script>{JS}</script></body></html>"
)
PAGE_HEADERS = {
    "Content-Security-Policy": (
        f"default-src 'none'; script-src {_csp_hash(JS)}; style-src {_csp_hash(CSS)}; "
        "img-src data:; connect-src 'self' ws: wss:; base-uri 'none'; "
        "form-action 'none'; frame-ancestors 'none'"),
    "Referrer-Policy": "no-referrer",
    "X-Content-Type-Options": "nosniff",
    "Cache-Control": "no-cache",
}


# --------------------------------------------------------------------------
# Testes das regras
# --------------------------------------------------------------------------

def selftest():
    def check(condition, name):
        if not condition:
            raise SystemExit(f"FALHOU: {name}")

    def refuses(action, *args):
        try:
            action(*args)
        except RuleError:
            return True
        return False

    def fresh(score=(0, 0)):
        game = Game()
        game.score = list(score)
        game.deal()
        return game

    # cartas
    check(manilha_for("7o") == "Q", "7 vira Q")
    check(manilha_for("3o") == "4", "3 vira 4")
    order = ["4o", "3p", "5o", "5e", "5c", "5p"]
    powers = [strength(card, "5") for card in order]
    check(powers == sorted(powers) and len(set(powers)) == 6, "ordem das manilhas")
    check(trick_winner([(0, "3o"), (1, "2p"), (2, "3e"), (3, "Ao")], "5") == 0,
          "empate entre parceiros não empata a vaza")
    check(trick_winner([(0, "3o"), (1, "3p"), (2, "4e"), (3, "Ao")], "5") is None,
          "empate entre duplas")
    check(trick_winner([(0, None), (1, None), (2, None), (3, "4o")], "5") == 3,
          "coberta perde de todas")

    # vazas
    for tricks, expected in [
        ([0], (False, None)), ([None], (False, None)), ([0, 1], (False, None)),
        ([None, None], (False, None)), ([1, 1], (True, 1)), ([0, None], (True, 0)),
        ([None, 1], (True, 1)), ([0, 1, 1], (True, 1)), ([0, 1, None], (True, 0)),
        ([None, None, 1], (True, 1)), ([None, None, None], (True, None)),
    ]:
        check(hand_winner(tricks) == expected, f"vazas {tricks}")

    # truco
    game = fresh()
    a = game.turn
    b = (a + 1) % 4
    check(refuses(game.ask, b), "truco fora da vez")
    check(refuses(game.play, a, 0, True), "coberta na primeira vaza")
    check(refuses(game.play, a, 3) and refuses(game.play, a, True)
          and refuses(game.play, a, "0"), "posição inválida")
    game.ask(a)
    check(refuses(game.play, a, 0), "jogar com truco pendente")
    check(refuses(game.respond, a, "accept"), "aceitar o próprio truco")
    game.respond(b, "raise")
    check(game.stake == 3 and game.pending == 6, "seis em cima do truco")
    game.respond(a, "accept")
    check(game.stake == 6 and game.can_ask(a), "quem aceitou pode aumentar")
    game.play(a, 0)
    check(not game.can_ask(b), "quem aumentou por último não aumenta de novo")

    game = fresh()
    a = game.turn
    game.ask(a)
    game.respond((a + 1) % 4, "run")
    check(game.score[a % 2] == 1 and game.phase == "hand_end", "correr do truco dá 1")

    game = fresh()
    a = game.turn
    b = (a + 1) % 4
    for seat, answer in [(b, "raise"), (a, "raise"), (b, "raise")]:
        if game.phase == "play":
            game.ask(a)
        game.respond(seat, answer)
    check(game.pending == 12 and refuses(game.respond, a, "raise"), "doze é o teto")
    game.respond(a, "run")
    check(game.score[b % 2] == 9, "correr do doze dá 9")

    # mão de onze e mão de ferro
    game = fresh((11, 4))
    check(game.phase == "eleven" and game.view(0)["partnerHand"] == game.hands[2],
          "mão de onze mostra as cartas do parceiro")
    check(game.view(1)["partnerHand"] is None and refuses(game.respond, 1, "accept"),
          "só a dupla com onze decide")
    game.respond(2, "accept")
    check(game.stake == 3 and not game.can_ask(game.turn), "mão de onze vale 3, sem truco")
    game = fresh((11, 4))
    game.respond(0, "run")
    check(game.score == [11, 5], "correr da mão de onze dá 1")
    game = fresh((11, 11))
    check(game.phase == "play" and game.view(0)["hand"] == ["back"] * 3,
          "mão de ferro esconde as próprias cartas")

    # partidas aleatórias: terminam e não vazam cartas
    for _ in range(2000):
        game = Game()
        for _ in range(5000):
            if game.phase == "over":
                break
            for seat in range(4):
                visible = {game.vira} | {c for _, c in game.table if c}
                if not game.blind:
                    visible |= {c for c in game.hands[seat] if c}
                if game.must_decide_eleven(seat):
                    visible |= set(game.hands[(seat + 2) % 4])
                seen = set(re.findall(r'"([4567QJKA23][oecp])"',
                                      json.dumps(game.view(seat))))
                check(seen <= visible, "visão não revela carta alheia")
            if game.phase in ("trick_end", "hand_end"):
                game.advance()
            elif game.phase == "play":
                seat = game.turn
                if game.can_ask(seat) and rng.random() < .15:
                    game.ask(seat)
                elif rng.random() < .1:
                    game.timeout()
                else:
                    slot = rng.choice([s for s in range(3) if game.hands[seat][s]])
                    game.play(seat, slot, game.can_cover(seat) and rng.random() < .2)
            else:
                seat = next(s for s in range(4)
                            if game.must_respond(s) or game.must_decide_eleven(s))
                can_raise = game.phase == "respond" and game.next_stake(game.pending)
                game.respond(seat, rng.choice(
                    ["accept", "run"] + (["raise"] if can_raise else [])))
        check(game.phase == "over" and max(game.score) == GOAL and min(game.score) < GOAL,
              "partida termina em 12")

    # bots: só fazem jogadas válidas e ganham de quem joga ao acaso
    def random_move(view):
        if view["mustRespond"] or view["mustDecide"]:
            return "respond", rng.choice(["accept", "run"])
        return "play", rng.choice([s for s in range(3) if view["hand"][s]]), False

    wins = 0
    for _ in range(300):
        game = Game()
        while game.phase != "over":
            if game.phase in ("trick_end", "hand_end"):
                game.advance()
                continue
            seat = game.turn if game.phase == "play" else next(
                s for s in range(4) if game.must_respond(s) or game.must_decide_eleven(s))
            action, *args = (random_move if seat % 2 else bot_move)(game.view(seat))
            getattr(game, action)(seat, *args)
        wins += game.winner == 0
    check(wins > 200, f"bots ganham do acaso ({wins} de 300)")
    print("Tudo certo.")


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        selftest()
    else:
        web.run_app(make_app(), host="0.0.0.0", port=int(os.environ.get("PORT", 8080)),
                    access_log=None)
