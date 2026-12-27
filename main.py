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
import struct
import sys
import time
import unicodedata
import zlib
from collections import deque

from aiohttp import WSMsgType, web

# --------------------------------------------------------------------------
# Configuração
# --------------------------------------------------------------------------

TURN_SECONDS = 30        # tempo para jogar ou decidir a mão de onze
RESPOND_SECONDS = 10     # tempo para responder ao truco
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
            raise RuleError("Sua dupla já respondeu.")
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
        self.limit = TURN_SECONDS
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
                delay = RESPOND_SECONDS if phase == "respond" else TURN_SECONDS
                action = self.game.timeout
                self.limit = delay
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
        view["limit"] = self.limit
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


async def touch_icon(request):
    return web.Response(body=TOUCH_ICON, content_type="image/png",
                        headers={"Cache-Control": "public, max-age=86400"})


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
    app.router.add_get("/apple-touch-icon.png", touch_icon)
    app.on_shutdown.append(close_sockets)
    return app


# --------------------------------------------------------------------------
# Página
# --------------------------------------------------------------------------

CSS = r"""
@font-face { font-family: Pixel; src: url(data:font/woff2;base64,@FONT@) format("woff2"); }
:root {
  --floor: #123f39; --enamel: #f3b933; --enamel-dark: #c07f0e;
  --paper: #fff8e6; --paper-dark: #cdbb8e; --ink: #1f1a12; --soft: #6a5f4b;
  --red: #c42d1e; --red-dark: #84190f; --blue: #1b5c94; --blue-dark: #0f3a61;
  --dark: #2c7466; --p: 4px;
  --sides: env(safe-area-inset-left) - env(safe-area-inset-right); --ends: env(safe-area-inset-top) - env(safe-area-inset-bottom);
  --safe: env(safe-area-inset-top) env(safe-area-inset-right) env(safe-area-inset-bottom) env(safe-area-inset-left);
}
* { box-sizing: border-box; margin: 0; }
[hidden] { display: none !important; }
html { height: 100%; overscroll-behavior: none; -webkit-text-size-adjust: 100%; text-size-adjust: 100%; font-size: clamp(20px, 1.25vh + 11px, 30px); }
body {
  position: fixed; inset: 0; font: 1rem/1.25 Pixel, "Courier New", monospace; color: var(--paper); overflow: hidden;
  background: var(--floor) url("@TILE@") 0 0 / 96px 96px; -webkit-font-smoothing: none;
}
button, input { font: inherit; color: inherit; border: 0; border-radius: 0; }
button { cursor: pointer; touch-action: manipulation; }
button, .table, .strip, .hand { -webkit-tap-highlight-color: transparent; -webkit-user-select: none; user-select: none; }
button:focus-visible, input:focus-visible { outline: var(--p) solid #fff; outline-offset: var(--p); }
h1, h2, b, strong { font-weight: 400; }

/* moldura de pixels: quatro sombras deslocadas deixam os cantos chanfrados */
.btn, .mode, .card, .plaque, .bubble, .mates, .strip, #chat-box, #over > div, #toast, .lesson, .step, .ladder li {
  --line: var(--ink);
  --frame: 0 calc(var(--p) * -1) var(--line), 0 var(--p) var(--line),
    calc(var(--p) * -1) 0 var(--line), var(--p) 0 var(--line);
  box-shadow: var(--frame);
}
.btn { min-height: 48px; padding: 6px 20px 10px; font-size: 1.25rem; background: var(--paper); color: var(--ink);
  --shade: var(--paper-dark); box-shadow: var(--frame), inset 0 calc(var(--p) * -1) var(--shade); }
@media (hover: hover) { .btn:hover:enabled, .mode:hover:enabled { filter: brightness(1.08); } }
.btn:active:enabled { padding: 10px 20px 6px; box-shadow: var(--frame), inset 0 var(--p) var(--shade); }
.btn.hot { background: var(--red); color: #fff; --shade: var(--red-dark); }
.btn[aria-pressed=true] { background: var(--blue); color: #fff; --shade: var(--blue-dark); }
.btn:disabled { opacity: .5; cursor: default; }

/* menu, busca e tutorial */
.screen { height: 100dvh; overflow: auto; display: grid; place-items: center; padding: 28px 24px; }
.panel { width: min(620px, 100%); }
.panel > * { min-width: 0; }
.hero { display: flex; gap: 22px; margin: 6px 6px 26px; --cw: clamp(58px, min(11vh, 18vw), 112px); }
.hero .card { animation: bob 1.6s steps(2) infinite; }
.hero .card:nth-child(even) { animation-delay: -.8s; }
@keyframes bob { 50% { transform: translateY(calc(var(--p) * -2)); } }
h1 { font-size: clamp(5.6rem, 32vw, 11rem); line-height: .72; margin: 0 0 1.4rem; color: var(--enamel); text-transform: uppercase;
  text-shadow: 4px 4px var(--red), 8px 8px var(--red-dark), 12px 12px var(--ink); }
.lead { margin: 0 0 1.2rem; font-size: 1.3rem; }
.modes { display: grid; gap: 18px; }
.mode { text-align: left; padding: 14px 18px 18px; background: var(--enamel); color: var(--ink); font-size: 1.1rem;
  --shade: var(--enamel-dark); box-shadow: var(--frame), inset 0 calc(var(--p) * -1) var(--shade); }
.mode strong { display: block; font-size: 2.1rem; line-height: 1; }
.mode.alt { background: var(--paper); --shade: var(--paper-dark); }
.mode.learn { background: var(--blue); color: #fff; --shade: var(--blue-dark); }
.mode:disabled { background: #0c2b27; color: #b9cdc5; cursor: default; box-shadow: var(--frame); }
.note { margin: 1.2rem 0; color: #cfe0d8; }
.tag-big { font-size: 4.4rem; line-height: 1; color: var(--enamel); text-shadow: 4px 4px var(--ink); }
.places { display: flex; gap: 20px; margin: 1.5rem 6px 1.2rem; --cw: clamp(56px, 10vh, 92px); }
.places i { width: var(--cw); height: calc(var(--cw) * 26 / 18); background: #0c2b27; } .places i .card { width: 100%; }
.nav { display: flex; flex-wrap: wrap; gap: 18px; margin-top: 1.3rem; }
#queue-left { margin: 4px 0 0; min-height: 2.5em; }
#queue-text { margin: 0; }

#tutorial .panel { width: min(860px, 100%); }
.steps { display: flex; gap: 12px; margin: 0 var(--p) 1.2rem; }
.step { flex: 1; height: 12px; background: #0c2b27; }
.step.on { background: var(--enamel); }
.lesson { background: var(--paper); color: var(--ink); padding: 1.1rem 1.4rem 1.4rem; margin: 0 var(--p);
  --cw: min(104px, 12.5dvh); --tight: min(62px, 8dvh); min-height: min(480px, 66dvh); }
.lesson h2 { font-size: 2.3rem; line-height: 1; color: var(--red); margin-bottom: .6rem; outline: none; }
.lesson p { font-size: 1.2rem; margin-bottom: .8rem; }
.row { display: flex; flex-wrap: wrap; gap: calc(var(--cw) / 9 + 8px); margin: 1rem 0; padding: calc(var(--cw) / 18); align-items: flex-end; }
.row.tight { --cw: var(--tight); }
.row figure { display: grid; justify-items: center; line-height: 1.1; } .row figcaption { margin-top: 8px; }
@media (hover: hover) { .row button.card:hover:enabled { transform: translateY(calc(var(--p) * -1)); } }
.row.quiz { flex-wrap: nowrap; align-items: flex-start; --cw: min(112px, 14dvh); } .row.quiz figure { margin-right: calc(var(--cw) / 5); }
.row .card { --line: var(--ink); } .row .man { --line: var(--blue); } .row .best { --line: var(--enamel-dark); }
.row .right { --line: #1d7a3a; } .row .wrong { opacity: .4; } .row .pick { --line: var(--red); }
.ladder { display: flex; flex-wrap: wrap; gap: 14px; margin: 1rem 4px; padding: 0; list-style: none; }
.ladder li { background: var(--ink); color: var(--paper); padding: 6px 16px 10px; font-size: 1.1rem; line-height: 1.1; text-align: center; box-shadow: none; }
.ladder b { display: block; font-size: 2.2rem; line-height: .9; color: var(--enamel); }
.reply { display: flex; flex-wrap: wrap; gap: 0 20px; align-items: center; margin-right: var(--p); } #answer { flex: 1 1 320px; min-height: 2.3em; } .reply .btn { margin-left: var(--p); }

/* cartas: tudo desenhado numa grade de 18 por 26 pixels, moldura incluída */
.card { position: relative; flex: none; display: block; width: var(--cw); height: calc(var(--cw) * 26 / 18); padding: 0;
  --p: calc(var(--cw) / 18); background: #fffdf4; color: var(--ink);
  box-shadow: var(--frame), inset 0 calc(var(--p) * -1) var(--paper-dark); }
.card svg { position: absolute; inset: 0; width: 100%; height: 100%; display: block; }
.card.man { --line: var(--blue); background: #cfe8ff; box-shadow: var(--frame), inset 0 calc(var(--p) * -1) #8fb9dd; }
.card.best { z-index: 2; --line: var(--enamel); }

/* partida */
#game { height: 100dvh; overflow: clip; display: grid; }
.bar { grid-area: bar; display: flex; align-items: center; gap: 14px; background: var(--ink);
  padding: env(safe-area-inset-top) calc(16px + env(safe-area-inset-right)) 0 calc(16px + env(safe-area-inset-left)); }
.score { flex: 1; display: flex; justify-content: center; gap: 34px; }
.side { display: grid; grid-template-columns: auto auto; column-gap: 10px; align-items: center; justify-content: space-between; }
.side b { font-size: 2.5rem; line-height: .8; text-align: right; }
.side span { font-size: 1.3rem; line-height: 1; }
.side.us span { color: #8cc6f5; } .side.them span { color: #ff9a86; }
.pips { grid-column: 1 / 3; display: flex; gap: 4px; margin-top: 4px; }
.pips i { width: 10px; height: 8px; background: #554c3c; } .pips i.on { background: var(--enamel); }
.stake { display: flex; align-items: center; gap: 8px; font-size: 1.15rem; line-height: 1; min-width: 3.4rem; }
.stake b { font-size: 2.5rem; line-height: .8; color: var(--enamel); }
.quit { min-width: 44px; min-height: 44px; padding: 0 4px; background: none; text-decoration: underline; font-size: 1.05rem; }

/* mesa redonda: tudo se mede pelo espaço que sobrou para ela (cqw, cqh) */
.table { grid-area: table; position: relative; min-width: 0; min-height: 0; margin: 8px; container-type: size; display: grid; place-items: center; }
.table > * { --w: min(100cqw, 190cqh); --h: min(100cqh, 104cqw); --rim: calc(var(--p) * 5); --lab: 1.35rem;
  --tc: min((var(--h) - var(--rim) * 2 - var(--lab) - var(--p) * 2 - 14px) / 3.18, var(--w) / 3.8, 180px); }
.ring { position: relative; width: var(--w); height: var(--h); --cw: var(--tc); }
.felt { position: absolute; inset: 0; width: 100%; height: 100%; image-rendering: pixelated; }
.seat { position: absolute; width: var(--cw); height: calc(var(--cw) * 26 / 18); }
.p2 { left: calc(50% - var(--cw) / 2); top: calc(var(--rim) + var(--lab) + var(--cw) / 18); }
.p0 { left: calc(50% - var(--cw) / 2); bottom: calc(var(--rim) + var(--p) * 2 + 5px + var(--cw) / 18); }
.p1, .p3 { top: calc(50% - var(--cw) * .72 + 4px); } .p1 { right: 7.5%; } .p3 { left: 7.5%; }
.label { position: absolute; left: 50%; transform: translateX(-50%); display: flex; flex-direction: column; align-items: center; line-height: 1; white-space: nowrap;
  top: calc(100% + var(--cw) / 18 + 4px); }
.p2 .label { flex-direction: row; gap: 6px; top: auto; bottom: calc(100% + var(--cw) / 18 + 2px); }
.name { font-size: 1.05rem; padding: 0 5px 3px; background: var(--red); }
.p2 .name { background: var(--blue); }
.seat.turn .name { background: var(--enamel); color: var(--ink); }
.seat.off .name { text-decoration: line-through; }
.label small { font-size: .9rem; text-shadow: 1px 1px var(--ink), -1px 1px var(--ink), 1px -1px var(--ink), -1px -1px var(--ink); }
.slot { width: 100%; height: 100%; display: flex; align-items: center; justify-content: center; background: #0d332e99; box-shadow: 0 0 0 3px #0d332e; color: #cfe0d8; }
.seat.turn .slot { box-shadow: 0 0 0 3px var(--enamel); }
.slot > .mini { --cw: calc(var(--tc) * .2); margin: 0 calc(var(--tc) * .03); }
.new { animation: drop .2s steps(3); }
@keyframes drop { from { opacity: 0; scale: 1.4; } }

/* nos cantos, fora da roda: vira, manilha e vazas */
.plaque { position: absolute; z-index: 1; background: var(--ink); line-height: 1; font-size: 1rem; }
.vira { position: absolute; z-index: 1; left: calc(var(--cw) / 18 + 1px); top: calc(var(--cw) / 18 + 1px);
  --cw: min(var(--tc) * .74, (var(--h) / 2 - var(--tc) * .76 - 10px) / 1.6); }
.manilha { right: 3px; top: 3px; padding: 4px 7px 6px; text-align: center; }
.manilha svg { display: block; height: calc(var(--tc) * .36); margin: 5px auto 0; }
.tricks { right: 3px; bottom: 3px; padding: 4px 6px 5px; display: flex; align-items: center; gap: 7px; }
.tricks div { display: flex; gap: 4px; }
.tricks i { width: 1.3rem; height: 1.3rem; border: 3px solid #554c3c; font-style: normal; line-height: .85rem; text-align: center; color: #fff; }
.tricks i.us { background: var(--blue); } .tricks i.them { background: var(--red); }
.tricks i.tie { background: var(--paper); color: var(--ink); }

.bubble { position: absolute; z-index: 5; left: 50%; top: calc(100% + 1.2rem); transform: translate(-50%, -50%); white-space: nowrap; --line: var(--ink);
  background: #fff; color: var(--red); padding: 2px 12px 8px; font-size: 1.9rem; line-height: 1; animation: shake .3s steps(3); }
.p2 .bubble { top: calc(var(--cw) / -18); transform: translate(-50%, -100%); } .p0 .bubble { top: 78%; }
.p1 .bubble { left: auto; right: -8px; transform: translate(0, -50%); } .p3 .bubble { left: -8px; transform: translate(0, -50%); }
@keyframes shake { 0% { translate: 0 -8px; } 33% { translate: -8px 0; } 66% { translate: 8px 0; } }
.seat.hide { visibility: hidden; }
.mates { position: absolute; z-index: 4; bottom: calc(50% - var(--h) / 2 + var(--rim) + 6px); background: var(--ink); --line: var(--paper); padding: 6px 14px 14px; text-align: center; line-height: 1; }
.mates > div { display: flex; --cw: calc(var(--tc) * .95); gap: calc(var(--cw) / 9 + 5px); margin-top: calc(var(--cw) / 18 + 8px); }

.strip { grid-area: strip; display: flex; align-items: center; gap: 12px; min-width: 0; padding: 2px 12px 5px; background: var(--ink); }
#status { flex: 1; min-width: 0; line-height: 1; }
#status b { display: block; font-size: 1.45rem; line-height: 1; } #status small { display: block; font-size: 1rem; line-height: 1; opacity: .9; }
.strip.turn { background: var(--blue); } .strip.call { background: var(--red-dark); } .strip.call b { color: var(--enamel); }
.strip.won { background: var(--enamel); color: var(--ink); } .strip.lost { background: var(--red); }
.clock { font-size: 2.6rem; line-height: .9; min-width: 1.2em; text-align: right; color: var(--enamel); }
.clock.hurry { color: #fff; background: var(--red); padding: 0 6px 4px; animation: blink .6s steps(2) infinite; }
@keyframes blink { 50% { opacity: .45; } }

.hand { grid-area: hand; justify-self: center; align-self: center; --cw: var(--hand); padding: calc(var(--cw) / 18) 0; display: flex; gap: calc(var(--cw) / 9 + 6px); }
.hand .card { transition: transform .1s steps(2); }
.hand .card:enabled { --line: var(--enamel); }
.hand .card:disabled { cursor: default; }
@media (hover: hover) { .hand .card:enabled:hover { transform: translateY(calc(var(--p) * -1)); } }
.hand .card:enabled:active { transform: translateY(calc(var(--p) * -1)); }
.hand .gone { visibility: hidden; }
.hand.dim .card { filter: brightness(.84); }
.hand.cover .card { filter: grayscale(1) brightness(.6); }

.deck { grid-area: deck; display: flex; gap: 14px; min-width: 0; }
#acts { flex: 1; display: flex; gap: 14px; min-width: 0; }
#acts .btn { flex: 1 1 0; white-space: nowrap; max-width: 300px; }

/* chat */
#chat { position: relative; z-index: 10; color: var(--ink); }
#chat-open { position: relative; flex: none; }
#chat-open.open { visibility: hidden; }
#unread { position: absolute; top: -12px; right: -12px; min-width: 26px; height: 26px; padding: 0 6px; background: var(--red); color: #fff;
  font-size: 1.1rem; line-height: 24px; }
#chat-box { position: fixed; left: 16px; bottom: 16px; width: min(350px, calc(100vw - 32px)); height: min(420px, 60dvh); display: flex; flex-direction: column; background: var(--paper); }
.tabs { display: flex; background: var(--ink); color: var(--paper); }
.tabs button { min-height: 48px; padding: 0 16px 4px; background: none; font-size: 1.15rem; }
.tabs button[aria-selected=true] { background: var(--paper); color: var(--ink); }
.tabs .has::after { content: ""; display: inline-block; width: 8px; height: 8px; margin-left: 6px; background: var(--enamel); }
#chat-close { margin-left: auto; }
#log { flex: 1; overflow-y: auto; padding: 10px 14px; font-size: 1.05rem; line-height: 1.15; }
#log p { overflow-wrap: anywhere; margin-bottom: 6px; }
#log button { padding: 0; background: none; color: var(--red); text-decoration: underline; }
#log .mate { color: var(--blue); }
@media (pointer: coarse) { #log button { padding: 8px 4px 8px 0; margin: -6px 0; } }
#log .empty { color: var(--soft); }
#chat form { display: flex; align-items: center; gap: 8px; padding: 10px; border-top: var(--p) solid var(--paper-dark); }
#chat input { flex: 1; min-width: 0; height: 44px; padding: 0 10px 3px; border: 3px solid var(--ink); background: #fff; }
#chat form .btn { min-height: 44px; padding: 0 12px 4px; font-size: 1.1rem; background: var(--ink); color: var(--paper); box-shadow: none; }
#count { color: var(--soft); min-width: 1.7em; text-align: right; }

#over { position: fixed; inset: 0; z-index: 20; display: grid; place-items: center; background: #000b; padding: 24px; }
#over > div { background: var(--paper); color: var(--ink); padding: 1.6rem 1.4rem; text-align: center; width: min(520px, 100%); }
#over h2 { font-size: 3.4rem; line-height: .9; color: var(--red); }
#over p { margin: 1rem 0 1.3rem; font-size: 1.25rem; }
#over .btn { margin: 8px; }
#toast { position: fixed; z-index: 30; top: calc(12px + env(safe-area-inset-top)); left: 50%; transform: translateX(-50%); width: max-content; max-width: 88vw;
  background: var(--ink); color: var(--paper); --line: var(--enamel); padding: 8px 20px 12px; font-size: 1.15rem;
  overflow: hidden; overflow-wrap: anywhere; max-height: 6.2rem; }

/* computador: chat à esquerda, mão no centro, botões à direita */
@media (min-width: 1000px) {
  :root { --chat: 0px; --hand: min(18.5dvh, 210px, (100vw - var(--chat) - 390px) / 3.34); }
  :root:has(#game.chatting:not([hidden])) { --chat: 370px; }
  #menu .panel { width: min(1160px, 100%); display: grid; grid-template-columns: 1.1fr 1fr; gap: 72px; align-items: center; }
  #game { grid-template: "bar bar bar" 3.2rem "table table table" minmax(0, 1fr) "strip hand deck" auto / minmax(0, 1fr) auto minmax(0, 1fr);
    row-gap: 10px; padding: 0 max(20px, env(safe-area-inset-right)) calc(16px + env(safe-area-inset-bottom)) calc(max(20px, env(safe-area-inset-left)) + var(--chat)); }
  .bar { margin: 0 -20px 0 calc(-20px - var(--chat)); }
  .name { font-size: 1.2rem; } .label small { font-size: 1rem; } .table > * { --lab: 1.6rem; }
  .strip { width: min(100% - 24px, 300px); justify-self: end; align-self: center; margin-right: 24px; flex-direction: column; align-items: stretch; gap: 4px; padding: 10px 14px 12px; min-height: 8.4rem; justify-content: center; text-align: center; }
  #status { flex: none; } #status small { margin-top: 6px; } .clock { text-align: center; font-size: 3.2rem; }
  .deck { padding-left: 24px; align-items: center; } #acts { flex-direction: column; max-width: 220px; } #acts .btn { flex: none; padding-left: 8px; padding-right: 8px; }
  #chat-open { position: fixed; left: 20px; bottom: 20px; }
  #chat-box { left: 20px; bottom: 20px; }
}
@media (min-width: 1000px) and (max-width: 1199px) {
  :root:has(#game.chatting:not([hidden])) { --chat: 290px; } #chat-box { width: 280px; }
}
/* celular em pé e tablet: tudo na largura da tela, botões perto do polegar */
@media (max-width: 999px) {
  :root { --hand: min((100vw - 36px - var(--sides)) / 3.34, 17dvh, 190px); }
  #game { grid-template: "bar" calc(3.2rem + env(safe-area-inset-top)) "table" minmax(0, 1fr) "strip" 2.8rem "hand" auto "deck" 50px / minmax(0, 1fr); row-gap: 14px;
    padding-bottom: calc(14px + env(safe-area-inset-bottom)); }
  .strip, .deck { margin: 0 calc(16px + env(safe-area-inset-right)) 0 calc(16px + env(safe-area-inset-left)); }
  .hero { --cw: min(7.4dvh, 18vw); margin-bottom: 20px; } h1 { font-size: clamp(5rem, 22vw, 7.4rem); }
  #chat-box { left: 0; right: 0; bottom: var(--keyboard, 0px); width: auto; padding-bottom: env(safe-area-inset-bottom);
    height: min(460px, calc(var(--view, 100dvh) * .7)); }
  #chat-close { min-width: 80px; } #acts .btn { max-width: none; }
}
@media (max-width: 760px) {
  :root { --p: 3px; }
  .screen { padding: calc(18px + env(safe-area-inset-top)) calc(18px + env(safe-area-inset-right)) calc(18px + env(safe-area-inset-bottom)) calc(18px + env(safe-area-inset-left)); }
  .hero { margin-bottom: 20px; gap: 18px; --cw: min(9.5dvh, 17vw); } h1 { font-size: 5.6rem; margin-bottom: 1rem; }
  .lead { font-size: 1.1rem; line-height: 1.15; margin-bottom: .7rem; } .note { margin: .7rem 0 1rem; line-height: 1.1; }
  .modes { gap: 14px; } .mode { padding: 7px 14px 11px; font-size: 1rem; line-height: 1.1; } .mode strong { font-size: 1.6rem; }
  .btn { padding-left: 12px; padding-right: 12px; font-size: 1.15rem; } .btn:active:enabled { padding-left: 12px; padding-right: 12px; }

  :root { --hand: min((100vw - 30px - var(--sides)) / 3.34, 16.6dvh); }
  #game { grid-template-rows: calc(max(50px, 2.6rem) + env(safe-area-inset-top)) minmax(0, 1fr) max(46px, 2.35rem) auto 48px; row-gap: 9px; padding-bottom: calc(10px + env(safe-area-inset-bottom)); }
  .stake { gap: 5px; font-size: 1rem; } .stake b { font-size: 2.1rem; }
  .bar { gap: 6px; padding-left: calc(8px + env(safe-area-inset-left)); padding-right: calc(8px + env(safe-area-inset-right)); }
  .score { gap: 20px; } .side b { font-size: 2.1rem; } .side span { font-size: 1.15rem; } .pips { gap: 2px; } .pips i { width: 7px; height: 6px; }
  .strip, .deck { margin: 0 calc(12px + env(safe-area-inset-right)) 0 calc(12px + env(safe-area-inset-left)); }
  .table { margin: 0 calc(6px + env(safe-area-inset-right)) 0 calc(6px + env(safe-area-inset-left)); }
  .bubble { font-size: 1.6rem; padding: 0 9px 5px; }
  #status b { font-size: 1.3rem; } #status small { font-size: .95rem; } .clock { font-size: 2.3rem; }
  .deck, #acts { gap: 12px; }

  /* tutorial: cabe na tela, com os botões sempre no mesmo lugar */
  #tutorial { padding: 0; place-items: stretch; overflow: hidden; }
  #tutorial .panel { height: 100dvh; display: flex; flex-direction: column; gap: 12px;
    padding: calc(14px + env(safe-area-inset-top)) 14px calc(14px + env(safe-area-inset-bottom)); }
  .steps { gap: 8px; margin: 0 var(--p); } .step { height: 9px; }
  .lesson { flex: 1; min-height: 0; overflow-y: auto; padding: .8rem .9rem; --cw: min((100vw - 96px) / 4.6, 11.5dvh); --tight: min((100vw - 96px) / 5.7, 7.6dvh); }
  .row.quiz { --cw: calc((100vw - 104px) / 6); }
  .lesson h2 { font-size: 1.8rem; margin-bottom: .4rem; } .lesson p { font-size: 1.05rem; line-height: 1.12; margin-bottom: .5rem; }
  .row { margin: .6rem 0; } .ladder { gap: 6px; margin: .6rem 0; } .ladder li { padding: 3px 9px 7px; font-size: 1rem; } .ladder b { font-size: 1.8rem; }
  .lesson .btn { min-height: 44px; font-size: 1.1rem; }
  .nav { margin: 0 var(--p) var(--p); gap: 13px; flex-wrap: nowrap; } #tutorial .nav .btn { flex: 1 1 auto; }
}
/* celular baixo: a vira entra na fileira das cartas */
@media (max-width: 760px) and (max-height: 720px) and (max-aspect-ratio: 5/4) { .mode[disabled] { display: none; } }
@media (max-width: 760px) and (max-height: 600px) and (max-aspect-ratio: 5/4) {
  html { font-size: 18px; }
  #menu .hero { display: none; } .mode strong { font-size: 1.45rem; } .modes { gap: 12px; } h1 { font-size: 4.6rem; margin-bottom: .8rem; }
  #game { grid-template-rows: 46px minmax(0, 1fr) 42px auto 46px; row-gap: 8px; }
  .plaque { font-size: .9rem; } .tricks i { width: 1.1rem; height: 1.1rem; border-width: 2px; line-height: .8rem; } .tricks div { gap: 3px; } .tricks { padding: 2px 3px; } .tricks span { display: none; } .p1, .p3 { top: calc(50% - var(--cw) * .72 - 1px); }
  .name { font-size: .95rem; padding: 0 3px 2px; } .label small { font-size: .8rem; } .table > * { --lab: 1.15rem; --rim: calc(var(--p) * 4); }
  .lesson { --cw: min((100vw - 96px) / 4.6, 11dvh); --tight: min((100vw - 96px) / 5.7, 8dvh); padding: .5rem .8rem; }
  .row { margin: .45rem 0; }
}
@media (max-width: 760px) and (max-height: 500px) and (max-aspect-ratio: 5/4) {
  html { font-size: 16.5px; }
  #menu .note { display: none; } .screen { padding: 12px 16px; } .lead { font-size: 1.05rem; } .mode { padding: 4px 12px 8px; }
  #game { grid-template-rows: 46px minmax(0, 1fr) 38px auto 44px; row-gap: 6px; padding-bottom: 6px; }
  .bar .pips { display: none; } .stake b { font-size: 1.9rem; } .btn { min-height: 44px; } #status b { font-size: 1.15rem; } #status small { font-size: .9rem; } .clock { font-size: 2rem; }
  .mates { padding: 3px 10px 9px; }
  #tutorial .panel { gap: 9px; padding: 10px; } #tutorial .nav .btn { padding: 2px 8px 6px; }
  .lesson { --cw: min((100vw - 90px) / 4.6, 10dvh); --tight: min((100vw - 90px) / 5.7, 8.2dvh); padding: .4rem .7rem; } .lesson h2 { font-size: 1.5rem; margin-bottom: .2rem; } .lesson p { font-size: 1rem; margin-bottom: .3rem; } .row { margin: .3rem 0; } .row figcaption { margin-top: 5px; }
}
/* celular deitado: mesa de um lado, mão e botões do outro */
@media (max-height: 560px) and (min-aspect-ratio: 5/4) {
  @media (max-width: 640px) { .tricks span { display: none; } .tricks { padding: 3px 4px; } }
  :root { --p: 3px; --deck: calc(41vw - 10px); --hand: min((var(--deck) - 14px) / 3.34, (100dvh - 182px - var(--ends)) / 1.56); }
  html { font-size: 18px; } .hero { display: none; }
  .screen { padding: 14px calc(20px + env(safe-area-inset-right)) 14px calc(20px + env(safe-area-inset-left)); }
  #menu .panel { width: 100%; display: grid; grid-template-columns: 1fr 1.1fr; gap: 32px; align-items: center; }
  h1 { font-size: clamp(4.4rem, 13vw, 6.4rem); margin-bottom: 1rem; } .lead { font-size: 1.1rem; margin-bottom: .6rem; } .note { margin: .5rem 0 0; }
  .modes { gap: 12px; } .mode { padding: 4px 14px 8px; font-size: 1rem; line-height: 1.1; } .mode strong { font-size: 1.45rem; }
  .tag-big { font-size: 3rem; } .places { margin: .6rem 0 .5rem; --cw: 34px !important; } #queue-left { min-height: 0; } .nav { margin-top: .6rem; }
  #game { grid-template: "bar bar" 46px "table strip" 48px "table hand" minmax(0, 1fr) "table deck" auto / minmax(0, 1fr) var(--deck); gap: 10px 14px;
    padding: 0 max(12px, env(safe-area-inset-right)) calc(10px + env(safe-area-inset-bottom)) max(12px, env(safe-area-inset-left)); }
  .bar { margin: 0 calc(-1 * max(12px, env(safe-area-inset-right))) 0 calc(-1 * max(12px, env(safe-area-inset-left))); }
  .stake { font-size: 1rem; } .side b, .stake b { font-size: 1.9rem; } .pips { margin-top: 2px; } .pips i { height: 5px; }
  .table { margin: 0; } .strip, .deck { margin: 0; justify-self: stretch; align-self: stretch; width: auto; }
  .plaque { font-size: .9rem; } .name { font-size: 1rem; padding: 0 4px 2px; } .label small { font-size: .85rem; } .table > * { --lab: 1.2rem; --rim: calc(var(--p) * 4); }
  .bubble { font-size: 1.6rem; padding: 0 9px 5px; }
  #status b { font-size: 1.25rem; } #status small { font-size: .9rem; } .clock { font-size: 2.1rem; }
  .deck { padding: 0; align-items: end; gap: 10px; } #acts { flex-flow: row wrap; max-width: none; gap: 10px; } #acts .btn { flex: 1 1 auto; }
  @media (max-width: 640px) { #status small { font-size: .8rem; } .strip { padding: 2px 8px 5px; gap: 6px; } }
  .btn { min-height: 44px; padding: 2px 9px 6px; font-size: 1.1rem; } .btn:active:enabled { padding: 6px 9px 2px; }
  #chat-open { position: relative; left: auto; bottom: auto; }
  #chat-box { left: auto; right: 0; bottom: var(--keyboard, 0px); width: min(400px, 100vw); height: min(440px, calc(var(--view, 100dvh) - 6px)); }

  #tutorial { padding: 0; place-items: stretch; overflow: hidden; }
  #tutorial .panel { width: 100%; height: 100dvh; display: grid; grid-template: "lesson lesson" minmax(0, 1fr) "steps nav" auto / 110px 1fr; gap: 10px 16px;
    padding: 10px calc(12px + env(safe-area-inset-right)) calc(10px + env(safe-area-inset-bottom)) calc(12px + env(safe-area-inset-left)); }
  .steps { grid-area: steps; margin: 0 var(--p); gap: 5px; align-self: center; } .step { height: 10px; box-shadow: none; } .nav { grid-area: nav; }
  .lesson { grid-area: lesson; min-height: 0; overflow-y: auto; padding: .5rem 1rem; --cw: min(15dvh, 9vw, (50vw - 90px) / 4.9); --tight: min(12dvh, (50vw - 60px) / 5.75); }
  .split .flow { columns: 2; column-gap: 1.6rem; } .split .flow > * { break-inside: avoid; } .split .flow > .row:first-child { margin-top: 0; }
  .row.quiz { --cw: min(16.5dvh, 11vw); }
  .lesson h2 { font-size: 1.6rem; margin-bottom: .3rem; } .lesson p { font-size: 1.05rem; line-height: 1.12; margin-bottom: .4rem; }
  .row { margin: .5rem 0; } .ladder { margin: .5rem 0; } .ladder li { padding: 2px 12px 6px; } .ladder b { font-size: 1.7rem; }
  .nav { margin: 0 var(--p) var(--p); flex-wrap: nowrap; } #tutorial .nav .btn { flex: 1 1 auto; min-height: 44px; }
}
@media (prefers-reduced-motion: reduce) {
  .bubble, .new, .hero .card, .clock.hurry { animation: none; } .hand .card { transition: none !important; }
}
"""

BODY = r"""
<main id="menu" class="screen">
  <div class="panel">
    <div>
    <div class="hero" id="hero" aria-hidden="true"></div>
    <h1>Truco</h1>
    <p class="lead">Quatro na mesa, dois contra dois. Escolha o modo e a gente acha o resto da turma.</p>
    <p class="note">Sem cadastro. Nada é gravado: seu código e suas mensagens somem no fim da sessão.</p>
    </div>
    <div class="modes">
      <button class="mode" id="join"><strong>Paulista</strong>A vira define a manilha. Vai a 12.</button>
      <button class="mode alt" id="join-bots"><strong>Paulista com bots</strong>Começa na hora: você e três bots.</button>
      <button class="mode learn" id="learn"><strong>Aprender a jogar</strong>Tutorial rápido, com cartas para testar.</button>
      <button class="mode" disabled><strong>Mineiro</strong>Em breve.</button>
    </div>
  </div>
</main>

<main id="tutorial" class="screen" hidden>
  <div class="panel">
    <div class="steps" id="steps" role="img"></div>
    <div class="lesson" id="lesson"></div>
    <div class="nav" id="nav"></div>
  </div>
</main>

<main id="queue" class="screen" hidden>
  <div class="panel">
    <p>Seu código nesta sessão</p>
    <p class="tag-big" id="my-tag"></p>
    <div class="places" id="places" aria-hidden="true"><i></i><i></i><i></i><i></i></div>
    <p class="lead" id="queue-text" aria-live="polite"></p>
    <p class="note" id="queue-left"></p>
    <div class="nav">
      <button class="btn hot" id="queue-bots">Jogar só com bots</button>
      <button class="btn" id="cancel">Sair da fila</button>
    </div>
  </div>
</main>

<main id="game" hidden>
  <div class="bar" id="bar"></div>
  <div class="table" id="table"></div>
  <div class="strip" id="strip"><p id="status" aria-live="polite"></p><span class="clock" id="clock" hidden></span></div>
  <div class="hand" id="hand"></div>
  <div class="deck">
    <button class="btn" id="chat-open">Chat<span id="unread" hidden></span></button>
    <div id="acts"></div>
  </div>
</main>

<aside id="chat" hidden aria-label="Chat">
  <div id="chat-box" hidden>
    <div class="tabs" role="tablist">
      <button role="tab" id="tab-all" aria-controls="log">Global</button>
      <button role="tab" id="tab-team" aria-controls="log">Dupla</button>
      <button id="chat-close" aria-label="Fechar chat">Fechar</button>
    </div>
    <div id="log" role="log"></div>
    <form id="chat-form" autocomplete="off">
      <input id="chat-text" maxlength="250" aria-label="Mensagem" enterkeyhint="send">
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
const SUIT = {o: "ouros", e: "espadas", c: "copas", p: "paus"};
const RANKS = "4567QJKA23";
const CALL = {3: "Truco!", 6: "Seis!", 9: "Nove!", 12: "Doze!"};

let retryTimer, ws, screen = "menu", tag = "", st = null, prev = null, retries = 0, stopped = false;
let mode = "join", fillAt = null, endsAt = null;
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
  for (const id of ["menu", "tutorial", "queue", "game"]) $(id).hidden = id !== name;
  $("chat").hidden = name !== "game";
  $("over").hidden = true;
  if (name !== "game") { st = prev = null; document.title = "Truco Online"; }
}

/* ---- conexão ---- */
function store(token) { try { sessionStorage.setItem("truco", token); } catch (e) {} }
function stored() { try { return sessionStorage.getItem("truco"); } catch (e) { return null; } }
function send(data) {
  if (ws && ws.readyState === 1) { ws.send(JSON.stringify(data)); return true; }
  toast("Sem conexão. Tentando de novo…"); return false;
}
function connect() {
  ws = new WebSocket((location.protocol === "https:" ? "wss://" : "ws://") + location.host + "/ws");
  ws.onopen = () => ws.send(JSON.stringify({t: "hello", token: stored()}));
  ws.onmessage = event => receive(JSON.parse(event.data));
  ws.onclose = event => {
    clearTimeout(retryTimer);
    if (event.code === 4001) {
      stopped = true; show("menu"); $("join").disabled = $("join-bots").disabled = true;
      toast("O jogo foi aberto em outra aba. Continue por lá.", 0); return;
    }
    if (stopped) return;
    if (screen !== "menu") toast("Conexão perdida. Reconectando…", 0);
    retryTimer = setTimeout(connect, Math.min(5000, 500 * 2 ** retries++));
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
    [...$("places").children].forEach((place, i) => place.replaceChildren(...(i < n ? [card("back")] : [])));
    $("queue-text").textContent = n === 4 ? "Mesa completa. Embaralhando…"
      : `${n} de 4 jogadores. Faltam ${4 - n}.`.replace("Faltam 1.", "Falta 1.");
    $("queue-bots").disabled = n === 4;
    fillAt = n === 4 ? null : Date.now() + msg.left * 1000;
    countdown();
  } else if (msg.t === "check") {
    send({t: "ready"});
  } else if (msg.t === "state") {
    if (screen === "menu" && msg.phase === "over") return;  // eco da própria desistência
    if (screen !== "game" || (st && st.phase === "over")) newTable();
    prev = st; st = msg;
    endsAt = msg.left === null ? null : Date.now() + msg.left * 1000;
    update();
    if (!prev) {
      // Só com bots na mesa não há com quem conversar.
      const alone = st.players.every((player, seat) => player.bot || seat === st.seat);
      $("chat").hidden = $("chat-open").hidden = alone;
      openChat(!alone && innerWidth >= 1200 && innerHeight >= 700);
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
  setScope("all"); openChat(false);
}

/* ---- desenhos em pixels ---- */
const RANK_ART = {
  4: ["##..##.", "##..##.", "##..##.", "##..##.", "#######", "#######", "....##.", "....##.", "....##."],
  5: ["#######", "#######", "##.....", "######.", "#######", ".....##", ".....##", "#######", "######."],
  6: [".#####.", "#######", "##.....", "######.", "#######", "##...##", "##...##", "#######", ".#####."],
  7: ["#######", "#######", ".....##", "....##.", "....##.", "...##..", "...##..", "..##...", "..##..."],
  Q: [".#####.", "#######", "##...##", "##...##", "##...##", "##.#.##", "##..###", "#######", ".####.#"],
  J: ["...####", "...####", "....##.", "....##.", "....##.", "##..##.", "##..##.", "######.", ".####.."],
  K: ["##...##", "##..##.", "##.##..", "####...", "###....", "####...", "##.##..", "##..##.", "##...##"],
  A: ["..###..", ".#####.", "##...##", "##...##", "##...##", "#######", "#######", "##...##", "##...##"],
  2: [".#####.", "#######", "##...##", ".....##", "...###.", "..###..", ".###...", "#######", "#######"],
  3: [".#####.", "#######", ".....##", "..####.", "..####.", ".....##", ".....##", "#######", ".#####."],
};
const SUIT_ART = {
  o: [".....#.....", "....l##....", "...l####...", "..l######..", ".l########.", "###########", ".#########.", "..#######..", "...#####...", "....###....", ".....#....."],
  c: ["..##...##..", ".####.####.", "#ll########", "#l#########", "###########", "###########", ".#########.", "..#######..", "...#####...", "....###....", ".....#....."],
  e: [".....#.....", "....###....", "...l####...", "..l######..", ".l########.", "###########", "###########", "####.#.####", ".##..#..##.", "....###....", "...#####..."],
  p: ["....###....", "...l####...", "...#####...", "....###....", ".###.#.###.", "#l#######l#", "###########", ".###.#.###.", ".....#.....", "....###....", "...#####..."],
};
const SMALL_SUIT = {
  o: ["...#...", "..###..", ".#####.", "#######", ".#####.", "..###..", "...#..."],
  c: [".##.##.", "#######", "#######", "#######", ".#####.", "..###..", "...#..."],
  e: ["...#...", "..###..", ".#####.", "#######", "##.#.##", "...#...", "..###.."],
  p: ["..###..", "..###..", "##.#.##", "#######", "##.#.##", "...#...", "..###.."],
};
const FACE_ART = {
  K: ["...y..yy..y...", "...yy.yy.yy...", "...yyyyyyyy...", "...yryrryry...", "...hssssssh...", "...hskssksh...", "...hsssSssh...",
      "...hhsrrshh...", "....hhhhhh....", ".....hhhh.....", "..##y####y##..", ".###yy##yy###.", "####y#yy#y####", "####y####y####"],
  Q: ["......yy......", "....y.yy.y....", "....yyyyyy....", "...hyryyryh...", "..hhsssssshh..", "..hhskssks" + "hh..", "..hhsssSsshh..",
      "..hhssrrsshh..", "..hhhsssshhh..", "...hh.ss.hh...", "...##yyyy##...", "..####yy####..", ".#####yy#####.", ".####y##y####."],
  J: ["...........yy.", "....####..yy..", "...#######y...", "..##########..", "...hssssssh...", "...hskssksh...", "...hsssSssh...",
      "....ssrrss....", ".....ssss.....", "......SS......", "...#yyyyyy#...", "..###yyyy###..", ".#####yy#####.", ".############."],
};
const FLESH = {y: "#f3b933", r: "#c42d1e", s: "#f0bd8f", S: "#d99d6c", h: "#6b3f1d", k: "#1f1a12"};
const RED_INK = {...FLESH, "#": "#c42d1e", l: "#f0715a"}, BLACK_INK = {...FLESH, "#": "#1f1a12", l: "#6f6552"};
const BACK_INK = {p: "#fff8e6", a: "#c42d1e", b: "#84190f", y: "#f3b933"};
function sprite(rows, paint) {
  const make = (name, attrs) => {
    const node = document.createElementNS("http://www.w3.org/2000/svg", name);
    for (const key in attrs) node.setAttribute(key, attrs[key]);
    return node;
  };
  const svg = make("svg", {viewBox: `0 0 ${rows[0].length} ${rows.length}`, "shape-rendering": "crispEdges", "aria-hidden": "true"});
  rows.forEach((row, y) => {
    for (let x = 0, end; x < row.length; x = end) {
      for (end = x + 1; row[end] === row[x]; end++);
      if (paint[row[x]]) svg.append(make("rect", {x, y, width: end - x, height: 1, fill: paint[row[x]]}));
    }
  });
  return svg;
}
const drawn = {};
function cardArt(code) {
  if (!drawn[code]) {
    const grid = Array.from({length: 26}, () => Array(18).fill("."));
    const stamp = (rows, left, top) => rows.forEach((row, y) => [...row].forEach((c, x) => { if (c !== ".") grid[top + y][left + x] = c; }));
    let paint = BACK_INK;
    if (code === "back") {
      grid.forEach((row, y) => row.forEach((_, x) => {
        const dx = Math.abs(x - 8.5), dy = Math.abs(y - 12.5), far = dx + dy;
        row[x] = dx > 7 || dy > 11 ? "p" : far < 3 ? "p" : far < 5 ? "y" : (Math.floor(dx) + Math.floor(dy)) % 4 < 2 ? "a" : "b";
      }));
    } else {
      const [rank, suit] = code;
      paint = "oc".includes(suit) ? RED_INK : BLACK_INK;
      stamp(RANK_ART[rank], 1, 2);
      if (FACE_ART[rank]) { stamp(SMALL_SUIT[suit], 10, 3); stamp(FACE_ART[rank], 2, 12); }
      else stamp(SUIT_ART[suit], 6, 13);
    }
    drawn[code] = sprite(grid.map(row => row.join("")), paint);
  }
  return drawn[code].cloneNode(true);
}

/* ---- mesa ---- */
const pos = seat => (seat - st.seat + 4) % 4;
const cardName = code => code === "back" ? "Carta virada" : `${code[0]} de ${SUIT[code[1]]}`;
function card(code, tagName = "div", props = {}, manilha = st && st.manilha) {
  const man = code[0] === manilha;
  return el(tagName, {...(tagName === "div" ? {role: "img"} : {}), ...props,
    className: "card " + (props.className || "") + (man ? " man" : ""),
    "aria-label": cardName(code) + (man ? ", manilha" : "")}, cardArt(code));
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
  renderBar(); renderTable(); renderStrip(); renderHand();
  if (focused && $(focused) && document.activeElement !== $(focused)) $(focused).focus();
  if (st.phase === "over") renderOver();
}
function renderBar() {
  const side = (cls, name, points) => el("div", {className: "side " + cls}, el("span", null, name), el("b", null, points),
    el("div", {className: "pips", "aria-hidden": "true"},
      ...Array.from({length: 12}, (_, i) => el("i", {className: i < points ? "on" : ""}))));
  $("bar").replaceChildren(
    el("div", {className: "stake"}, "Vale", el("b", null, st.stake)),
    el("div", {className: "score"}, side("us", "Nós", st.score[0]), side("them", "Eles", st.score[1])),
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
/* Mesa redonda desenhada em pixels do tamanho exato do espaço, sem esticar. */
const felt = el("canvas", {className: "felt", "aria-hidden": "true"});
function drawFelt() {
  const dot = parseFloat(getComputedStyle(document.documentElement).getPropertyValue("--p")) || 4;
  const w = Math.round(felt.offsetWidth / dot), h = Math.round(felt.offsetHeight / dot);
  if (!w || !h || (felt.width === w && felt.height === h && felt.dataset.done)) return;
  felt.width = w; felt.height = h; felt.dataset.done = 1;
  const pen = felt.getContext("2d");
  const oval = (inset, drop, color) => {  // uma linha de pixels por vez
    const a = w / 2 - inset, b = (h - 2) / 2 - inset, middle = (h - 2) / 2 + drop;
    for (let y = 0; y < h; y++) {
      const t = (y + .5 - middle) / b;
      if (Math.abs(t) >= 1) continue;
      const half = Math.round(a * (1 - Math.abs(t) ** 2.3) ** (1 / 2.3) - .3);
      const left = Math.round(w / 2) - half;
      for (let x = left; x < w - left; x++) { pen.fillStyle = typeof color === "string" ? color : color(x, y); pen.fillRect(x, y, 1, 1); }
    }
  };
  oval(0, 2, "#1f1a12"); oval(0, 0, "#1f1a12"); oval(1, 0, "#c07f0e"); oval(1, -1, "#ffdc7a"); oval(2, 0, "#f3b933"); oval(4, 0, "#1f1a12");
  oval(5, 0, (x, y) => ((x >> 3) + (y >> 3)) % 2 ? "#2c7466" : "#296d60");
}
new ResizeObserver(drawFelt).observe(felt);
function renderTable() {
  // Você embaixo, a dupla na frente e os rivais dos lados. A vez corre para a direita.
  const before = prev ? prev.table.length : 0;
  const seats = [2, 3, 1, 0].map(p => {
    const seat = (st.seat + p) % 4, player = st.players[seat];
    const at = st.table.findIndex(entry => entry.seat === seat);
    const role = ["Você", "Rival", "Dupla", "Rival"][p];
    const note = !player.online ? "Caiu" : seat === st.dealer ? "Deu cartas" : role;
    const slot = el("div", {className: "slot"});
    if (at >= 0) {
      slot.append(card(st.table[at].card, "div", {className: (at >= before && at === st.table.length - 1 ? "new" : "")
        + (st.trickSeat === seat ? " best" : "")}));
    } else if (p) {
      slot.append(...Array.from({length: st.counts[seat]}, () => el("div", {className: "card mini", "aria-hidden": "true"}, cardArt("back"))));
    } else slot.append("Você");
    return el("div", {className: `seat p${p}` + (waiting(seat) ? " turn" : "") + (player.online ? "" : " off") + (st.mustDecide && p !== 2 ? " hide" : "")},
      slot, p > 0 && el("div", {className: "label"}, el("span", {className: "name", title: role}, player.tag), el("small", null, note)),
      bubble && bubble.seat === seat && el("div", {className: "bubble"}, bubble.text));
  });
  const vira = el("div", {className: "vira"}, card(st.vira));
  const manilha = el("div", {className: "plaque manilha", role: "img", "aria-label": "Manilha: " + st.manilha}, "Manilha", sprite(RANK_ART[st.manilha], {"#": "#f3b933"}));
  const tricks = el("div", {className: "plaque tricks"}, el("span", null, "Vazas"), el("div", null,
    ...[0, 1, 2].map(i => {
      const t = st.tricks[i];
      const [cls, mark, label] = t === undefined ? ["", "", "não jogada"] : t === null ? ["tie", "=", "empate"]
        : t === "us" ? ["us", "N", "nossa"] : ["them", "E", "deles"];
      return el("i", {className: cls, role: "img", "aria-label": `Vaza ${i + 1}: ${label}`}, mark);
    })));
  $("table").replaceChildren(el("div", {className: "ring"}, felt, ...seats), vira, manilha, ...(st.mustDecide ? [] : [tricks]),
    ...(st.mustDecide ? [el("div", {className: "mates"}, "Cartas da sua dupla", el("div", null, ...st.partnerHand.map(c => card(c))))] : []));
}
/* A faixa concentra tudo que acontece: vez, truco, fim de vaza e de mão. */
function stripText() {
  const me = `Você é ${tag}` + (st.dealer === st.seat ? ", deu cartas" : ""), name = seat => st.players[seat].tag;
  if (st.mustDecide) return ["turn", "Mão de onze", "Jogar vale 3, correr dá 1."];
  if (st.phase === "eleven") return ["", "Mão de onze", "A outra dupla está decidindo."];
  if (st.mustRespond) return ["call", `${CALL[st.pending]} Aceita?`, `Vale ${st.pending}. Sem resposta, corre.`];
  if (st.phase === "respond") return ["call", `${CALL[st.pending]} Vale ${st.pending}.`, "Sem resposta, eles correm."];
  if (st.phase === "play" && st.turn === st.seat) {
    return ["turn", "Sua vez", st.blind ? "Mão de ferro: escolha sem ver." : covering ? "Escolha a carta coberta." : "Toque numa carta para jogar."];
  }
  if (st.phase === "play") return ["", st.turn === (st.seat + 2) % 4 ? "Vez da sua dupla" : `Vez de ${name(st.turn)}`, me];
  if (st.phase === "trick_end") {
    const t = st.tricks[st.tricks.length - 1];
    return ["", t === null ? "Vaza empatada" : t === "us" ? "A vaza é nossa" : "A vaza é deles", me];
  }
  if (st.phase === "hand_end") {
    const r = st.result, us = r.side === "us";
    if (!r.side) return ["", "Ninguém pontua", "As três vazas empataram."];
    return [us ? "won" : "lost", `${us ? "Nós" : "Eles"} +${r.points}`, r.why === "run" ? (us ? "A outra dupla correu." : "Sua dupla correu.")
      : us ? "Sua dupla levou a mão." : "A outra dupla levou a mão."];
  }
  return ["", "Fim de jogo", me];
}
function renderStrip() {
  const [cls, title, text] = stripText();
  $("strip").className = "strip " + cls;
  if ($("status").dataset.key !== title + text) {
    $("status").dataset.key = title + text;
    $("status").replaceChildren(el("b", null, title), el("small", null, text));
  }
  document.title = st.mustRespond || st.mustDecide || (st.phase === "play" && st.turn === st.seat) ? "Sua vez! · Truco" : "Truco Online";
  tickClock();
}
function tickClock() {
  if (!st) return;
  $("clock").hidden = endsAt === null;
  if (endsAt === null) return;
  const left = Math.max(0, Math.ceil((endsAt - Date.now()) / 1000));
  if ($("clock").textContent !== String(left)) $("clock").textContent = left;
  $("clock").classList.toggle("hurry", left <= (st.phase === "respond" ? 3 : 10));
}
setInterval(tickClock, 200);
function renderHand() {
  const mine = st.phase === "play" && st.turn === st.seat;
  const act = (id, text, fn, hot, extra) => el("button", {className: "btn" + (hot ? " hot" : ""), id, onclick: fn, ...extra}, text);
  const answer = value => () => send({t: "respond", answer: value});
  const acts = [];
  if (st.mustDecide) acts.push(act("yes", "Jogar", answer("accept"), true), act("no", "Correr", answer("run")));
  else if (st.mustRespond) {
    acts.push(act("yes", "Aceitar", answer("accept")), act("no", "Correr", answer("run")));
    if (st.higher) acts.push(act("up", CALL[st.higher], answer("raise"), true));
  } else if (mine) {
    if (st.canAsk) acts.push(act("ask", CALL[st.higher], () => send({t: "ask"}), true));
    if (st.canCover) acts.push(act("cover", "Jogar coberta", () => { covering = !covering; update(); }, false, {"aria-pressed": covering}));
  }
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
  if (!chatOpen && msg.tag !== tag) toast(`${msg.tag}${msg.scope === "team" ? " (dupla)" : ""}: ${msg.text}`, 4000);
  renderChat();
}
function setScope(next) { scope = next; if (chatOpen) unread[scope] = 0; renderChat(); }
function openChat(open) {
  chatOpen = open; $("chat-box").hidden = !open;
  $("chat-open").classList.toggle("open", open); $("game").classList.toggle("chatting", open);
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
      onclick: () => mute(m.tag)}, m.tag === tag ? "Você" : m.tag), ": " + m.text));
  if (!lines.length) lines.push(el("p", {className: "empty"}, scope === "all"
    ? "A mesa toda lê o que você escrever aqui." : partner && partner.bot ? "Sua dupla é um bot e não lê mensagens."
    : "Só a sua dupla lê o que você escrever aqui."));
  $("log").replaceChildren(...lines); $("log").scrollTop = $("log").scrollHeight;
}

/* ---- tutorial ---- */
const QUIZ = [
  {vira: "7o", cards: ["3e", "Qo", "Ac", "Kp"], win: 1, why: "A vira é 7, então o Q é manilha e passa até do 3."},
  {vira: "4p", cards: ["2c", "7p", "3o", "Ae"], win: 2, why: "A manilha seria o 5, e ninguém tem. Aí vale a ordem normal: o 3 é a mais forte."},
  {vira: "Kc", cards: ["Ao", "3c", "2p", "Ap"], win: 3, why: "O A é manilha e saíram dois. O naipe desempata: paus ganha de ouros."},
];
let step = 0, viraPick = "7", question = 0, answer = null;
const para = (...kids) => el("p", null, ...kids);
const row = (cls, ...kids) => el("div", {className: "row " + cls}, ...kids);
const labeled = (node, text) => el("figure", null, node, el("figcaption", null, text));
const LESSONS = [
  ["Dois contra dois", () => [
    para("São quatro em roda. Sua dupla senta na sua frente, e os dois rivais ficam dos lados."),
    para("Ganha a partida a dupla que fizer 12 pontos primeiro. Os pontos vêm das mãos: cada mão começa valendo 1."),
    row("", ...["Ao", "Ke", "3c"].map(c => card(c, "div", {}, null))),
    para("Em cada mão, todo mundo recebe três cartas como essas.")]],
  ["Melhor de três", () => [
    para("Na sua vez, você joga uma carta. Quando os quatro jogaram, a mais forte ganha a rodada, que se chama vaza."),
    row("", labeled(card("7c", "div", {}, null), "Você"), labeled(card("5p", "div", {}, null), "Rival"),
      labeled(card("Jo", "div", {}, null), "Dupla"), labeled(card("2e", "div", {className: "best"}, null), "Rival")),
    para("Aqui o 2 ganhou, e a vaza é deles. Quem fizer duas de três vazas leva a mão. Quem ganhou uma vaza começa a próxima.")]],
  ["A força das cartas", () => [
    para("Da mais fraca para a mais forte:"),
    row("tight", ...[...RANKS].map((r, i) => card(r + "oecp"[i % 4], "div", {}, null))),
    para("O 3 ganha de todas e o 4 perde para todas. O 8, o 9 e o 10 não entram no baralho. Nessa ordem, o naipe não importa.")]],
  ["A manilha", () => [
    para("A carta virada na mesa é a vira. A seguinte na ordem é a manilha, que ganha de todas. Toque para trocar a vira:"),
    row("tight", ...[...RANKS].map(r => card(r + "p", "button", {id: "vira-" + r, className: r === viraPick ? "pick" : "",
      "aria-pressed": r === viraPick, onclick: () => { viraPick = r; renderLesson(); }}, null))),
    para(`Virou ${viraPick}, a manilha é ${manilhaOf(viraPick)}. Entre manilhas o naipe decide, do mais fraco ao mais forte:`),
    row("tight", ...[..."oecp"].map(s => labeled(card(manilhaOf(viraPick) + s, "div", {}, manilhaOf(viraPick)), SUIT[s])))]],
  ["Quem ganha?", () => {
    const q = QUIZ[question], done = answer !== null;
    return [
      para(`Pergunta ${question + 1} de ${QUIZ.length}. Olhe a vira e toque na carta que ganha:`),
      row("quiz", labeled(card(q.vira, "div", {}, null), "Vira"), ...q.cards.map((c, i) => card(c, "button", {id: "quiz-" + i, disabled: done,
        className: done ? (i === q.win ? "right" : "wrong") : "", onclick: () => { answer = i; renderLesson(); }}, null))),
      el("div", {className: "reply"}, el("p", {id: "answer", role: "status"}, done ? (answer === q.win ? "Isso! " : "Não foi essa. ") + q.why : ""),
      done && question < QUIZ.length - 1 && el("button", {className: "btn hot", id: "quiz-next",
        onclick: () => { question++; answer = null; renderLesson(); }}, "Próxima pergunta"))];
  }],
  ["Truco!", () => [
    para("Na sua vez, antes de jogar a carta, você pode pedir truco para a mão valer mais. Dá para blefar."),
    el("ul", {className: "ladder"}, ...[["1", "Normal"], ["3", "Truco"], ["6", "Seis"], ["9", "Nove"], ["12", "Doze"]]
      .map(([n, name]) => el("li", null, el("b", null, n), name))),
    para("A outra dupla tem 10 segundos para responder. Aceitar: a mão passa a valer mais. Correr: vocês levam o que ela valia antes do pedido. Aumentar: eles devolvem com seis, e a decisão volta para vocês."),
    para("Se o tempo acabar, a dupla corre.")]],
  ["Empate e coberta", () => [
    para("Empate: se a vaza empata, leva a mão quem ganhou a primeira. Se a primeira empatou, leva quem ganhar a próxima. Três empates: ninguém pontua."),
    para("Carta coberta: da segunda vaza em diante, você pode jogar uma carta virada. Ela não ganha de nada, mas esconde o que você tinha."),
    para("Vale guardar para quando você já sabe que vai perder a vaza.")]],
  ["Chegando nos 11", () => [
    para("Mão de onze: com 11 pontos, você vê as cartas da sua dupla e vocês decidem se jogam valendo 3 ou se correm e dão 1 ponto. Não se pede truco."),
    para("Mão de ferro: com 11 a 11, todos jogam sem ver as próprias cartas. Quem levar a mão ganha a partida.")]],
];
function manilhaOf(rank) { return RANKS[(RANKS.indexOf(rank) + 1) % RANKS.length]; }
function openTutorial() { step = 0; question = 0; answer = null; show("tutorial"); goTo(0); }
function goTo(next) {
  step = next; renderLesson(); $("tutorial").scrollTop = 0; $("lesson-title").focus();
}
function renderLesson() {
  const [title, content] = LESSONS[step], last = step === LESSONS.length - 1;
  const focused = document.activeElement && document.activeElement.id;
  $("steps").setAttribute("aria-label", `Parte ${step + 1} de ${LESSONS.length}`);
  $("steps").replaceChildren(...LESSONS.map((_, i) => el("i", {className: "step" + (i <= step ? " on" : "")})));
  $("lesson").replaceChildren(el("h2", {id: "lesson-title", tabIndex: -1}, title), el("div", {className: "flow"}, ...content()));
  $("lesson").className = "lesson" + (step === 4 ? "" : " split");
  const button = (id, text, fn, hot) => el("button", {className: "btn" + (hot ? " hot" : ""), id, onclick: fn}, text);
  $("nav").replaceChildren(
    last ? button("train", "Treinar com bots", () => start("bots"), true) : button("next", "Continuar", () => goTo(step + 1), step !== 4 || (question === QUIZ.length - 1 && answer !== null)),
    ...(step ? [button("back", "Voltar", () => goTo(step - 1))] : []), button("leave", "Sair", () => show("menu")));
  if (focused && $(focused)) $(focused).focus();
}

$("hero").append(...["Ko", "Qp", "Jc", "3e"].map(c => card(c, "div", {}, null)));
$("learn").onclick = openTutorial;
$("join").onclick = () => start("join");
$("join-bots").onclick = $("queue-bots").onclick = () => start("bots");
$("cancel").onclick = () => { send({t: "leave"}); show("menu"); };
$("again").onclick = () => start(mode);
$("to-menu").onclick = () => show("menu");
$("tab-all").onclick = () => setScope("all");
$("tab-team").onclick = () => setScope("team");
$("chat-open").onclick = () => {
  openChat(true); $("toast").hidden = true;
  if (matchMedia("(hover: hover)").matches) $("chat-text").focus();  // no toque, não abre o teclado sozinho
};
$("chat-close").onclick = () => { openChat(false); $("chat-open").focus(); };
$("chat-text").oninput = () => $("count").textContent = 250 - $("chat-text").value.length;
$("chat-form").onsubmit = event => {
  event.preventDefault();
  const text = $("chat-text").value.trim();
  if (text && send({t: "chat", scope, text})) { $("chat-text").value = ""; $("count").textContent = 250; }
};

/* Celular: o teclado cobre a página sem avisar o CSS, então o chat sobe junto. */
if (window.visualViewport) {
  const fit = () => {
    const view = window.visualViewport, root = document.documentElement.style;
    root.setProperty("--view", view.height + "px");
    root.setProperty("--keyboard", Math.max(0, innerHeight - view.height - view.offsetTop) + "px");
    $("log").scrollTop = $("log").scrollHeight;
  };
  visualViewport.addEventListener("resize", fit);
  visualViewport.addEventListener("scroll", fit);
}
/* Ao voltar de outro app, reconecta na hora em vez de esperar a próxima tentativa. */
document.addEventListener("visibilitychange", () => {
  if (!document.hidden && !stopped && ws.readyState === 3) { clearTimeout(retryTimer); connect(); }
});
connect();
"""


def _csp_hash(text):
    digest = hashlib.sha256(text.encode()).digest()
    return f"'sha256-{base64.b64encode(digest).decode()}'"


def pixel_tile(rows, colors):
    """Azulejo do piso como SVG, um retângulo por pixel."""
    rects = "".join(f"<rect x='{x}' y='{y}' width='1' height='1' fill='{colors[c]}'/>"
                    for y, line in enumerate(rows) for x, c in enumerate(line) if c in colors)
    svg = (f"<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 {len(rows[0])} {len(rows)}' "
           f"shape-rendering='crispEdges'>{rects}</svg>")
    return "data:image/svg+xml;base64," + base64.b64encode(svg.encode()).decode()


TILE = pixel_tile([
    "bb........bb", "b..........b", "......a.....", ".....aaa....", "....aabaa...", "...aab.baa..",
    "....aabaa...", ".....aaa....", "......a.....", "............", "b..........b", "bb........bb",
], {"a": "#184d45", "b": "#0d332e"})

# Fonte Jersey 10, (c) 2023 The Soft Type Project Authors, licença SIL OFL 1.1.
# https://github.com/scfried/soft-type-jersey
FONT = """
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
"""
CSS = CSS.replace("@FONT@", FONT.replace("\n", "")).replace("@TILE@", TILE)

# Logo em pixels: um desenho de 32x32 e outro, mais simples, para abas de 16x16.
LOGO_COLORS = {
    "R": "7d150d", "V": "296d60", "d": "c07f0e", "g": "f3b933", "h": "ffdc7a",
    "k": "1f1a12", "r": "c42b1c", "s": "cdbd92", "v": "2c7466", "w": "fffdf5",
}
LOGO = """
............hhhhhhhh............
.........hhhhhhhhhhhhhh.........
.......hhhhhgggggggghhhhh.......
.....khhhgggkkkkkkkkggghhhk.....
....khhhggkkvvvvVVVVkkgghhhk....
...kkkkkkkkkkkkkVVVVvvkkgghhk...
...kwwwwwwwwwwwwkVVVvvvvkgghh...
..kkwRrrrRrRrrkkkkkkkkkkkkkhhk..
..hkwrrrRrrrRkwwwwwwwwwwwwwkhh..
.khgkwrrRrrrrkwwwwwwwwwwwwwkghk.
.khgkwrRrrrRrkwwwwwwwwwwwwwkghk.
.hhgkwRrrrRrRkwwwwkkkwwwwwwkghh.
khgkkkwrrrRrrkwwwkkkkkwwwwwkkghk
khgkvkwrrRrrkwwwwkkkkkwwwwkVkghk
khgkvkwrRrrrkwwwwwkkkwwwwwkVkghk
khgkvkwrrRrrkwwkkwkkkwkkwwkVkghk
khgkVkwrrrRrkwkkkkkkkkkkkwkvkghk
khgkVVkwRrrrkwkkkkkkkkkkkwkvkghk
kdgkkVkwrRrrkwwkkwwkwwkkwwkkkgdk
kkhgkVkwrrRrkwwwwwwkwwwwwwkkghkk
.khgkvvkwwwwkwwwwwkkkwwwwwkkghk.
.kdggkvkssskwwwwwwwwwwwwwkkggdk.
.kkhgkvvkkkkwwwwwwwwwwwwwkkghkk.
..kdhgkvVVVkwwwwwwwwwwwwwkghdk..
..kkdggkvvvkssssssssssssskgdkk..
...kkdggkkvvkkkkkkkkkkkkkgdkk...
...kkkdhggkkVVVVvvvvkkgghdkkk...
....kkkddgggkkkkkkkkgggddkkk....
.....kkkkdddggggggggdddkkkk.....
.......kkkkkddddddddkkkkk.......
.........kkkkkkkkkkkkkk.........
............kkkkkkkk............
""".split()
LOGO_SMALL = """
.....kkkkkk.....
...kkggggggkk...
..kkkkkkVVVggk..
.kkrrrkkkkkkkgk.
.kkrrkwwwwwwwkk.
kgkrrkwwkkkwwkgk
kgkrrkwwkkkwwkgk
kgkrrkwkkkkkwkgk
kgkrrkwkkkkkwkgk
kgksskwwwkwwwkgk
kkgkkkwwkkkwwkkk
.kggVkssssssskk.
.kkggVkkkkkkkkk.
..kkkggggggkkk..
...kkkkkkkkkk...
.....kkkkkk.....
""".split()


def logo_png(art, scale=1, margin=0, background=None):
    """PNG do logo: cada letra do desenho vira um quadrado de scale pixels."""
    clear = bytes.fromhex(background + "ff") if background else bytes(4)
    side = len(art) + margin * 2
    blank = "." * side
    raw = b""
    for row in [blank] * margin + ["." * margin + row + "." * margin for row in art] + [blank] * margin:
        line = b"".join((clear if c == "." else bytes.fromhex(LOGO_COLORS[c] + "ff")) * scale for c in row)
        raw += (b"\0" + line) * scale

    def chunk(kind, data):
        return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data))

    size = side * scale
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(raw, 9)) + chunk(b"IEND", b""))


def _icon(art):
    data = base64.b64encode(logo_png(art)).decode()
    return f'<link rel="icon" type="image/png" sizes="{len(art)}x{len(art)}" href="data:image/png;base64,{data}">'


TOUCH_ICON = logo_png(LOGO, scale=5, margin=2, background="17443d")  # atalho na tela inicial do celular

PAGE = (
    '<!doctype html><html lang="pt-BR"><head><meta charset="utf-8">'
    '<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">'
    '<meta name="theme-color" content="#1f1a12">'
    '<title>Truco Online</title>'
    f'{_icon(LOGO_SMALL)}{_icon(LOGO)}<link rel="apple-touch-icon" href="/apple-touch-icon.png">'
    f"<style>{CSS}</style></head><body>{BODY}<script>{JS}</script></body></html>"
)
PAGE_HEADERS = {
    "Content-Security-Policy": (
        f"default-src 'none'; script-src {_csp_hash(JS)}; style-src {_csp_hash(CSS)}; "
        "img-src 'self' data:; font-src data:; connect-src 'self' ws: wss:; base-uri 'none'; "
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
