"""Damas Online: servidor e página no mesmo arquivo.

    python main.py             inicia o site (porta em $PORT, padrão 8080)
    python main.py --selftest  testa as regras e o bot

Nada é gravado em disco. Hash, partida e mensagens vivem só na memória e somem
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
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor

from aiohttp import WSMsgType, web

# --------------------------------------------------------------------------
# Configuração
# --------------------------------------------------------------------------

TURN_SECONDS = 45        # tempo por jogada; quem estoura perde
RECONNECT_SECONDS = 30   # tolerância para quem caiu no meio da partida
READY_SECONDS = 5        # confirmação automática antes de abrir o tabuleiro
BOT_WAIT = 15            # procura por uma pessoa antes de chamar um bot
BOT_DELAY = (0.8, 1.6)   # quanto um bot "pensa" antes de jogar
BOT_DEPTH = 5            # jogadas à frente que o bot calcula (menor = mais fácil)
BOT_BUDGET = 0.3         # limite de cálculo por jogada, em segundos
CHAT_LIMIT = 250
CHAT_HISTORY = 50
MAX_CONNECTIONS = 2000

# --------------------------------------------------------------------------
# Regras das damas brasileiras (64 casas)
#
# O tabuleiro é uma sequência de 64 casas, linha 0 no topo. Brancas (1) ficam
# embaixo e sobem; vermelhas (-1) descem. 1 e -1 são pedras, 2 e -2 são damas.
# Uma jogada é (caminho, capturadas): as casas visitadas e as peças comidas.
# --------------------------------------------------------------------------

WHITE, RED = 1, -1
SYMBOLS = {0: ".", 1: "w", 2: "W", -1: "r", -2: "R"}
DIRECTIONS = ((-1, -1), (-1, 1), (1, -1), (1, 1))  # as duas primeiras sobem

rng = random.SystemRandom()


class RuleError(Exception):
    """Jogada não permitida; o texto é mostrado ao jogador."""


def _ray(square, step):
    row, col = divmod(square, 8)
    out = []
    while 0 <= row + step[0] < 8 and 0 <= col + step[1] < 8:
        row, col = row + step[0], col + step[1]
        out.append(row * 8 + col)
    return tuple(out)


RAYS = [tuple(_ray(square, step) for step in DIRECTIONS) for square in range(64)]


def start_board():
    board = [0] * 64
    for square in range(64):
        row, col = divmod(square, 8)
        if (row + col) % 2 and row not in (3, 4):
            board[square] = RED if row < 3 else WHITE
    return board


def _captures(board, square, side, king, path, taken, out):
    """Estende uma captura até não haver mais o que comer.

    As peças comidas só saem no fim, então continuam bloqueando o caminho.
    """
    extended = False
    for ray in RAYS[square]:
        if king:
            index = 0
            while index < len(ray) and not board[ray[index]]:
                index += 1
        else:
            index = 0
        if index + 1 >= len(ray):
            continue
        victim = ray[index]
        if board[victim] * side >= 0 or victim in taken:
            continue
        for landing in ray[index + 1:]:
            if board[landing]:
                break
            extended = True
            _captures(board, landing, side, king, path + (landing,),
                      taken + (victim,), out)
            if not king:
                break
    if taken and not extended:
        out.append((path, taken))


def legal_moves(board, side):
    """Jogadas permitidas. Capturar é obrigatório, e sempre o maior número."""
    captures = []
    board = list(board)
    for square, piece in enumerate(board):
        if piece * side > 0:
            board[square] = 0
            _captures(board, square, side, abs(piece) == 2, (square,), (), captures)
            board[square] = piece
    if captures:
        most = max(len(taken) for _, taken in captures)
        return [move for move in captures if len(move[1]) == most]
    moves = []
    for square, piece in enumerate(board):
        if piece * side <= 0:
            continue
        if abs(piece) == 2:
            for ray in RAYS[square]:
                for landing in ray:
                    if board[landing]:
                        break
                    moves.append(((square, landing), ()))
        else:
            for ray in RAYS[square][:2] if side == WHITE else RAYS[square][2:]:
                if ray and not board[ray[0]]:
                    moves.append(((square, ray[0]), ()))
    return moves


def distinct(moves):
    """Junta caminhos diferentes que dão no mesmo resultado."""
    return list({(path[0], path[-1], frozenset(taken)): (path, taken)
                 for path, taken in moves}.values())


def apply_move(board, move):
    """Novo tabuleiro. A pedra só vira dama se a jogada termina na última linha."""
    path, taken = move
    board = list(board)
    piece = board[path[0]]
    board[path[0]] = 0
    for square in taken:
        board[square] = 0
    if piece == WHITE and path[-1] < 8 or piece == RED and path[-1] >= 56:
        piece *= 2
    board[path[-1]] = piece
    return board


# Finais (damas, pedras) de cada lado que empatam após 5 lances de cada um.
SHORT_ENDINGS = {frozenset(pair) for pair in (
    [(2, 0)], [(2, 0), (1, 0)], [(2, 0), (1, 1)], [(1, 0)], [(1, 0), (1, 1)])}


class Game:
    """Partida completa, sem rede nem relógio."""

    def __init__(self):
        self.board = start_board()
        self.turn = WHITE
        self.ply = 0
        self.last = None        # (lado, caminho, capturadas)
        self.winner = None      # 1, -1 ou 0 (empate)
        self.why = None
        self.quiet = 0          # lances seguidos só de dama, sem captura
        self.ending = 0         # lances dentro de um dos finais curtos
        self.material = None
        self.seen = Counter([(tuple(self.board), self.turn)])
        self.moves = legal_moves(self.board, self.turn)

    def play(self, side, path):
        if self.winner is not None or side != self.turn:
            raise RuleError("Não é a sua vez.")
        move = next((m for m in self.moves if list(m[0]) == path), None)
        if move is None:
            raise RuleError("Essa jogada não é permitida.")
        man = abs(self.board[path[0]]) == 1
        self.board = apply_move(self.board, move)
        self.last = (side, *move)
        self.ply += 1
        self.turn = -side
        self.moves = legal_moves(self.board, self.turn)
        self.seen[tuple(self.board), self.turn] += 1
        self.quiet = 0 if man or move[1] else self.quiet + 1
        material = frozenset((self.board.count(2 * s), self.board.count(s))
                             for s in (WHITE, RED))
        self.ending = self.ending + 1 if material == self.material else 0
        self.material = material if material in SHORT_ENDINGS else None
        if not self.moves:
            left = any(piece * self.turn > 0 for piece in self.board)
            self.end(side, "blocked" if left else "captured")
        elif self.seen[tuple(self.board), self.turn] == 3:
            self.end(0, "repetition")
        elif self.quiet >= 40:
            self.end(0, "quiet")
        elif self.ending >= 10:
            self.end(0, "ending")

    def end(self, winner, why):
        self.winner, self.why, self.moves = winner, why, []

    def view(self, side):
        return {
            "board": board_text(self.board),
            "side": "w" if side == WHITE else "r",
            "myTurn": self.winner is None and self.turn == side,
            "ply": self.ply,
            "moves": [{"path": path, "taken": taken} for path, taken in self.moves]
            if self.turn == side else [],
            "last": self.last and {"mine": self.last[0] == side,
                                   "path": self.last[1], "taken": self.last[2]},
            "result": None if self.winner is None else
            {0: "draw", side: "win"}.get(self.winner, "lose"),
            "why": self.why,
        }


def board_text(board):
    return "".join(SYMBOLS[piece] for piece in board)


# --------------------------------------------------------------------------
# Bot: busca alfa-beta com limite de profundidade e de tempo
# --------------------------------------------------------------------------

BOT_NAMES = ["Bot Zeca", "Bot Dita", "Bot Tião", "Bot Lia", "Bot Juca", "Bot Nair"]


class OutOfTime(Exception):
    pass


def _square_values():
    """Quanto vale cada peça em cada casa, do ponto de vista das brancas."""
    values = {piece: [0] * 64 for piece in SYMBOLS}
    for square in range(64):
        row, col = divmod(square, 8)
        center = 3 if 2 <= col <= 5 else 0
        home = 8 if row == 7 else 0            # segura a última linha
        values[1][square] = 100 + (7 - row) * 3 + center + home
        values[2][square] = 320 + center * 2
        values[-1][63 - square] = -values[1][square]
        values[-2][63 - square] = -values[2][square]
    return values


VALUES = _square_values()


def evaluate(board, side):
    return side * sum(VALUES[piece][square] for square, piece in enumerate(board) if piece)


def _search(board, side, depth, alpha, beta, deadline):
    if time.monotonic() > deadline:
        raise OutOfTime
    moves = distinct(legal_moves(board, side))
    if not moves:
        return -10000 - depth
    # Não para no meio de uma troca: captura não gasta profundidade.
    if depth <= 0 and not moves[0][1]:
        return evaluate(board, side)
    for move in moves:
        score = -_search(apply_move(board, move), -side,
                         depth if move[1] else depth - 1, -beta, -alpha, deadline)
        if score >= beta:
            return score
        alpha = max(alpha, score)
    return alpha


def choose_move(board, side, seen=(), depth=None, budget=None):
    """Caminho da jogada escolhida pelo bot."""
    depth = BOT_DEPTH if depth is None else depth
    deadline = time.monotonic() + (BOT_BUDGET if budget is None else budget)
    moves = distinct(legal_moves(board, side))
    rng.shuffle(moves)  # varia entre jogadas equivalentes
    best = moves[0]
    if len(moves) == 1:
        return list(best[0])
    try:
        for level in range(1, depth + 1):
            alpha, choice = -99999, best
            for move in moves:
                after = apply_move(board, move)
                score = -_search(after, -side, level - 1, -99999, -alpha, deadline)
                if (tuple(after), -side) in seen:
                    score = min(score, score // 2)  # ganhando, evita repetir
                if score > alpha:
                    alpha, choice = score, move
            best = choice
            moves.remove(best)
            moves.insert(0, best)
    except OutOfTime:
        pass
    return list(best[0])


# --------------------------------------------------------------------------
# Jogadores, fila e partidas (tudo síncrono, dentro do mesmo event loop)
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
        self.side = None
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
        if player is None:
            player = self.new_player()
        elif player.conn is not None:
            player.conn.close(4001)  # a mesma sessão abriu em outra aba
            if player.room is None:
                self.leave(player)
        player.conn = conn
        player.send({"t": "welcome", "tag": player.tag, "token": player.token,
                     "inGame": player.room is not None})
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

    def join_bot(self, player):
        """Partida na hora, contra um bot."""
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
        while len(self.queue) >= 2:
            pair, self.queue = self.queue[:2], self.queue[2:]
            Match(self, pair)
        if self.bot_timer is not None:
            self.bot_timer.cancel()
            self.bot_timer = None
        for player in self.queue:  # no máximo uma pessoa
            left = max(0, player.joined + BOT_WAIT - time.monotonic())
            self.bot_timer = asyncio.get_running_loop().call_later(
                left, self.give_bot, player)
            player.send({"t": "queue", "left": round(left)})

    def give_bot(self, player):
        """Ninguém apareceu a tempo: joga contra um bot."""
        self.queue.remove(player)
        self.update()
        Match(self, [player])


class Match:
    """Confere se todos ainda respondem antes de abrir o tabuleiro."""

    def __init__(self, lobby, players):
        self.lobby = lobby
        self.players = players
        self.waiting = set(players)
        for player in players:
            player.match = self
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
        """Quem ficou volta para o começo da fila."""
        self.timer.cancel()
        for player in self.players:
            player.match = None
        self.lobby.queue[:0] = [p for p in self.players if p not in gone]
        self.lobby.update()


class Room:
    # Uma thread só: os bots dividem o processador sem travar o servidor.
    pool = ThreadPoolExecutor(max_workers=1, thread_name_prefix="bot")
    thinking = 0

    def __init__(self, lobby, players):
        self.lobby = lobby
        self.players = list(players)
        if len(self.players) == 1:
            self.players.append(Bot(rng.choice(BOT_NAMES)))
        rng.shuffle(self.players)
        for side, player in zip((WHITE, RED), self.players):
            player.room, player.side = self, side
        self.game = Game()
        self.chat = deque(maxlen=CHAT_HISTORY)
        self.timer = None
        self.bot_task = None
        self.deadline = None
        self.step()

    # --- andamento ---

    def play(self, player, path, ply):
        if ply != self.game.ply:
            return  # clique que chegou atrasado
        try:
            self.game.play(player.side, path)
        except RuleError as error:
            player.send({"t": "error", "text": str(error)})
            self.send_state(player)
        else:
            self.step()

    def step(self):
        """Depois de cada mudança: reinicia o relógio e avisa os dois."""
        if self.timer is not None:
            self.timer.cancel()
            self.timer = None
        self.deadline = None
        if self.game.winner is None:
            self.deadline = time.monotonic() + TURN_SECONDS
            self.timer = asyncio.get_running_loop().call_later(
                TURN_SECONDS, self.finish, -self.game.turn, "time")
            mover = next(p for p in self.players if p.side == self.game.turn)
            if mover.bot:
                self.bot_task = asyncio.create_task(self.run_bot(mover))
        self.broadcast()
        if self.game.winner is not None:
            self.close()

    def finish(self, winner, why):
        self.game.end(winner, why)
        self.step()

    async def run_bot(self, bot):
        started, delay, ply = time.monotonic(), rng.uniform(*BOT_DELAY), self.game.ply
        Room.thinking += 1
        try:
            path = await asyncio.get_running_loop().run_in_executor(
                Room.pool, choose_move, tuple(self.game.board), bot.side,
                set(self.game.seen), None, BOT_BUDGET / Room.thinking)
        finally:
            Room.thinking -= 1
        await asyncio.sleep(max(0, started + delay - time.monotonic()))
        if self.game.winner is None and self.game.ply == ply:
            self.play(bot, path, ply)

    def broadcast(self):
        for player in self.players:
            if player.conn is not None:
                self.send_state(player)

    def send_state(self, player):
        rival = next(p for p in self.players if p is not player)
        view = self.game.view(player.side)
        view.update({
            "t": "state",
            "rival": {"tag": rival.tag, "online": rival.online, "bot": rival.bot},
            "limit": TURN_SECONDS,
            "left": None if self.deadline is None
            else max(0, round(self.deadline - time.monotonic(), 1)),
        })
        player.send(view)

    def close(self):
        """Fim: a partida e o chat deixam de existir."""
        for player in self.players:
            if player.drop_timer is not None:
                player.drop_timer.cancel()
                player.drop_timer = None
            player.room = player.side = None
            if player.conn is None:
                self.lobby.forget(player)
        self.chat.clear()

    # --- entradas e saídas ---

    def leave(self, player):
        self.finish(-player.side, "left")

    def disconnected(self, player):
        player.drop_timer = asyncio.get_running_loop().call_later(
            RECONNECT_SECONDS, self.leave, player)
        self.broadcast()

    def reconnected(self, player):
        if player.drop_timer is not None:
            player.drop_timer.cancel()
            player.drop_timer = None
        self.broadcast()
        for author, text in self.chat:
            player.send({"t": "chat", "tag": author.tag, "text": text})

    # --- chat ---

    def talk(self, player, text):
        if not isinstance(text, str):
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
        self.chat.append((player, text))
        for other in self.players:
            other.send({"t": "chat", "tag": player.tag, "text": text})


# --------------------------------------------------------------------------
# HTTP e WebSocket
# --------------------------------------------------------------------------

LOBBY = web.AppKey("lobby", Lobby)
CONNECTIONS = web.AppKey("connections", set)


def handle_message(lobby, player, data):
    kind = data.get("t")
    if kind == "join":
        lobby.join(player)
    elif kind == "bot":
        lobby.join_bot(player)
    elif kind == "leave":
        lobby.leave(player)
    elif kind == "ready":
        if player.match is not None:
            player.match.ready(player)
    elif player.room is None:
        return
    elif kind == "move":
        player.room.play(player, data.get("path"), data.get("ply"))
    elif kind == "chat":
        player.room.talk(player, data.get("text"))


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
@font-face { font-family: Pixel; src: url(data:font/woff2;base64,@FONT@) format("woff2"); }
:root {
  --floor: #123f39; --enamel: #f3b933; --enamel-dark: #c07f0e;
  --paper: #fff8e6; --paper-dark: #cdbb8e; --ink: #1f1a12; --soft: #6a5f4b;
  --red: #c42d1e; --red-dark: #84190f; --blue: #1b5c94; --blue-dark: #0f3a61;
  --light: #f3dc9b; --dark: #2c7466; --p: 4px;
  --board: min(100vw - 32px, 100dvh - 246px);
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
button, .board, .strip { -webkit-tap-highlight-color: transparent; -webkit-user-select: none; user-select: none; }
button:focus-visible, input:focus-visible { outline: var(--p) solid #fff; outline-offset: var(--p); }
h1, h2, b, strong { font-weight: 400; }

/* moldura de pixels: quatro sombras deslocadas deixam os cantos chanfrados */
.btn, .mode, .board, .strip, #chat-box, #over > div, #toast, .lesson, .step, .radar {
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
.btn:disabled { opacity: .5; cursor: default; }

/* menu, busca e tutorial */
.screen { height: 100dvh; overflow: auto; display: grid; place-items: center; padding: 28px 24px; }
.panel { width: min(620px, 100%); }
.panel > * { min-width: 0; }
.hero { display: flex; gap: 10px; margin-bottom: 20px; }
.hero svg { flex: 0 1 clamp(52px, 9.5vh, 96px); min-width: 0; animation: bob 1.6s steps(2) infinite; }
.hero svg:nth-child(even) { animation-delay: -.8s; }
@keyframes bob { 50% { transform: translateY(calc(var(--p) * -2)); } }
h1 { font-size: clamp(5.6rem, 32vw, 10.4rem); line-height: .72; margin: 0 0 1.4rem; color: var(--enamel); text-transform: uppercase;
  text-shadow: 4px 4px var(--red), 8px 8px var(--red-dark), 12px 12px var(--ink); }
.lead { margin: 0 0 1.2rem; font-size: 1.3rem; }
.modes { display: grid; gap: 18px; }
.mode { text-align: left; padding: 14px 18px 18px; background: var(--enamel); color: var(--ink); font-size: 1.1rem;
  --shade: var(--enamel-dark); box-shadow: var(--frame), inset 0 calc(var(--p) * -1) var(--shade); }
.mode strong { display: block; font-size: 2.1rem; line-height: 1; }
.mode.alt { background: var(--paper); --shade: var(--paper-dark); }
.mode.learn { background: var(--blue); color: #fff; --shade: var(--blue-dark); }
.note { margin: 1.2rem 0; color: #cfe0d8; }
.tag-big { font-size: 4.4rem; line-height: 1; color: var(--enamel); text-shadow: 4px 4px var(--ink); }
.radar { height: 20px; margin: 1.4rem var(--p) 1.1rem; background: #0c2b27; }
.radar i { display: block; height: 100%; background: var(--enamel); transition: width .3s steps(3); }
.nav { display: flex; flex-wrap: wrap; gap: 18px; margin-top: 1.3rem; }
#queue-left { margin: 4px 0 0; min-height: 2.5em; }
#queue-text { margin: 0; }

#tutorial .panel { width: min(980px, 100%); }
.steps { display: flex; gap: 12px; margin: 0 var(--p) 1.2rem; }
.step { flex: 1; height: 12px; background: #0c2b27; }
.step.on { background: var(--enamel); }
.lesson { background: var(--paper); color: var(--ink); padding: 1.1rem 1.3rem 1.4rem; margin: 0 var(--p);
  display: grid; grid-template-columns: auto 1fr; gap: 0 1.8rem; align-items: center; min-height: min(430px, 60dvh); }
.lesson.text { grid-template-columns: 1fr; align-content: start; }
.lesson { --board: min(420px, 58dvh); }
.lesson h2 { font-size: 2.3rem; line-height: 1; color: var(--red); margin-bottom: .7rem; outline: none; }
.lesson p { font-size: 1.2rem; margin-bottom: .8rem; }
.lesson .board { grid-row: 1 / 3; }
.lesson .feedback { align-self: start; min-height: 6.6rem; margin-left: var(--p); }
.lesson.text .feedback { display: none; }
.lesson .done { color: #1d6b34; }

/* partida */
#game { height: 100dvh; overflow: clip; display: grid; justify-content: center; justify-items: center; align-content: center;
  gap: 20px; grid-template-columns: var(--board); }
.strip { width: 100%; display: flex; align-items: center; gap: 10px; min-height: 58px; padding: 4px 12px 6px; background: var(--ink); }
.strip.turn { background: var(--blue); }
.strip > svg { width: 38px; flex: none; }
.who { flex: 1; min-width: 0; line-height: 1; }
.who b { display: block; font-size: 1.5rem; line-height: 1; white-space: nowrap; }
.who small { font-size: 1.1rem; margin-left: 10px; opacity: .8; }
.who.off b { text-decoration: line-through; }
.eaten { white-space: nowrap; display: flex; align-items: center; height: 20px; margin-top: 2px; }
.eaten svg { width: 18px; margin-right: -7px; }
.eaten span { margin-left: 13px; }
.clock { font-size: 2.5rem; line-height: 1; min-width: 1.2em; text-align: right; color: var(--enamel); }
.clock.hurry { color: #fff; background: var(--red); padding: 0 6px 4px; animation: blink .6s steps(2) infinite; }
@keyframes blink { 50% { opacity: .45; } }
.quit { min-height: 44px; padding: 0 4px; background: none; text-decoration: underline; font-size: 1.05rem; }
#status { min-height: 1.25em; font-size: 1.25rem; line-height: 1.25; text-align: center; text-shadow: 2px 2px var(--ink); }

.board { width: var(--board); aspect-ratio: 1; display: grid; grid-template-columns: repeat(8, 1fr); background: var(--light);
  box-shadow: var(--frame), 0 0 0 calc(var(--p) * 2) var(--enamel), 0 0 0 calc(var(--p) * 3) var(--ink); }
.sq { position: relative; aspect-ratio: 1; padding: 0; background: none; min-width: 0; }
.sq.dark { background: var(--dark); }
.sq.dark:disabled { cursor: default; }
.sq.last { background: #58955a; }
.sq svg { position: absolute; inset: 8%; width: 84%; height: 84%; display: block; }
.sq.can { box-shadow: inset 0 0 0 max(3px, calc(var(--board) / 160)) var(--enamel); }
.sq.picked { background: var(--enamel); }
.sq.picked svg { top: 2%; }
.sq.goal::after { content: ""; position: absolute; inset: 34%; background: var(--enamel);
  box-shadow: 0 0 0 max(2px, calc(var(--board) / 200)) var(--ink); }
@media (hover: hover) { .sq.goal:hover::after { inset: 26%; } }
.sq.eaten-now svg { opacity: .35; }
.sq:focus-visible { outline-offset: -4px; z-index: 2; }
.sq.moving { z-index: 4; }

/* chat */
#chat { position: relative; z-index: 10; color: var(--ink); }
#chat-open { position: fixed; left: 16px; bottom: 16px; }
#chat-open.open { visibility: hidden; }
#unread { position: absolute; top: -12px; right: -12px; min-width: 26px; height: 26px; padding: 0 6px; background: var(--red); color: #fff;
  font-size: 1.1rem; line-height: 24px; }
#chat-box { position: fixed; left: 16px; bottom: 16px; width: min(350px, calc(100vw - 32px)); height: min(420px, 60dvh); display: flex; flex-direction: column; background: var(--paper); }
.chat-top { display: flex; align-items: center; background: var(--ink); color: var(--paper); padding-left: 14px; font-size: 1.15rem; }
#chat-close { min-height: 48px; margin-left: auto; padding: 0 16px 4px; background: none; }
#log { flex: 1; overflow-y: auto; padding: 10px 14px; font-size: 1.05rem; line-height: 1.15; }
#log p { overflow-wrap: anywhere; margin-bottom: 6px; }
#log button { padding: 0; background: none; color: var(--red); text-decoration: underline; }
#log b { color: var(--blue); }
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

@media (min-width: 1000px) {
  #menu .panel { width: min(1160px, 100%); display: grid; grid-template-columns: 1.1fr 1fr; gap: 72px; align-items: center; }
  #chat-box { width: clamp(210px, calc((100vw - var(--board)) / 2 - 56px), 400px); }
}
/* celular em pé e tablet: tabuleiro na largura toda, chat ao lado da sua barra */
@media (max-width: 999px) {
  :root { --board: min(100vw - 32px - var(--sides), 100dvh - 250px - var(--ends)); }
  #game { --wide: max(var(--board), min(100vw - 32px - var(--sides), 340px)); padding: var(--safe);
    grid-template: "rival rival" "board board" "status status" "chat me" / auto 1fr; width: 100%; gap: 18px 14px;
    justify-content: center; }
  #game > .strip, #status { width: var(--wide); }
  #rival { grid-area: rival; } #board { grid-area: board; } #status { grid-area: status; }
  #chat-open { position: relative; left: auto; bottom: auto; grid-area: chat; align-self: stretch; }
  #game > #me { grid-area: me; width: 100%; }
  #game { grid-template-columns: auto minmax(0, 1fr); width: var(--wide); margin: 0 auto; box-sizing: content-box; padding-left: 0; padding-right: 0; }
  #game.solo > #me { grid-column: 1 / 3; }
  #chat-box { position: fixed; left: 0; right: 0; bottom: var(--keyboard, 0px); width: auto; padding-bottom: env(safe-area-inset-bottom);
    height: min(440px, calc(var(--view, 100dvh) * .7)); }
  #chat-close { min-width: 90px; }
}
@media (max-width: 760px) {
  :root { --p: 3px; --board: min(100vw - 26px - var(--sides), 100dvh - 186px - var(--ends)); }
  .screen { padding: calc(18px + env(safe-area-inset-top)) calc(18px + env(safe-area-inset-right)) calc(18px + env(safe-area-inset-bottom)) calc(18px + env(safe-area-inset-left)); }
  .hero { margin-bottom: 16px; } h1 { font-size: 5.6rem; margin-bottom: 1rem; }
  .lead { font-size: 1.1rem; line-height: 1.15; margin-bottom: .7rem; } .note { margin: .7rem 0 1rem; line-height: 1.1; }
  .modes { gap: 14px; } .mode { padding: 7px 14px 11px; font-size: 1rem; line-height: 1.1; } .mode strong { font-size: 1.6rem; }
  .btn { padding-left: 15px; padding-right: 15px; }
  #game { --wide: max(var(--board), min(100vw - 26px - var(--sides), 300px)); gap: 13px 12px; }
  .strip { min-height: 48px; padding: 2px 10px 4px; gap: 9px; } .strip > svg { width: 32px; }
  .who b { font-size: 1.3rem; } .eaten { font-size: .95rem; } .clock { font-size: 2.2rem; }
  #status { font-size: 1.15rem; line-height: 1.1; min-height: 1.1em; }
  #chat-open { min-height: 48px; padding: 2px 12px 6px; font-size: 1.15rem; }

  /* tutorial: cabe na tela, e a resposta ocupa o lugar da explicação */
  #tutorial { padding: 0; place-items: stretch; overflow: hidden; }
  #tutorial .panel { height: 100dvh; display: flex; flex-direction: column; gap: 12px;
    padding: calc(14px + env(safe-area-inset-top)) 14px calc(14px + env(safe-area-inset-bottom)); }
  .steps { gap: 8px; margin: 0 var(--p); } .step { height: 9px; }
  .lesson, .lesson.text { flex: 1; min-height: 0; overflow-y: auto; grid-template-columns: 1fr; grid-template-rows: auto auto; align-content: space-evenly;
    padding: .6rem .8rem .8rem; --board: min(100vw - 80px, 100dvh - 336px); }
  .lesson.text { align-content: start; }
  .lesson h2 { font-size: 1.8rem; margin-bottom: .35rem; } .lesson p { font-size: 1.05rem; line-height: 1.12; margin-bottom: .45rem; }
  .lesson .text-body { grid-area: 1 / 1; align-self: start; } .lesson .board { grid-area: 2 / 1; margin: 10px auto; }
  .lesson .feedback { grid-area: 1 / 1; align-self: start; margin: 2.3rem var(--p) 0; min-height: 7.4rem; }
  .lesson.solved .text-body p { visibility: hidden; } .lesson:not(.solved) .feedback { visibility: hidden; }
  .lesson .btn { min-height: 44px; font-size: 1.1rem; }
  .nav { margin: 0 var(--p) var(--p); gap: 13px; flex-wrap: nowrap; } #tutorial .nav .btn { flex: 1 1 auto; }
}
@media (max-width: 999px) and (max-height: 600px) {
  html { font-size: 18px; }
  h1 { font-size: 4.4rem; margin-bottom: .8rem; } #menu .hero { display: none; } .mode strong { font-size: 1.45rem; } .modes { gap: 12px; }
}
@media (max-width: 760px) and (max-height: 500px) {
  html { font-size: 17px; }
  :root { --board: min(100vw - 26px - var(--sides), 100dvh - 158px - var(--ends)); }
  #menu .note { display: none; } .screen { padding: 12px 16px; } h1 { font-size: 4rem; } .lead { font-size: 1.05rem; }
  .mode { padding: 4px 12px 8px; }
  #game { gap: 10px; } .strip { min-height: 40px; padding: 0 8px 2px; } .strip > svg { width: 26px; } .eaten { height: 17px; margin-top: 0; }
  #chat-open { min-height: 44px; } #me { min-height: 44px; }
  #tutorial .panel { gap: 9px; padding: 10px; } .lesson, .lesson.text { --board: min(100vw - 80px, 100dvh - 260px); padding: .4rem .7rem .5rem; }
  .lesson .board { margin: 7px auto; } .lesson h2 { font-size: 1.5rem; margin-bottom: .2rem; } .lesson p { margin-bottom: .3rem; }
  .lesson .feedback { margin-top: 1.8rem; min-height: 0; } #tutorial .nav .btn { min-height: 44px; padding: 2px 12px 6px; font-size: 1.1rem; }
}
/* celular deitado: tabuleiro na altura toda, o resto ao lado */
@media (max-height: 560px) and (min-aspect-ratio: 5/4) {
  :root { --p: 3px; --board: calc(100dvh - 26px - var(--ends)); }
  html { font-size: 18px; }
  .hero { display: none; }
  .screen { padding: 14px calc(20px + env(safe-area-inset-right)) 14px calc(20px + env(safe-area-inset-left)); }
  #menu .panel { width: 100%; display: grid; grid-template-columns: 1fr 1.1fr; gap: 32px; align-items: center; }
  h1 { font-size: clamp(4.4rem, 13vw, 6.4rem); margin-bottom: 1rem; } .lead { font-size: 1.1rem; margin-bottom: .6rem; } .note { margin: .5rem 0 0; }
  .modes { gap: 13px; } .mode { padding: 5px 14px 9px; font-size: 1rem; } .mode strong { font-size: 1.5rem; }
  .tag-big { font-size: 3.2rem; } .radar { margin: .8rem var(--p); height: 14px; } .nav { margin-top: .6rem; }
  #game { width: auto; margin: 0; justify-content: center; align-content: center; gap: 13px 22px;
    padding: calc(13px + env(safe-area-inset-top)) max(14px, env(safe-area-inset-right)) calc(13px + env(safe-area-inset-bottom)) max(14px, env(safe-area-inset-left)); box-sizing: border-box;
    grid-template: "board rival" auto "board status" 1fr "board me" auto "board chat" auto / var(--board) minmax(0, 290px); }
  #game > .strip, #game > #me, #status { width: 100%; } #status { align-self: center; }
  #game.solo { grid-template: "board rival" auto "board status" 1fr "board me" auto / var(--board) minmax(0, 290px); }
  #game.solo > #me { grid-column: auto; }
  #toast { left: auto; right: 12px; transform: none; max-width: 46vw; }
  .strip { min-height: 58px; } #chat-open { justify-self: start; min-height: 46px; }
  #chat-box { left: auto; right: 0; width: min(400px, 100vw); height: min(440px, calc(var(--view, 100dvh) - 6px)); }

  #tutorial { padding: 0; place-items: stretch; overflow: hidden; }
  #tutorial .panel { width: 100%; height: 100dvh; display: flex; flex-direction: column; gap: 10px;
    padding: 10px calc(12px + env(safe-area-inset-right)) calc(10px + env(safe-area-inset-bottom)) calc(12px + env(safe-area-inset-left)); }
  .steps { margin: 0 var(--p); } .step { height: 8px; }
  .lesson { flex: 1; min-height: 0; overflow-y: auto; grid-template: 1fr / auto 1fr; gap: 0 1.2rem; padding: .3rem .8rem; --board: calc(100dvh - 124px); align-content: center; }
  .lesson.text { grid-template: auto / 1fr; }
  .lesson .board { grid-area: 1 / 1; margin: 9px; } .lesson .text-body, .lesson .feedback { grid-area: 1 / 2; align-self: center; margin-top: 0; }
  .lesson.text .text-body { grid-area: 1 / 1; }
  .lesson.solved .text-body { visibility: hidden; } .lesson:not(.solved) .feedback { visibility: hidden; }
  .lesson h2 { font-size: 1.6rem; margin-bottom: .3rem; } .lesson p { font-size: 1.05rem; line-height: 1.12; margin-bottom: .4rem; }
  .nav { margin: 0 var(--p) var(--p); flex-wrap: nowrap; } #tutorial .nav .btn { min-height: 44px; padding: 2px 16px 6px; font-size: 1.1rem; }
}
@media (max-height: 560px) and (min-aspect-ratio: 5/4) and (max-width: 640px) {
  #game { column-gap: 16px; } .strip { padding: 2px 8px 4px; gap: 7px; } .strip > svg { width: 24px; } .clock { font-size: 1.8rem; }
  .eaten { font-size: .85rem; } #quit { font-size: .95rem; padding-left: 0; padding-right: 0; }
}
@media (max-width: 400px) { .who small { display: none; } }
@media (max-height: 560px) { .who small { display: none; } }
@media (prefers-reduced-motion: reduce) { .hero svg, .clock.hurry { animation: none; } }
"""

BODY = r"""
<main id="menu" class="screen">
  <div class="panel">
    <div>
      <div class="hero" id="hero" aria-hidden="true"></div>
      <h1>Damas</h1>
      <p class="lead">A gente procura alguém online para jogar com você. Se não tiver ninguém, um bot entra no lugar.</p>
      <p class="note">Sem cadastro. Nada é gravado: seu código e suas mensagens somem no fim da sessão.</p>
    </div>
    <div class="modes">
      <button class="mode" id="join"><strong>Jogar online</strong>Encontre um adversário agora.</button>
      <button class="mode alt" id="join-bot"><strong>Jogar com bot</strong>Começa na hora, sem esperar ninguém.</button>
      <button class="mode learn" id="learn"><strong>Aprender a jogar</strong>Tutorial rápido, jogando no tabuleiro.</button>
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
    <div class="radar" aria-hidden="true"><i id="radar"></i></div>
    <p class="lead" id="queue-text" aria-live="polite"></p>
    <p class="note" id="queue-left"></p>
    <div class="nav">
      <button class="btn hot" id="queue-bot">Jogar com bot já</button>
      <button class="btn" id="cancel">Cancelar</button>
    </div>
  </div>
</main>

<main id="game" hidden>
  <div class="strip" id="rival"></div>
  <div class="board" id="board"></div>
  <p id="status" aria-live="polite"></p>
  <button class="btn" id="chat-open">Chat<span id="unread" hidden></span></button>
  <div class="strip" id="me"></div>
</main>

<aside id="chat" hidden aria-label="Chat">
  <div id="chat-box" hidden>
    <div class="chat-top"><span id="chat-title"></span><button id="chat-close" aria-label="Fechar chat">Fechar</button></div>
    <div id="log" role="log"></div>
    <form id="chat-form" autocomplete="off">
      <input id="chat-text" maxlength="250" aria-label="Mensagem para o adversário" placeholder="Mensagem" enterkeyhint="send">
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
const LESSON_BOARDS = @LESSONS@;
const BOT_WAIT = @BOT_WAIT@;

let ws, screen = "menu", tag = "", st = null, retries = 0, stopped = false;
let retryTimer, mode = "join", fillAt = null, endsAt = null, toastTimer, overTimer;
let log = [], chatOpen = false, unread = 0, muted = false;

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
  $("over").hidden = true; clearTimeout(overTimer);
  if (name !== "game") { st = null; document.title = "Damas Online"; }
}

/* ---- desenhos em pixels ---- */
const MAN_ART = [
  "...kkkkkk...", ".kkhhhhhhkk.", "khhmmmmmmhhk", "khmmddddmmhk", "kmmdmmmmdmmk", "kmmdmmmmdmmk",
  "kmmmhhhhmmmk", "kdmmmmmmmmdk", "kddmmmmmmddk", "kddddddddddk", ".kkddddddkk.", "...kkkkkk..."];
const KING_ART = [
  "...kkkkkk...", ".kkhhhhhhkk.", "khhmmmmmmhhk", "khymmyymmyhk", "kmyymyymyymk", "kmyyyyyyyymk",
  "kmyyyyyyyymk", "kdoooooooodk", "kddmmmmmmddk", "kddddddddddk", ".kkddddddkk.", "...kkkkkk..."];
const PAINT = {
  w: {k: "#1f1a12", h: "#ffffff", m: "#f2e6c6", d: "#c2ab78", y: "#eda317", o: "#9a5f06"},
  r: {k: "#1f1a12", h: "#ee6a52", m: "#c42d1e", d: "#84190f", y: "#ffc93c", o: "#b87708"},
};
function pieceArt(code) {
  const make = (name, attrs) => {
    const node = document.createElementNS("http://www.w3.org/2000/svg", name);
    for (const key in attrs) node.setAttribute(key, attrs[key]);
    return node;
  };
  const rows = code === code.toUpperCase() ? KING_ART : MAN_ART, paint = PAINT[code.toLowerCase()];
  const svg = make("svg", {viewBox: "0 0 12 12", "shape-rendering": "crispEdges", "aria-hidden": "true"});
  rows.forEach((row, y) => {
    for (let x = 0, end; x < 12; x = end) {
      for (end = x + 1; row[end] === row[x]; end++);
      if (row[x] !== ".") svg.append(make("rect", {x, y, width: end - x, height: 1, fill: paint[row[x]]}));
    }
  });
  return svg;
}

/* ---- tabuleiro: usado na partida e no tutorial ---- */
const PIECE = {w: "pedra branca", W: "dama branca", r: "pedra vermelha", R: "dama vermelha"};
const squareName = sq => "abcdefgh"[sq % 8] + (8 - (sq >> 3));
class BoardView {
  constructor(root, id) { this.root = root; this.id = id; this.key = null; }
  set({key, board, flip = false, moves = [], last = null, onMove}) {
    if (key !== this.key) { this.path = []; this.locked = false; }
    const fresh = key !== this.key && this.key !== null;
    Object.assign(this, {key, board, flip, moves, last, onMove});
    this.draw();
    if (fresh && last && !this.dragged) this.animate(last);
    this.dragged = false;
  }
  matching() {
    return this.moves.filter(move => this.path.every((sq, i) => move.path[i] === sq));
  }
  click(sq) {
    if (this.locked) return;
    const at = this.path.length;
    if (at) {
      let next = this.matching().filter(move => move.path[at] === sq);
      // Tocar direto no destino final também vale, se não houver dúvida.
      if (!next.length && at === 1) next = this.matching().filter(move => move.path[move.path.length - 1] === sq);
      if (next.length) {
        this.path.push(sq);
        if (next.length === 1) {
          this.dragged = this.path.length > 2;
          this.path = [...next[0].path]; this.locked = true; this.draw();
          this.onMove(next[0]);
        } else this.draw();
        return;
      }
    }
    this.path = this.moves.some(move => move.path[0] === sq) && !(at === 1 && this.path[0] === sq) ? [sq] : [];
    this.draw();
  }
  draw() {
    const focused = document.activeElement && this.root.contains(document.activeElement) ? document.activeElement.id : null;
    const {path} = this, at = path.length, options = at ? this.matching() : [];
    const movable = new Set(this.moves.map(move => move.path[0]));
    const goals = new Set(this.locked ? [] : options.map(move => move.path[at]));
    const pieces = [...this.board];
    const gone = new Set();
    if (at > 1) {
      pieces[path[at - 1]] = this.board[path[0]];
      if (path[at - 1] !== path[0]) pieces[path[0]] = ".";
      options[0].taken.slice(0, at - 1).forEach(sq => gone.add(sq));
    }
    const cells = [];
    for (let i = 0; i < 64; i++) {
      const sq = this.flip ? 63 - i : i;
      if (((sq >> 3) + sq % 8) % 2 === 0) { cells.push(el("div", {className: "sq"})); continue; }
      const code = pieces[sq], can = !this.locked && movable.has(sq) && at < 2, goal = goals.has(sq);
      let cls = "sq dark";
      if (this.last && this.last.path.includes(sq)) cls += " last";
      if (can && !at) cls += " can";
      if (at && path[at - 1] === sq) cls += " picked";
      if (goal) cls += " goal";
      if (gone.has(sq)) cls += " eaten-now";
      const label = squareName(sq) + (code === "." ? "" : ", " + PIECE[code]) + (goal ? ", destino" : "");
      cells.push(el("button", {type: "button", id: this.id + sq, className: cls, disabled: !(can || goal || at),
        tabIndex: can || goal ? 0 : -1, "aria-label": label, onclick: () => this.click(sq)}, code !== "." && pieceArt(code)));
    }
    this.root.replaceChildren(...cells);
    if (focused && $(focused)) $(focused).focus();
  }
  animate({path, taken}) {
    if (matchMedia("(prefers-reduced-motion: reduce)").matches) return;
    const end = path[path.length - 1], cell = $(this.id + end), piece = cell.querySelector("svg");
    if (!piece) return;
    const size = cell.offsetWidth, sign = this.flip ? -1 : 1, time = 220 * (path.length - 1);
    cell.classList.add("moving");
    piece.animate(path.map(sq => ({easing: "steps(6)", transform:
      `translate(${(sq % 8 - end % 8) * sign * size}px, ${((sq >> 3) - (end >> 3)) * sign * size}px)`})), time)
      .onfinish = () => cell.classList.remove("moving");
    const eaten = st && screen === "game" && (this.last.mine ? st.side === "w" ? "r" : "w" : st.side);
    taken.forEach((sq, i) => {
      if (!eaten || $(this.id + sq).firstChild) return;
      const ghost = pieceArt(eaten);
      $(this.id + sq).append(ghost);
      ghost.animate([{opacity: 1}, {opacity: 0}], {duration: 240, delay: 220 * (i + .6), fill: "both", easing: "steps(3)"})
        .onfinish = () => ghost.remove();
    });
  }
}
const table = new BoardView($("board"), "sq-");

/* ---- conexão ---- */
function store(token) { try { sessionStorage.setItem("damas", token); } catch (e) {} }
function stored() { try { return sessionStorage.getItem("damas"); } catch (e) { return null; } }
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
      stopped = true; show("menu"); $("join").disabled = $("join-bot").disabled = true;
      toast("O jogo foi aberto em outra aba. Continue por lá.", 0); return;
    }
    if (stopped) return;
    if (screen === "queue" || screen === "game") toast("Conexão perdida. Reconectando…", 0);
    retryTimer = setTimeout(connect, Math.min(5000, 500 * 2 ** retries++));
  };
}
function receive(msg) {
  if (msg.t === "welcome") {
    if (retries) $("toast").hidden = true;
    retries = 0; tag = msg.tag; store(msg.token); $("my-tag").textContent = tag;
    if (msg.inGame) newGame();
    else if (screen === "queue") send({t: "join"});
    else if (screen === "game" && (!st || !st.result)) {
      show("menu"); toast("A partida terminou enquanto você estava fora.", 6000);
    }
  } else if (msg.t === "queue") {
    if (screen !== "queue") show("queue");
    fillAt = Date.now() + msg.left * 1000;
    $("queue-text").textContent = "Procurando um adversário…"; $("queue-bot").disabled = false;
    tickQueue();
  } else if (msg.t === "check") {
    if (screen === "queue") { fillAt = null; $("queue-text").textContent = "Partida encontrada!"; $("queue-bot").disabled = true; tickQueue(); }
    send({t: "ready"});
  } else if (msg.t === "state") {
    if (screen === "menu" && msg.result) return;  // eco da própria desistência
    if (screen !== "game" || (st && st.result)) newGame();
    const first = !st;
    st = msg; endsAt = msg.left === null ? null : Date.now() + msg.left * 1000;
    if (first) {
      // Bot não conversa: sem chat, a barra do jogador ocupa a linha toda.
      $("chat").hidden = $("chat-open").hidden = st.rival.bot;
      $("game").classList.toggle("solo", st.rival.bot);
      renderChat();
    }
    update();
  } else if (msg.t === "chat") {
    if (muted && msg.tag !== tag) return;
    log.push(msg);
    if (log.length > 200) log.shift();
    if (!chatOpen) { unread++; if (msg.tag !== tag) toast(`${msg.tag}: ${msg.text}`, 4000); }
    renderChat();
  } else if (msg.t === "error") {
    toast(msg.text);
  }
}
function tickQueue() {
  const left = fillAt === null ? 0 : Math.max(0, Math.round((fillAt - Date.now()) / 1000));
  $("radar").style.width = 100 * (1 - left / BOT_WAIT) + "%";
  $("queue-left").textContent = fillAt === null ? "" : `Se ninguém aparecer, você joga com um bot em ${left} s.`;
}
setInterval(() => { if (screen === "queue") tickQueue(); }, 500);
function start(next) { mode = next; send({t: mode}); }

/* ---- partida ---- */
function newGame() {
  show("game"); st = null; table.key = null; log = []; unread = 0; muted = false;
  $("chat-text").value = ""; $("count").textContent = 250;
  openChat(innerWidth >= 1200 && innerHeight >= 700);
}
function update() {
  table.set({key: st.ply + (st.result || ""), board: st.board, flip: st.side === "r",
    moves: st.moves, last: st.last, onMove: move => {
      if (!send({t: "move", path: move.path, ply: st.ply})) { table.path = []; table.locked = false; table.draw(); }
    }});
  const foe = st.side === "w" ? "r" : "w";
  renderStrip("rival", foe, st.rival.tag, !st.myTurn && !st.result);
  renderStrip("me", st.side, "Você", st.myTurn);
  const must = st.moves.length && st.moves[0].taken.length;
  const status = st.result ? "Fim de jogo." : !st.rival.online ? `${st.rival.tag} caiu. Tem @RECONNECT@ s para voltar.`
    : !st.myTurn ? `Vez de ${st.rival.tag}.`
    : must ? must > 1 ? `Sua vez: capture ${must} peças. É obrigatório.` : "Sua vez: captura obrigatória."
    : st.ply < 2 ? `Sua vez. Você joga com as ${st.side === "w" ? "brancas" : "vermelhas"}.` : "Sua vez.";
  if ($("status").textContent !== status) $("status").textContent = status;
  document.title = st.myTurn ? "Sua vez! · Damas" : "Damas Online";
  tickClock();
  if (st.result) { clearTimeout(overTimer); overTimer = setTimeout(renderOver, st.why === "left" || st.why === "time" ? 0 : 1300); }
}
function renderStrip(id, side, name, active) {
  const foe = side === "w" ? "r" : "w";
  const eaten = 12 - [...st.board].filter(c => c.toLowerCase() === foe).length;
  const gone = id === "rival" && !st.rival.online;
  $(id).className = "strip" + (active ? " turn" : "");
  $(id).replaceChildren(...[pieceArt(side),
    el("div", {className: "who" + (gone ? " off" : "")}, el("b", null, name, id === "me" && el("small", null, tag)),
      el("div", {className: "eaten", role: "img", "aria-label": `Capturou ${eaten}`},
        ...Array.from({length: Math.min(eaten, 12)}, () => pieceArt(foe)), eaten ? el("span", null, eaten) : "0 capturas")),
    id === "me" && !st.result && el("button", {className: "quit", id: "quit", onclick: quit}, "Desistir"),
    active && el("span", {className: "clock", id: "clock"})].filter(Boolean));
}
function tickClock() {
  if (!$("clock") || endsAt === null) return;
  const left = Math.max(0, Math.ceil((endsAt - Date.now()) / 1000));
  $("clock").textContent = left;
  $("clock").classList.toggle("hurry", left <= 10);
}
setInterval(tickClock, 200);
function quit() {
  if (confirm("Desistir dá a vitória para o adversário. Desistir mesmo?") && send({t: "leave"})) show("menu");
}
const WHY = {
  win: {captured: "Você capturou todas as peças.", blocked: "O adversário ficou sem jogada.",
    time: "O tempo do adversário acabou.", left: "O adversário saiu da partida."},
  lose: {captured: "Suas peças acabaram.", blocked: "Você ficou sem jogada.",
    time: "Seu tempo acabou.", left: "Você saiu da partida."},
  draw: {repetition: "A mesma posição se repetiu três vezes.", quiet: "Foram 20 lances de cada lado só com damas, sem captura.",
    ending: "Final sem força para vencer: 5 lances de cada lado sem decisão."},
};
function renderOver() {
  $("over-title").textContent = {win: "Você ganhou!", lose: "Você perdeu", draw: "Empate"}[st.result];
  $("over-text").textContent = WHY[st.result][st.why];
  $("over").hidden = false; document.title = "Fim de jogo · Damas"; $("again").focus();
}

/* ---- chat ---- */
function openChat(open) {
  chatOpen = open; $("chat-box").hidden = !open; $("chat-open").classList.toggle("open", open);
  if (open) unread = 0;
  renderChat();
}
function mute() {
  if (!confirm("Silenciar o adversário até o fim da partida?")) return;
  muted = true; log = log.filter(msg => msg.tag === tag); renderChat();
}
function renderChat() {
  $("unread").hidden = !unread; $("unread").textContent = unread;
  $("chat-title").textContent = st ? st.rival.tag : "Chat";
  const lines = log.map(msg => el("p", null, msg.tag === tag ? el("b", null, "Você")
    : el("button", {type: "button", title: "Silenciar", onclick: mute}, msg.tag), ": " + msg.text));
  if (!lines.length) lines.push(el("p", {className: "empty"}, muted ? "Adversário silenciado."
    : "Só você e seu adversário leem esta conversa."));
  $("log").replaceChildren(...lines); $("log").scrollTop = $("log").scrollHeight;
}

/* ---- tutorial ---- */
let step = 0, result = null;
const para = (...kids) => el("p", null, ...kids);
const LESSONS = [
  {title: "Como se anda", board: "walk", text: [
    "Só se joga nas casas escuras. Você tem 12 pedras e anda uma casa por vez, na diagonal e sempre para a frente.",
    "As brancas começam. Toque numa pedra marcada e depois na casa de destino."],
    done: "Isso! Agora seria a vez do adversário."},
  {title: "Capturar", board: "take", text: [
    "Se há uma peça do adversário ao lado e a casa atrás dela está livre, você pula por cima e a captura.",
    "Capturar é obrigatório. Por isso só uma pedra pode jogar aqui: capture!"],
    done: "Boa! A pedra também pode capturar para trás."},
  {title: "Uma atrás da outra", board: "most", text: [
    "Se depois de capturar dá para capturar de novo, a mesma pedra continua.",
    "Vale sempre a jogada que captura mais peças. Capture as duas: toque casa por casa ou direto no final."],
    done: "Duas de uma vez!"},
  {title: "Virar dama", board: "crown", text: [
    "A pedra que termina a jogada na última linha vira dama e ganha uma coroa.",
    "Leve a pedra da frente até o fim."],
    done: "Coroada! Se a pedra só passa pela última linha no meio de uma captura, ela não vira dama."},
  {title: "A dama voa", board: "fly", text: [
    "A dama anda quantas casas quiser na diagonal, para a frente e para trás.",
    "Ela captura de longe e para em qualquer casa livre atrás da peça. Capture com a dama."],
    done: "É a peça mais forte do jogo."},
  {title: "Fim da partida", text: [
    "Ganha quem capturar todas as peças do adversário ou deixar ele sem jogada.",
    "Você tem @TURN@ segundos por jogada. Se o tempo acabar, perde a partida.",
    "Empata se a mesma posição se repetir três vezes, ou depois de 20 lances de cada lado só com damas e sem captura. Finais de poucas damas empatam em 5 lances de cada lado.",
    "Pronto! Que tal uma partida com o bot?"]},
];
const practice = new BoardView(el("div", {className: "board"}), "aula-");
function goTo(next) {
  step = next; result = null; practice.key = null; renderLesson();
  $("tutorial").scrollTop = 0; $("lesson-title").focus();
}
function renderLesson() {
  const lesson = LESSONS[step], last = step === LESSONS.length - 1;
  $("steps").setAttribute("aria-label", `Parte ${step + 1} de ${LESSONS.length}`);
  $("steps").replaceChildren(...LESSONS.map((_, i) => el("i", {className: "step" + (i <= step ? " on" : "")})));
  const button = (id, text, fn, hot) => el("button", {className: "btn" + (hot ? " hot" : ""), id, onclick: fn}, text);
  $("lesson").className = "lesson" + (lesson.board ? "" : " text") + (result ? " solved" : "");
  $("lesson").replaceChildren(...(lesson.board ? [practice.root] : []), el("div", {className: "text-body"},
    el("h2", {id: "lesson-title", tabIndex: -1}, lesson.title), ...lesson.text.map(text => para(text))),
    el("div", {className: "feedback"}, el("p", {className: "done", role: "status"}, result ? lesson.done : ""),
      result && button("retry", "Tentar de novo", () => goTo(step))));
  if (lesson.board) {
    const {board, moves} = LESSON_BOARDS[lesson.board];
    practice.set(result ? {key: "fim", board: result.after, last: result}
      : {key: "inicio", board, moves, onMove: move => { result = move; renderLesson(); $("next").focus(); }});
  }
  $("nav").replaceChildren(
    last ? button("train", "Jogar com bot", () => start("bot"), true)
      : button("next", "Continuar", () => goTo(step + 1), !!result),
    ...(step ? [button("back", "Voltar", () => goTo(step - 1))] : []),
    button("leave", "Sair", () => show("menu")));
}

$("hero").append(...["w", "r", "W", "R", "w", "r"].map(pieceArt));
$("learn").onclick = () => { show("tutorial"); goTo(0); };
$("join").onclick = () => start("join");
$("join-bot").onclick = $("queue-bot").onclick = () => start("bot");
$("cancel").onclick = () => { send({t: "leave"}); show("menu"); };
$("again").onclick = () => start(mode);
$("to-menu").onclick = () => show("menu");
$("chat-open").onclick = () => {
  openChat(true); $("toast").hidden = true;
  if (matchMedia("(hover: hover)").matches) $("chat-text").focus();  // no toque, não abre o teclado sozinho
};
$("chat-close").onclick = () => { openChat(false); $("chat-open").focus(); };
$("chat-text").oninput = () => $("count").textContent = 250 - $("chat-text").value.length;
$("chat-form").onsubmit = event => {
  event.preventDefault();
  const text = $("chat-text").value.trim();
  if (text && send({t: "chat", text})) { $("chat-text").value = ""; $("count").textContent = 250; }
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


def lesson_boards():
    """Posições do tutorial. As jogadas saem das regras, não são escritas à mão."""
    def square(name):
        return (8 - int(name[1])) * 8 + "abcdefgh".index(name[0])

    out = {}
    for key, white, red in [
        ("walk", "a1 c1 e1 g1 b2 d2 f2 h2 a3 c3 e3 g3", "b8 d8 f8 h8 a7 c7 e7 g7 b6 d6 f6 h6"),
        ("take", "e3 a3 h2", "d4 b8 g7"),
        ("most", "e3 g3", "d4 d6 h4 h8"),
        ("crown", "c7 a1", "h8 h6"),
        ("fly", "Ka1 h2", "d4 g5 b8"),
    ]:
        board = [0] * 64
        for names, side in ((white, WHITE), (red, RED)):
            for name in names.split():
                board[square(name[-2:])] = side * (2 if name[0] == "K" else 1)
        out[key] = {"board": board_text(board), "moves": [
            {"path": move[0], "taken": move[1], "after": board_text(apply_move(board, move))}
            for move in legal_moves(board, WHITE)]}
    return out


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

PAGE_VALUES = {"@LESSONS@": json.dumps(lesson_boards(), separators=(",", ":")),
               "@BOT_WAIT@": str(BOT_WAIT), "@TURN@": str(TURN_SECONDS),
               "@RECONNECT@": str(RECONNECT_SECONDS)}
for key, value in PAGE_VALUES.items():
    JS = JS.replace(key, value)

PAGE = (
    '<!doctype html><html lang="pt-BR"><head><meta charset="utf-8">'
    '<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">'
    '<meta name="theme-color" content="#123f39">'
    '<title>Damas Online</title><link rel="icon" href="data:,">'
    f"<style>{CSS}</style></head><body>{BODY}<script>{JS}</script></body></html>"
)
PAGE_HEADERS = {
    "Content-Security-Policy": (
        f"default-src 'none'; script-src {_csp_hash(JS)}; style-src {_csp_hash(CSS)}; "
        "img-src data:; font-src data:; connect-src 'self' ws: wss:; base-uri 'none'; "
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

    def square(name):
        return (8 - int(name[1])) * 8 + "abcdefgh".index(name[0])

    def setup(white, red):
        board = [0] * 64
        for names, side in ((white, WHITE), (red, RED)):
            for name in names.split():
                board[square(name[-2:])] = side * (2 if name[0] == "K" else 1)
        return board

    def paths(board, side=WHITE):
        return {"-".join("abcdefgh"[s % 8] + str(8 - s // 8) for s in path)
                for path, _ in legal_moves(board, side)}

    def game_at(board, turn=WHITE):
        game = Game()
        game.board, game.turn = board, turn
        game.moves = legal_moves(board, turn)
        return game

    def play(game, text):
        game.play(game.turn, [square(name) for name in text.split("-")])

    # contagem de lances a partir do início; as regras foram conferidas com a pydraughts
    def perft(board, side, depth):
        moves = distinct(legal_moves(board, side))
        if depth == 1:
            return len(moves)
        return sum(perft(apply_move(board, move), -side, depth - 1) for move in moves)

    for depth, total in enumerate([7, 49, 302, 1469, 7473, 37628], 1):
        check(perft(start_board(), WHITE, depth) == total, f"contagem com {depth} lances")

    # capturas
    check(paths(setup("e3 a3", "d4")) == {"e3-c5"}, "captura é obrigatória")
    check(paths(setup("e5", "d4")) == {"e5-c3"}, "pedra captura para trás")
    check(paths(setup("e3 g3", "d4 d6 h4")) == {"e3-c5-e7"}, "captura pela maioria")
    check(paths(setup("Ka1", "d4 h8")) == {"a1-e5", "a1-f6", "a1-g7"}, "dama voa")
    check(paths(setup("Ka1", "d4 e5")) == {"a1-b2", "a1-c3"}, "duas peças juntas bloqueiam")
    check(paths(setup("c1", "d2 f4")) == {"c1-e3-g5"}, "captura em cadeia")
    # passa pela última linha no meio da captura: continua pedra
    board = setup("b6", "c7 e7")
    move = legal_moves(board, WHITE)[0]
    check(len(move[1]) == 2 and apply_move(board, move)[square("f6")] == 1,
          "pedra que só passa pela última linha não vira dama")
    check(apply_move(setup("c7", ""), ((square("c7"), square("b8")), ()))[square("b8")] == 2,
          "vira dama ao parar na última linha")
    # a peça comida só sai no fim e não pode ser pulada duas vezes
    for path, taken in legal_moves(setup("Kd2", "c3 c5 e5 f4 g7"), WHITE):
        check(len(taken) == len(set(taken)), "não pula a mesma peça duas vezes")

    # fim de jogo
    game = game_at(setup("e3", "d4"))
    play(game, "e3-c5")
    check((game.winner, game.why) == (WHITE, "captured"), "vitória por captura")
    game = game_at(setup("b4 g1", "a5"))
    play(game, "g1-h2")
    check(game.winner is None, "vermelha pode capturar")
    game = game_at(setup("b2 c1 h2", "a3"))
    play(game, "h2-g3")
    check((game.winner, game.why) == (WHITE, "blocked"), "vitória por bloqueio")
    def shuffle_kings(white, forget):
        """Vai e volta com uma dama de cada lado até o jogo acabar."""
        game = game_at(setup(white, "Kb8"))
        while game.winner is None:
            play(game, ["a1-b2", "b8-a7", "b2-a1", "a7-b8"][game.ply % 4])
            if forget:
                game.seen.clear()
        return game.winner, game.why, game.ply

    check(shuffle_kings("Ka1 Kc1 Ke1", False) == (0, "repetition", 9), "empate por repetição")
    check(shuffle_kings("Ka1", True) == (0, "ending", 11), "empate em final curto")
    check(shuffle_kings("Ka1 Kc1 Ke1", True) == (0, "quiet", 40), "empate por 20 lances de dama")
    for bad in (None, 3, [], [1], ["a"], [[1]], {"a": 1}, [square("a3"), square("a4")]):
        try:
            Game().play(WHITE, bad)
        except RuleError:
            continue
        check(False, f"recusa jogada inválida {bad}")

    # partidas aleatórias sempre terminam
    for _ in range(150):
        game = Game()
        while game.winner is None:
            check(game.ply < 2000, "partida termina")
            game.play(game.turn, list(rng.choice(game.moves)[0]))

    # o bot ganha de quem joga ao acaso
    wins = 0
    for number in range(8):
        game, side = Game(), rng.choice((WHITE, RED))
        while game.winner is None:
            if game.turn == side:
                path = choose_move(game.board, side, set(game.seen), depth=2, budget=5)
            else:
                path = list(rng.choice(game.moves)[0])
            game.play(game.turn, path)
        wins += game.winner == side
    check(wins >= 7, f"bot ganha do acaso ({wins} de 8)")
    print("Tudo certo.")


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        selftest()
    else:
        web.run_app(make_app(), host="0.0.0.0", port=int(os.environ.get("PORT", 8080)),
                    access_log=None)
