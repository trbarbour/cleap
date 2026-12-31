#!/usr/bin/env python3
"""Step CA36K: CA35K's client and queue, with a look at the limits after so many payments. An account of its own follows each payment, and a model of
its own works out the plan, the choice of earlier members and the limits of a ledger. What the program does is counted and timed
(doc/reports/REPORT-CA36K.md). Run by hand; the study's check covers agda/clients/CA36K and agda/test/refused/CA36K only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36k/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36k/run.py record'         the same, but write agda/ca36k/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36k/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

Families, larger requests, the account of a ledger and the reading of answers are those of CA35K's run.py. Needs `agda` of the study's pin on the PATH, and
works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from itertools import combinations, pairwise, permutations
from math import comb
from pathlib import Path
from types import ModuleType
from typing import Final, Literal, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca36k" / "recorded.txt"
# One block with one name and no condition, and then the moves. The fifth has a move that is none, the sixth names a block that isn't there, and the
# eighth has a triple of two members.
MALFORMED: Final = ("p", "p 0", "p 0 0", "p 0 0 1 1 1 0 0", "p 0 0 1 1 1 0 0 1 4 1", "p 0 0 1 1 1 0 0 1 0 1 0 0 1", "p 0 0 1 1 1 0 0 1 2", "p 0 0 1 1 1 0 0 1 0 1 0 0", "q 0 0 1 1 1 0 0 0")

type Members = tuple[int, ...]
type Row = tuple[int, ...]


# What this account uses of CA35K's, with its types. It is loaded by its path, so mypy can't see it there.

class Block(Protocol):
    def numbers(self) -> list[int]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...
    def everything(self) -> int: ...


class Load(Protocol):
    @property
    def name(self) -> str: ...
    @property
    def family(self) -> Family: ...
    @property
    def union(self) -> int: ...


class Truth(Protocol):
    @property
    def family(self) -> Family: ...
    @property
    def images(self) -> tuple[frozenset[Row], ...]: ...
    @property
    def union(self) -> int: ...
    @property
    def apart(self) -> frozenset[frozenset[int]]: ...
    def shared(self, members: Members) -> int: ...


class Account(Protocol):
    def open(self, members: Members) -> bool: ...
    def solve(self, members: Members) -> None: ...


class Seen(Protocol):
    @property
    def low(self) -> int: ...
    @property
    def high(self) -> int: ...
    @property
    def drawn(self) -> int: ...
    @property
    def wasted(self) -> int: ...
    @property
    def returned(self) -> int: ...
    @property
    def counted(self) -> int | None: ...


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


_queued = loaded("ca35k")

small: Callable[[random.Random], Iterator[Family]] = _queued.small
like: Callable[[int, frozenset[tuple[int, int]], int], Family] = _queued.like
graphs: Callable[[random.Random, int], Iterator[tuple[int, frozenset[tuple[int, int]]]]] = _queued.graphs
wheel: Callable[[int, int], Load] = _queued.wheel
client_loads: Callable[[], Iterator[Load]] = _queued.client_loads
truth: Callable[[Family], Truth] = _queued.truth
account: Callable[[Truth], Account] = _queued.Ledger
one_seen: Callable[[Iterator[int]], Seen] = _queued.one_seen
timed: Callable[..., Sample] = _queued.timed
spread: Callable[[list[float]], str] = _queued.spread
new_program: Callable[[Path, Path], Program] = _queued._client.Program
LIMIT: Final[float] = _queued.LIMIT
HEAP: Final[str] = _queued.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36k: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What is asked

@dataclass(frozen=True)
class Offer:
    triples: tuple[Members, ...]

    def numbers(self) -> list[int]:
        return [0, len(self.triples), *(n for t in self.triples for n in t)]


type Payer = Literal["client", "queue", "group"]
PAYERS: Final[tuple[Payer, ...]] = ("client", "queue", "group")


@dataclass(frozen=True)
class Solves:
    """So many for the client, for the queue with a look after each, or for the queue with one look after all of them"""
    many: int
    by: Payer

    def numbers(self) -> list[int]:
        return [1 + PAYERS.index(self.by), self.many]


type Move = Offer | Solves
type Choice = Literal["if-gaining", "all-earlier"]
CHOICES: Final[tuple[Choice, ...]] = ("if-gaining", "all-earlier")


def request(engine: str, family: Family, period: int, choice: Choice, moves: Sequence[Move]) -> str:
    return " ".join([engine, *map(str, (period, CHOICES.index(choice), family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers()), len(moves), *(n for m in moves for n in m.numbers())))])


# ---------------------------------------------------------------------------------------------------------------------
# What is printed

@dataclass(frozen=True)
class Chosen:
    """One member of the plan: the earlier ones that are taken together for it, and what is taken off"""
    member: int
    together: Members
    saved: int


@dataclass(frozen=True)
class Told:
    low: int
    high: int
    plan: tuple[Chosen, ...]


@dataclass(frozen=True)
class Answer:
    looks: tuple[Seen, ...]      # after the opening and after each move
    told: tuple[Told, ...]       # the same of the ledger alone, if it was asked for
    paid: tuple[Members, ...]    # the earliest first
    queued: int


def answer(line: str, moves: int, blocks: int | None = None) -> Answer:
    """blocks: how many are in each plan, if the plans were asked for"""
    numbers = iter([int(n) for n in line.split()])

    def several() -> Members:
        return tuple(next(numbers) for _ in range(next(numbers)))

    looks, told = list[Seen](), list[Told]()
    for _ in range(moves + 1):
        looks.append(one_seen(numbers))
        if blocks is not None:
            told.append(Told(next(numbers), next(numbers), tuple(Chosen(next(numbers), several(), next(numbers)) for _ in range(blocks))))
    paid = tuple(tuple(next(numbers) for _ in range(2 + next(numbers))) for _ in range(next(numbers)))
    found = Answer(tuple(looks), tuple(told), paid, next(numbers))
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return found


# ---------------------------------------------------------------------------------------------------------------------
# The account: who pays what

def followed(of: Truth, moves: Sequence[Move], got: Answer) -> None:
    """Each move in a ledger of the account's own. A group pays up to its number without a look at the limits."""
    ledger, queue, spent = account(of), list[Members](), 0

    def wrong(what: str) -> NoReturn:
        fail(f"{of.family}, {moves}: {what}; {got}")

    for move, (old, new) in zip(moves, pairwise(got.looks), strict=True):
        if not old.low <= new.low <= of.union <= new.high <= old.high or new.counted not in (None, of.union):
            wrong(f"the number is {of.union}")
        if isinstance(move, Offer):
            queue += move.triples
            if new != old:
                wrong("an offer changes something")
            continue
        paid, reads = move.many - (new.returned - old.returned), 0
        if not 0 <= paid <= move.many:
            wrong("solves are lost")
        for _ in range(paid):
            if move.by != "client":
                while queue and not ledger.open(queue[0]):
                    queue.pop(0)
                    reads += 1
                if not queue or got.paid[spent] != queue.pop(0):
                    wrong("the queue pays another one")
            if spent >= len(got.paid) or not ledger.open(got.paid[spent]):
                wrong("what is paid tells nothing")
            ledger.solve(got.paid[spent])
            spent += 1
        # A group that has begun looks for a next one, though the number may be known by now.
        if move.by != "client" and paid < move.many and (new.low != new.high if move.by == "queue" else old.low != old.high):
            reads += len(queue)
            if any(map(ledger.open, queue)):
                wrong("the queue has a question left")
            queue.clear()
        if new.wasted - old.wasted != reads or new.drawn - old.drawn != (paid if move.by != "client" else 0):
            wrong(f"{reads} are read in vain")
    if spent != len(got.paid) or got.queued != len(queue) or len({frozenset(m) for m in got.paid}) != spent:
        wrong("something is paid twice, or the queue is another one")


# ---------------------------------------------------------------------------------------------------------------------
# The model: what a ledger tells

@dataclass
class Model:
    """The plan, the choices and the limits from the numbers of the pairs and triples that were paid. A block's name counts from the newest one."""
    of: Truth
    choice: Choice
    sizes: tuple[int, ...] = ()
    low: dict[tuple[int, int], int] = field(default_factory=dict)
    high: dict[tuple[int, int], int] = field(default_factory=dict)
    third: dict[Members, int] = field(default_factory=dict)      # the first name was looked for in the cell of the other two

    def __post_init__(self) -> None:
        self.sizes = tuple(len(i) for i in self.of.images)
        for a, b in permutations(range(len(self.sizes)), 2):
            self.low[a, b] = 0
            self.high[a, b] = 0 if frozenset((a, b)) in self.of.apart else min(self.sizes[a], self.sizes[b])

    def learn(self, members: Members, by_queue: bool) -> None:
        number = self.of.shared(members)
        if len(members) == 2:
            for pair in permutations(members):
                self.low[pair[0], pair[1]] = self.high[pair[0], pair[1]] = number
        else:
            for order in permutations(members) if by_queue else (members,):
                self.third[tuple(order)] = number

    def certain(self, a: int, b: int, c: int) -> int:
        return max(self.third.get((a, b, c), 0), *(self.low[x, y] + self.low[y, z] - self.sizes[y] for x, y, z in ((a, b, c), (b, a, c), (a, c, b))))

    def possible(self, a: int, b: int, x: int) -> int:
        return min(self.high[a, b], self.high[a, x], self.high[b, x], *(self.third[k] for k in ((b, a, x), (a, b, x)) if k in self.third))

    def plan(self) -> tuple[list[int], dict[int, int]]:
        """The largest pair that joins a new member to the earlier ones comes next. No pair with a number: the newest of the others."""
        names = range(len(self.sizes))
        edges = sorted(((a, b) for a in names for b in names if a < b), key=lambda e: (-self.low[e], e))
        placed, others, parent = list[int](), list(names), dict[int, int]()
        while others:
            edge = next((e for e in edges if (e[0] in placed) != (e[1] in placed)), None)
            if edge is None or not self.low[edge]:
                new = others[0]
            else:
                new, old = edge if edge[1] in placed else edge[::-1]
                parent[new] = old
            placed.append(new)
            others.remove(new)
        return placed, parent

    def together(self, near: Sequence[int], x: int) -> Members:
        if self.choice == "all-earlier":
            return tuple(near)
        taken = list[int]()
        for a in near:
            if self.low[a, x] > sum(self.possible(b, a, x) for b in taken):
                taken.append(a)
        return tuple(taken)

    def saved(self, near: Sequence[int], x: int) -> int:
        """One earlier member, or two, or those that are chosen"""
        best = max([0, *(self.low[a, x] for a in near), *(self.low[a, x] + self.low[b, x] - self.possible(a, b, x) for a, b in combinations(near, 2))])
        chosen = self.together(near, x)
        return max(best, sum(self.low[a, x] for a in chosen) - sum(self.possible(a, b, x) for a, b in combinations(chosen, 2)))

    def told(self) -> Told:
        order, parent = self.plan()
        chosen, least = list[Chosen](), 0
        for place, x in enumerate(order):
            earlier = order[:place]
            near = [a for a in reversed(earlier) if self.low[a, x]]
            chosen.append(Chosen(x, self.together(near, x), self.saved(near, x)))
            twice = sum(self.certain(parent[c], c, x) for c in earlier if c in parent)
            least += max(0, self.sizes[x] - max(0, sum(self.high[a, x] for a in earlier) - twice))
        return Told(max([least, *self.sizes]), sum(self.sizes) - sum(c.saved for c in chosen), tuple(chosen))


def modelled(of: Truth, choice: Choice, moves: Sequence[Move], got: Answer) -> None:
    """What each ledger tells, and the best of all looks, if there was one after each move"""
    model, paid = Model(of, choice), iter(got.paid)
    low, high = got.looks[0].low, got.looks[0].high
    if model.told() != got.told[0] or (low, high) != (got.told[0].low, got.told[0].high):
        fail(f"{of.family}: at the opening {got.told[0]}, and not {model.told()}")
    for move, (old, new), told in zip(moves, pairwise(got.looks), got.told[1:], strict=True):
        if isinstance(move, Solves):
            for _ in range(move.many - (new.returned - old.returned)):
                model.learn(next(paid), move.by != "client")
        mine = model.told()
        low, high = max(low, mine.low), min(high, mine.high)
        if mine != told or (new.low, new.high) != ((low, high) if new.counted is None else (of.union, of.union)):
            fail(f"{of.family}, {moves}, {move}: {told} and {new}, and not {mine} and {low}-{high}")


# ---------------------------------------------------------------------------------------------------------------------
# Compared

EVERY: Final = (1, 2, 4, 0)        # a look after so many payments; 0: after a round of the client, and after all that the queue pays


def pays(program: Program, requests: list[str]) -> list[str]:
    """Four processes side by side. Each writes its own counts, which nobody reads."""
    size = len(requests) // 4 + 1
    with ThreadPoolExecutor(4) as pool:
        return [line for lines in pool.map(lambda k: program.ask(requests[k * size:(k + 1) * size], program.path.parent / f"all{k}.tix"), range(4)) for line in lines]


def in_groups(many: int, every: int) -> tuple[Solves, ...]:
    if not many:
        return ()
    if not every:
        return (Solves(many, "group"),)
    return tuple(Solves(min(every, many - k), "group") for k in range(0, many, every))


def in_units(moves: Sequence[Move]) -> tuple[Move, ...]:
    return tuple(u for m in moves for u in ((m,) if isinstance(m, Offer) else (Solves(1, m.by),) * m.many))


def all_triples(size: int, rng: random.Random) -> tuple[Members, ...]:
    """Each set of members once, the sets and the members in any order"""
    names = list(combinations(range(size), 3))
    rng.shuffle(names)
    return tuple(tuple(rng.sample(t, 3)) for t in names)


def any_moves(of: Truth, rng: random.Random) -> tuple[Move, ...]:
    triples, enough = all_triples(len(of.family.blocks), rng), of.family.everything() + 1
    moves = list[Move]()
    for _ in range(rng.randrange(2, 10)):
        moves.append(Offer(tuple(rng.choices(triples, k=rng.randrange(6))) if triples else ()) if rng.random() < .4 else Solves(rng.randrange(enough // 3 + 2), rng.choice(PAYERS)))
    return (*moves, Solves(enough, "client"))


@dataclass(frozen=True)
class Why:
    """What a wider history has that the client alone doesn't have"""
    family: int
    client: tuple[int, int]
    both: tuple[int, int]
    same_plan: bool
    members: tuple[tuple[Chosen, Chosen], ...]


def explained(program: Program, number: int, of: Truth, period: int, choice: Choice, alone: Sequence[Move], both: Sequence[Move]) -> Why:
    """The first look of the client with its best upper limit (or lower one), beside the last ledger of the other history"""
    blocks = len(of.family.blocks)
    units = in_units(alone), tuple(both)
    lines = pays(program, [request("t", of.family, period, choice, m) for m in units])
    one, two = (answer(line, len(m), blocks) for line, m in zip(lines, units, strict=True))
    was, now = one.looks[-1], two.looks[-1]
    end = two.told[-1]
    look = next(t for t in one.told if (t.high == was.high if now.high > was.high else t.low == was.low))
    return Why(number, (was.low, was.high), (now.low, now.high), [c.member for c in look.plan] == [c.member for c in end.plan],
               tuple((a, b) for a, b in zip(look.plan, end.plan, strict=True) if a.saved > b.saved))


COLUMNS: Final = ("the client pays", "both pay", "from the queue", "both pay more", "fewer", "wider", "narrower", "both end with the number", "only one does: the client alone", "with the queue")


def compared(program: Program) -> list[str]:
    rng = random.Random(360)
    truths = [truth(f) for f in small(random.Random(33))] + [truth(like(size, near, rng.randrange(3))) for size, near in graphs(random.Random(341), 1500)]
    triples = [all_triples(len(t.family.blocks), rng) for t in truths]

    def asked(period: int, choice: Choice, moves: Sequence[Sequence[Move]]) -> list[Answer]:
        lines = pays(program, [request("p", t.family, period, choice, m) for t, m in zip(truths, moves, strict=True)])
        found = [answer(line, len(m)) for line, m in zip(lines, moves, strict=True)]
        for t, m, a in zip(truths, moves, found, strict=True):
            followed(t, m, a)
        return found

    lines = [f"compared: {len(truths)} families of up to 7 blocks. The client pays the pairs, then the queue pays triples in groups, then the client goes on. All triples are offered, each set of",
             "members once and in any order. There is a look at the limits after so many payments of the client and after each group. round: after a round of the client's questions, and after",
             "all that the queue pays. enough: credit for all pairs and triples. half: both histories get as much as all pairs and half of the triples that the client alone pays with enough;",
             "what the queue gives back goes to the client. wider, narrower: families in which the limits end further apart than those of the client alone, or closer",
             " | ".join(["look after", "choice", "credit", *COLUMNS])]
    reasons = list[str]()
    for choice in CHOICES:
        for every in EVERY:
            full = [comb(len(t.family.blocks), 2) for t in truths]
            alone = asked(every, choice, [(Solves(t.family.everything(), "client"),) for t in truths])
            for credit in ("enough", "half"):
                total = [t.family.everything() if credit == "enough" else p + max(0, len(a.paid) - p) // 2 for t, p, a in zip(truths, full, alone, strict=True)]
                first: list[tuple[Move, ...]] = [(Solves(k, "client"),) for k in total]
                own = alone if credit == "enough" else asked(every, choice, first)
                queued: list[tuple[Move, ...]] = [(Offer(q), Solves(p, "client"), *in_groups(k - p, every)) for q, p, k in zip(triples, full, total, strict=True)]
                back = asked(every, choice, queued)
                then: list[tuple[Move, ...]] = [(*m, Solves(a.looks[-1].returned, "client")) for m, a in zip(queued, back, strict=True)]
                both = asked(every, choice, then)
                amounts = Counter[str]()
                for number, (t, k, a, b, m) in enumerate(zip(truths, total, own, both, then, strict=True)):
                    if max(len(a.paid), len(b.paid)) > k:
                        fail(f"{t.family}: more than {k} is paid")
                    one, two = a.looks[-1], b.looks[-1]
                    width, wide = one.high - one.low, two.high - two.low
                    amounts.update({"the client pays": len(a.paid), "both pay": len(b.paid), "from the queue": two.drawn, "both pay more": len(b.paid) > len(a.paid), "fewer": len(b.paid) < len(a.paid),
                                    "wider": wide > width, "narrower": wide < width, "both end with the number": width == wide == 0,
                                    "only one does: the client alone": width == 0 < wide, "with the queue": wide == 0 < width})
                    if wide > width and credit == "enough":
                        why = explained(program, number, t, every, choice, first[number], m)
                        if not why.same_plan or not why.members:
                            fail(f"{t.family}: wider for another reason: {why}")
                        reasons.append(f"{choice}, a look after {every or 'a round'}: family {number}, the client alone {why.client[0]}-{why.client[1]}, both {why.both[0]}-{why.both[1]}, the same plan; "
                                       + "; ".join(f"for block {x.member} the client takes {list(x.together)} and saves {x.saved}, both take {list(y.together)} and save {y.saved}" for x, y in why.members))
                lines.append(" | ".join([str(every or "a round"), choice, credit, *(str(amounts[c]) for c in COLUMNS)]))
    lines += ["each wider case with enough credit, a block's name counted from the newest one:", *reasons]

    # Any moves; one look after each payment is the same whoever asks for it; and the model for each look
    other = [any_moves(t, rng) for t in truths]
    asked(1, "if-gaining", other)
    asked(0, "all-earlier", other)
    ones = [(Offer(q), Solves(comb(len(t.family.blocks), 2), "client"), Solves(len(q), "queue")) for t, q in zip(truths, triples, strict=True)]
    groups: list[tuple[Move, ...]] = [(o, c, *in_groups(q.many, 1)) for o, c, q in ones]
    for a, b in zip(asked(1, "if-gaining", ones), asked(1, "if-gaining", groups), strict=True):
        if (a.looks[-1].low, a.looks[-1].high, a.paid) != (b.looks[-1].low, b.looks[-1].high, b.paid):
            fail(f"a group of one isn't one solve from the queue: {a}, {b}")
    some = [t for t in truths[::SAMPLED]]
    seen = 0
    for choice in CHOICES:
        plans: list[tuple[Move, ...]] = [(Offer(all_triples(len(t.family.blocks), rng)[:5]), *((Solves(1, "client"),) * comb(len(t.family.blocks), 2)), *in_groups(4, 1), *((Solves(1, "client"),) * 12)) for t in some]
        for t, m, line in zip(some, plans, pays(program, [request("t", t.family, 1, choice, m) for t, m in zip(some, plans, strict=True)]), strict=True):
            modelled(t, choice, m, answer(line, len(m), len(t.family.blocks)))
            seen += len(m) + 1
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, "paid once: in each history above, and in 2 to 9 moves of any kind for each family, no set of members is paid twice, and each payment tells something",
            f"the model: for {len(some)} families and both choices, the plan, the choice for each member and the limits are the model's at all {seen} looks",
            f"refused: {len(MALFORMED)} malformed requests"]


SAMPLED: Final = 7


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

MOST: Final = 1000
ALONE: Final = "the client alone"


def loads() -> Iterator[tuple[Load, tuple[Move, ...], str]]:
    """Up to 1,000 triples, chosen by chance, go to the queue."""
    rng = random.Random(361)
    wanted = ("14 + 13 + 13 planes", "40 lines in five directions", "40 blocks in a path", "40 blocks with two images", "10 blocks with one bit each")
    for item in (wheel(3, 4), *(item for item in client_loads() if item.name in wanted)):
        size, enough = len(item.family.blocks), item.family.everything()
        triples = all_triples(size, rng)[:MOST]
        yield item, (Solves(enough, "client"),), ALONE
        for every in EVERY:
            yield item, (Offer(triples), Solves(comb(size, 2), "client"), *in_groups(len(triples), every), Solves(enough, "client")), f"the queue in groups of {every}" if every else "the queue in one group"


def ending(item: Load, line: str) -> tuple[Seen, int]:
    numbers = iter([int(n) for n in line.split()])
    end, queued = one_seen(numbers), next(numbers)
    if list(numbers) or not end.low <= item.union <= end.high or end.counted not in (None, item.union):
        fail(f"{item.name}: {end}; the number is {item.union}")
    return end, queued


def counted(program: Program) -> list[str]:
    lines = ["what one request does. All pairs are tested by position first; `if-gaining`; the client looks after as many solves as there are further blocks",
             "offered: triples in the queue; paid: by both; cells: looked up in the ledger; reads of the limits: by both",
             "request | the number | who pays | offered | limits | paid | from the queue | read in vain | still queued | cells | reads of the limits"]
    for item, moves, title in loads():
        line, ticks = program.work(request("e", item.family, len(item.family.blocks) - 1, "if-gaining", moves))
        end, queued = ending(item, line)
        paid = sum(m.many for m in moves if isinstance(m, Solves)) - end.returned
        lines.append(" | ".join(map(str, [item.name, item.union, title, sum(len(m.triples) for m in moves if isinstance(m, Offer)), f"{end.low}-{end.high}", paid, end.drawn, end.wasted, queued,
                                          program.functions(ticks, "CA30R.Ledger")["look"], program.functions(ticks, "CA32R.Combined")["many'45'bounds"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item, moves, title in loads():
        asked = request("e", item.family, len(item.family.blocks) - 1, "if-gaining", moves)
        line = subprocess.run([str(program)], input=asked, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
        ending(item, line)
        plan.append((item.name, title, [asked], [line]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, way): [] for name, way, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "who pays", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 7 % len(plan)
            for name, way, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, way].append(sample)
                    table.writerow([turn, name, way, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | who pays | elapsed ms: median (range) | allocated MB | live MB")
    for name, way, requests, want in plan:
        runs = taken[name, way]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {way} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca36k"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca36k", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return new_program(root / "out" / "Main", root / "ca36k" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "-fhpc")
                report = "\n".join([*compared(program), *counted(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "-rtsopts").path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
