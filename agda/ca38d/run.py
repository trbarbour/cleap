#!/usr/bin/env python3
"""Step CA38D: an upper limit from the number of visible rows, compiled (doc/reports/REPORT-CA38D.md). Run by hand; the study's check covers
agda/clients/CA38D and agda/test/refused/CA38D.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38d/run.py check'                 the replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38d/run.py record'                the same, but write agda/ca38d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38d/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA38D/Program.agda. The families are all 3,000 held-out ones of CA36R and CA37R. The account knows the rows that
each block shows, and CA37R's model follows each direct solve. Each way is asked with the cap and without it.
"""
import csv
import random
import statistics
import subprocess
import sys
import tempfile
import shutil
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38d" / "recorded.txt"
HELD_OUT: Final = 3000
ENOUGH: Final = 10 ** 6
type Members = tuple[int, ...]
type Turn = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38d: {message}")


class Block(Protocol):
    def numbers(self) -> list[int]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...


class Account(Protocol):
    family: Family
    everyone: range
    shared: Callable[[Members], int]
    union: int


class Asked(Protocol): ...


class Sum(Protocol):
    before: tuple[Members, ...]
    paid: tuple[Members, ...]
    fours: tuple[tuple[Members, int], ...]


class Region(Protocol):
    open: bool


class Told(Protocol):
    low: int
    high: int
    direct: bool
    found: int
    paid: int
    empty: int
    regions: tuple[Region, ...]
    count: Sum
    @property
    def known(self) -> bool: ...


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
_direct = landed("ca37r")
_count: Final[ModuleType] = sys.modules["ca36r_run"]
told: Final[Callable[[Account, str], Told]] = _direct.told
right: Final[Callable[[Account, Asked, Told, str], None]] = _direct.right
followed: Final[Callable[[Told, Sequence[int]], tuple[Told, list[Members]]]] = _direct.followed
chain: Final[Callable[[int], Family]] = _direct.chain
held_out: Final[Callable[[random.Random, int], Iterator[Account]]] = _count.held_out
new_account: Final[Callable[[Family, bool], Account]] = _count.Account
new_family: Final[Callable[[int, tuple[Block, ...]], Family]] = _count.new_family
new_block: Final[Callable[[int, Members, tuple[object, ...]], Block]] = _count.new_block
planes: Final[Callable[[int], Family]] = _count.planes
new_asked: Final[Callable[[int, int, int, tuple[Turn, ...]], Asked]] = _count.Asked
asked_as: Final[Callable[[str, Family, Asked], str]] = _count.request
asked_all: Final[Callable[[Program, Sequence[str]], list[str]]] = _count.asked_all
new_program: Final[Callable[[Path, Path], Program]] = _count.new_program
timed: Final[Callable[..., Sample]] = _count.timed
spread: Final[Callable[[list[float]], str]] = _count.spread
PLENTY: Final[int] = _count.PLENTY


# ---------------------------------------------------------------------------------------------------------------------
# What is asked

@dataclass(frozen=True)
class Way:
    name: str
    letter: str
    turns: tuple[Turn, ...]     # for pairs and triples, and for fours
    direct: int                 # in each of these turns and in the further ones
    further: int = 0
    credit: int = PLENTY        # the ordinary client's
    period: int = 0

    @property
    def asked(self) -> Asked:
        return new_asked(self.period, 0, self.credit, self.turns)


def request(way: Way, family: Family, cap: bool) -> str:
    return f"{way.letter} {int(cap)} {way.direct} {way.further} {asked_as(way.letter, family, way.asked)[2:]}"


CLIENT: Final = Way("the ordinary client", "O", (), 0)
AFTER_CLIENT: Final = Way("the caller, no turn", "R", (), 0)
SUM_ONCE: Final = Way("the sum, then direct, all in one turn", "R", ((PLENTY, PLENTY),), ENOUGH)
SUM_FOURS: Final = Way("the sum, then direct, four a turn", "R", ((4, 4),) * 70, 4, 130)
REGIONS_ONCE: Final = Way("direct by region after the client, in one turn", "B", (), ENOUGH)
REGIONS_FOURS: Final = Way("direct by region after the client, four a turn", "B", (), 4, 130)
REGIONS_ONES: Final = Way("direct by region after the client, one a turn", "B", (), 1, 510)
ALONE_ONCE: Final = Way("direct alone, in one turn", "D", (), ENOUGH)
ALONE_FOURS: Final = Way("direct alone, four a turn", "D", (), 4, 130)
ALONE_ONES: Final = Way("direct alone, one a turn", "D", (), 1, 510)
WAYS: Final = (SUM_ONCE, SUM_FOURS, REGIONS_ONCE, REGIONS_FOURS, REGIONS_ONES, ALONE_ONCE, ALONE_FOURS, ALONE_ONES)


def rows(of: Account) -> int:
    return 1 << of.family.positions


# ---------------------------------------------------------------------------------------------------------------------
# Compared

def prefix(shorter: Sequence[object], longer: Sequence[object]) -> bool:
    return list(shorter) == list(longer)[:len(shorter)]


STAGES: Final = ("at the end of the client", "with pairs and triples", "with fours", "at the change to direct counting", "with direct solves")


def stage(client: Told, got: Told) -> str:
    """Where a count that knows the number has learnt it"""
    if client.known:
        return STAGES[0]
    if got.direct:
        return STAGES[4 if got.paid else 3]
    return STAGES[2 if got.count.fours else 1]


def payments(got: Told) -> tuple[int, int, int]:
    return len(got.count.paid), len(got.count.fours), got.paid


def compared(program: Program) -> list[str]:
    families = list(held_out(random.Random(3600), HELD_OUT))
    plans = [(way, cap) for way in (CLIENT, AFTER_CLIENT, *WAYS, *(replace(w, direct=0, further=0) for w in WAYS)) for cap in (False, True)]
    got = iter(asked_all(program, [request(way, of.family, cap) for of in families for way, cap in plans]))
    full = [of for of in families if of.union == rows(of)]
    tables = {(way, cap): Counter[str]() for way in WAYS for cap in (False, True)}
    moves = {way: Counter[tuple[str, str]]() for way in (SUM_ONCE, SUM_FOURS)}
    saved = {way: {s: [0, 0, 0] for s in STAGES} for way in (SUM_ONCE, SUM_FOURS)}
    notes = Counter[str]()
    for of in families:
        said = {plan: told(of, next(got)) for plan in plans}
        for (way, cap), r in said.items():
            right(of, way.asked, r, way.name)
            if cap and r.high > rows(of):
                fail(f"{way.name}: {request(way, of.family, cap)}: {r.high} is above the cap")
        client = said[CLIENT, False]
        cut = said[CLIENT, True]
        if (cut.low, cut.high) != (client.low, min(client.high, rows(of))):
            fail(f"{request(CLIENT, of.family, True)}: {cut}, and without the cap {client}")
        notes["the client's upper limit is above the cap"] += client.high > rows(of)
        notes["and with the cap the limits meet"] += cut.known and not client.known
        notes["a single block has all rows"] += any(of.shared((m,)) == rows(of) for m in of.everyone)
        for way in WAYS:
            loose, tight = said[way, False], said[way, True]
            if not (loose.known and tight.known):
                fail(f"{way.name}: {request(way, of.family, True)}: the number isn't known: {loose}, {tight}")
            if way.letter != "R":
                # CA37R's model from the limits at the beginning. Of these, the upper one is checked here, and those of a region by `right`.
                for cap in (False, True):
                    begun = said[replace(way, direct=0, further=0), cap]
                    want, _ = followed(begun, (way.direct,) * (way.further + 1))
                    if said[way, cap] != want:
                        fail(f"{way.name}: {request(way, of.family, cap)}: {said[way, cap]}, and the model says {want}")
                    if cap and begun.high != min(said[replace(way, direct=0, further=0), False].high, rows(of)) and begun.high > begun.low:
                        fail(f"{way.name}: {request(way, of.family, cap)}: it begins with {begun}")
            if not (prefix(tight.count.paid, loose.count.paid) and prefix(tight.count.fours[::-1], loose.count.fours[::-1]) and tight.count.before == loose.count.before):
                fail(f"{way.name}: {request(way, of.family, True)}: it pays {tight.count}, and without the cap {loose.count}")
            if any(a > b for a, b in zip(payments(tight), payments(loose), strict=True)):
                fail(f"{way.name}: {request(way, of.family, True)}: the cap costs something: {payments(tight)}, {payments(loose)}")
            if of.union < rows(of) and way.letter == "D" and payments(tight) != payments(loose):
                notes["direct alone saves something though a row is missing"] += way is ALONE_ONES
            for cap in (False, True):
                r = said[way, cap]
                for name, amount in zip(COLUMNS, (len(r.count.before), *payments(r), r.empty, sum(payments(r))), strict=True):
                    tables[way, cap][name] += amount
                tables[way, cap]["families that pay less"] += cap and payments(r) != payments(loose)
            if way in moves:
                clients = said[AFTER_CLIENT, False], said[AFTER_CLIENT, True]
                here = stage(clients[1], tight)
                moves[way][stage(clients[0], loose), here] += 1
                for k, (a, b) in enumerate(zip(payments(loose), payments(tight), strict=True)):
                    saved[way][here][k] += a - b
    lines = [f"all {len(families)} held-out families. {len(full)} unions have all 2^j rows, by width: " + ", ".join(f"{j} bits {sum(of.family.positions == j for of in full)} of {sum(of.family.positions == j for of in families)}" for j in (3, 4, 5)),
             "each way gives the number, with the cap and without it. Each direct count is what CA37R's model says, and the cap never costs a solve of any kind",
             *(f"{name}: {n}" for name, n in notes.items()), "",
             " | ".join(["way", "cap", *COLUMNS, "families that pay less"])]
    lines += [" | ".join([way.name, "yes" if cap else "no", *(str(tables[way, cap][c]) for c in COLUMNS), str(tables[way, cap]["families that pay less"]) if cap else "-"]) for way in WAYS for cap in (False, True)]
    for way in moves:
        lines += ["", f"{way.name}: where the number is known, without the cap (rows) and with it (columns)", " | ".join(["", *STAGES, "all"])]
        lines += [" | ".join([a, *(str(moves[way][a, b]) for b in STAGES), str(sum(moves[way][a, b] for b in STAGES))]) for a in STAGES]
        lines += [" | ".join(["all", *(str(sum(moves[way][a, b] for a in STAGES)) for b in STAGES), str(len(families))]),
                  *(" | ".join([f"{what} saved", *(str(saved[way][b][k]) for b in STAGES), str(sum(saved[way][b][k] for b in STAGES))]) for k, what in enumerate(("pairs and triples", "fours", "direct solves")))]
    return [*lines, *inside_the_client(program, families), *alone(program)]


COLUMNS: Final = ("pairs and triples of the client", "of the sum", "fours", "direct solves", "that find nothing", "sum, fours and direct")


def inside_the_client(program: Program, families: list[Account]) -> list[str]:
    """If the ordinary client had the cap and looked at its limits after each solve, where would it stop? The first credit with which its lower limit is 2^j"""
    each = replace(CLIENT, period=1)
    ends = [told(of, line) for of, line in zip(families, asked_all(program, [request(each, of.family, False) for of in families]), strict=True)]
    at = [(of, len(r.count.before)) for of, r in zip(families, ends, strict=True) if r.low == rows(of)]
    low, high = [0] * len(at), [n for _, n in at]
    while any(a < b for a, b in zip(low, high, strict=True)):
        middle = [(a + b) // 2 for a, b in zip(low, high, strict=True)]
        for k, (reply, (of, _)) in enumerate(zip(asked_all(program, [request(replace(each, credit=m), of.family, False) for (of, _), m in zip(at, middle, strict=True)]), at, strict=True)):
            if told(of, reply).low == rows(of):
                high[k] = middle[k]
            else:
                low[k] = min(middle[k] + 1, high[k])
    spent, needed = sum(n for _, n in at), sum(high)
    return ["", f"the ordinary client with a look after each solve: {sum(len(r.count.before) for r in ends)} solves. Its lower limit reaches 2^j in {len(at)} families. They spend {spent} solves, and {needed} until then, so a cap inside the client could save at most {spent - needed}, in {sum(a < n for a, (_, n) in zip(high, at, strict=True))} families"]


def alone(program: Program) -> list[str]:
    """`below` itself, and malformed requests"""
    draw = random.Random(3801)
    asked = [(j, h) for j in range(12) for h in (0, 1, 2 ** j - 1, 2 ** j, 2 ** j + 1, 2 ** (j + 1))] + [(draw.randrange(70), draw.randrange(1 << draw.randrange(70))) for _ in range(2000)] + [(10 ** 9, 3), (10 ** 18, 10 ** 30)]
    said = program.ask([f"U {j} {h}" for j, h in asked], program.path.parent / "alone.tix")
    if wrong := [(j, h, r) for (j, h), r in zip(asked, said, strict=True) if int(r) != (h if j > 100 else min(h, 2 ** j))]:
        fail(f"the smaller one is wrong: {wrong[:3]}")
    malformed = ["U", "U 3", "U 3 4 5", "R", "R 2 0 0 0 0 0 0 1 1 1 0 0", "R 1 0 0 0 0", "Z 1 0 0 0 0 0 0 1 1 1 0 0", "D 1 0 0 0 0 0 0 1 1 1 0 0 7"]
    if refused := [r for r in program.ask(malformed, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return ["", f"`below` is the smaller one for {len(asked)} requests, the widest with 10^18 bits. refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# One request each

def loads() -> Iterator[tuple[str, Family]]:
    yield "family 311", [of.family for of in held_out(random.Random(3600), 311)][-1]
    yield "the chain, 16 of 16 rows", chain(0)
    yield "the chain, 15 of 16 rows", chain(1)
    yield "9 blocks that all share, 511 of 512 rows", planes(9)
    yield "9 blocks without conditions, 512 of 512 rows", new_family(9, tuple(new_block(9, tuple(range(9)), ()) for _ in range(9)))


SHOWN: Final = (SUM_ONCE, SUM_FOURS, REGIONS_ONCE, REGIONS_FOURS, ALONE_ONCE, ALONE_FOURS)


def counted(program: Program) -> list[str]:
    lines = ["what one request does. joins: of two blocks. conditions: how many the solver takes in. doublings: of the cap, in all turns",
             "request | way | cap | the number | pairs and triples | fours | direct solves | joins | conditions | caps | doublings"]
    for name, family in loads():
        of = new_account(family, False)
        for way in SHOWN:
            for cap in (False, True):
                line, ticks = program.work(request(way, family, cap))
                got = told(of, line)
                right(of, way.asked, got, name)
                if not got.known:
                    fail(f"{name}, {way.name}: the number isn't known: {got}")
                caps = program.functions(ticks, "CA38D.Cap")
                lines.append(" | ".join(map(str, [name, way.name, "yes" if cap else "no", got.low, len(got.count.before) + len(got.count.paid), len(got.count.fours), got.paid,
                                                  program.functions(ticks, "CA27F.Union")["joint"], program.functions(ticks, "CA13H.Store")["tell"], caps.get("below", 0), max(0, caps.get("doubled", 0) - caps.get("below", 0))])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

REPEATED: Final = 5
MANY: Final = 300


def measured(program: Program, rounds: int, raw: Path) -> None:
    some = list(held_out(random.Random(3600), MANY))
    jobs: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]

    def job(name: str, way: Way, cap: bool, ofs: Sequence[Account]) -> None:
        texts = [request(way, of.family, cap) for of in ofs]
        lines = program.ask(texts, program.path.parent / "none.tix")
        for of, line in zip(ofs, lines, strict=True):
            if not (got := told(of, line)).low <= of.union <= got.high:
                fail(f"{name}, {way.name}: {got}, and the number is {of.union}")
        jobs.append((name, f"{way.name}{', with the cap' if cap else ''}", texts, lines))
    for cap in (False, True):
        for way in (CLIENT, *SHOWN):
            job(f"the first {MANY} held-out families, once", way, cap, some)
        for name, family in loads():
            for way in (SUM_ONCE, ALONE_ONCE, ALONE_FOURS):
                job(name, way, cap, [new_account(family, False)] * REPEATED)
    taken: dict[tuple[str, str], list[Sample]] = {(name, title): [] for name, title, _, _ in jobs}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for name, title, lines, want in random.Random(turn).sample(jobs, len(jobs)):
                sample = timed(program.path, lines, want)
                if turn:
                    taken[name, title].append(sample)
                    table.writerow([turn, name, title, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"a whole process, reading and printing included, for the same request {REPEATED} times or for {MANY} families; one warm-up, then {rounds} rounds in mixed order; none was stopped")
    print("live: the most that a collection saw in one more run with -G1 -A64k -F0.1")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, title, lines, want in sorted(jobs, key=lambda job: [j[0] for j in jobs].index(job[0])):
        runs = taken[name, title]
        print(f"{name} | {title} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {timed(program.path, lines, want, '-G1', '-A64k', '-F0.1').live:.2f}")


def build(root: Path, name: str, *flags: str) -> Program:
    """More than one program may come from the same sources. Then they are checked once."""
    if not (root / "src").exists():
        for part in ("src", "clients", "ca38d"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca38d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / name / "Main", root / "ca38d" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            # The program that counts its calls is slow, so a plain one is compared.
            with tempfile.TemporaryDirectory() as name, ThreadPoolExecutor(1) as pool:
                root = Path(name)
                plain = build(root, "plain")
                counting = pool.submit(build, root, "counting", "--ghc-flag=-fhpc")
                report = "\n".join([*compared(plain), "", *counted(counting.result())]) + "\n"
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {report}")
            print("ca38d: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "plain"), int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
