#!/usr/bin/env python3
"""Step CA32T: rows that are asked for by number get a text each, and another process makes a reader from such a text, compiled. Results,
texts, statuses and refusals are compared with an account that follows every row on its own and has CA32I's own writer of the format. What
the program does is counted, and the ways to get to a row again are timed (doc/reports/REPORT-CA32T.md). Run by hand; the
study's check covers agda/clients/CA32T and agda/test/refused/CA32T only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32t/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32t/run.py record'    the same, but write agda/ca32t/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32t/run.py time'      write agda/ca32t/times.txt and raw.csv; needs an idle machine

The format, the plans and the list of places in the order of the search are those of agda/ca32i/run.py and what it loads. Needs `agda`
of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, NoReturn, Protocol, TypeIs

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca32t"
ROUNDS: Final = 7
REPEATED: Final = 5

type Route = tuple[tuple[str, int], ...]


# What this account uses of CA32I's and its types. Its own module loads others by their paths, so mypy can't see them there.

class Guard(Protocol):
    differ: bool
    left: int
    right: int


class Block(Protocol):
    keys: tuple[str, ...]
    guards: tuple[Guard, ...]
    terms: tuple[int, ...]                           # 0 and 1 are bits, 2 + x is the position x


class Fork(Protocol):
    key: str
    left: "Plan"
    right: "Plan"


type Plan = Block | Fork


class Request(Protocol):
    fuel: int
    given: Route                                     # the newest first
    plan: Plan


class Place(Protocol):
    choices: Route
    row: tuple[int, ...]                             # the last bit first
    answer: str
    behind: str


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


_spec = importlib.util.spec_from_file_location("ca32i_run", HERE / "ca32i" / "run.py")
assert _spec and _spec.loader
saving = importlib.util.module_from_spec(_spec)
sys.modules["ca32i_run"] = saving
_spec.loader.exec_module(saving)


def requested(fuel: int, given: Route, plan: Plan) -> Request:
    made: Request = saving.Request(fuel, given, plan)
    return made


def every_place(r: Request) -> list[Place]:
    """In the order of the search"""
    places: list[Place] = saving.every_place(r)
    return places


def text_of(r: Request, choices: Route, row: tuple[int, ...]) -> str:
    return str(saving.text(saving.Saved(1, r, choices, row)))


def asking(r: Request) -> str:
    return str(saving.asking(r))


def printed(places: list[Place], q: int, k: int) -> str:
    return str(saving.printed(places, q, k))


def forked(p: Plan) -> TypeIs[Fork]:
    return isinstance(p, saving.Split)


type Keys = tuple[str, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32t: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account of the numbers: each assignment is made and followed on its own.

@dataclass(frozen=True)
class Row:
    answer: str
    text: str


def follow(r: Request, value: dict[str, int]) -> Row | None:
    """A key that nobody requested or decided has 0."""
    known = {k for k, _ in r.given}
    left, p = r.fuel, r.plan
    choices: list[tuple[str, int]] = []
    while forked(p):
        bit = value.get(p.key, 0)
        if p.key not in known:
            left -= 1
            known.add(p.key)
            choices.append((p.key, bit))
        p = p.right if bit else p.left
    drawn = tuple(value.get(k, 0) for k in p.keys)

    def term(t: int) -> int:
        return t if t < 2 else drawn[t - 2]
    if left < len(set(p.keys) - known) or any((term(g.left) != term(g.right)) != g.differ for g in p.guards):
        return None
    return Row("".join(str(term(t)) for t in p.terms) + ".", text_of(r, tuple(choices), drawn[::-1]))


def rows(r: Request, keys: Keys) -> list[Row]:
    """All rows of a request, in the lexicographic order of its bits"""
    given = dict(reversed(r.given))
    found = []
    for bits in product((0, 1), repeat=len(keys)):
        value = dict(zip(keys, bits, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(keys, bits, strict=True)) and (row := follow(r, given | value)):
            found.append(row)
    return found


def told(picked: Sequence[Row | None]) -> str:
    return "".join(f"{row.answer}{row.text};" if row else "-;" for row in picked)


def listed(picked: Sequence[Row | None]) -> str:
    return "".join(f"{row.answer};" if row else "-;" for row in picked)


def pick(all_rows: Sequence[Row], numbers: Sequence[int]) -> list[Row | None]:
    return [all_rows[k] if k < len(all_rows) else None for k in numbers]


# ---------------------------------------------------------------------------------------------------------------------
# Lines for the program

def numbers_text(ns: Sequence[int]) -> str:
    return "".join(f"{n}." for n in (len(ns), *ns))


def keys_text(keys: Keys) -> str:
    return "".join(f"{n}." for n in (len(keys), *(n for k in keys for n in saving.bits(k))))


@dataclass(frozen=True)
class Asked:
    """Row numbers of a request, in chunks of one more than `less`, with at most so many levels kept"""
    keys: Keys
    numbers: tuple[int, ...]
    less: int
    levels: int

    def line(self, engine: str, *more: str) -> str:
        return " ".join([engine, f"{self.less}.", f"{self.levels}.", keys_text(self.keys), numbers_text(self.numbers), *more])


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool) -> Program:
    for part in ("src", "clients", "ca32t"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca32t", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = saving.plans.earlier.Program(root / "out" / "Main", root / "ca32t" / ".hpc")
    return made


def names_of(p: Plan) -> list[str]:
    """In the order in which the plan has them"""
    return list(dict.fromkeys((p.key, *names_of(p.left), *names_of(p.right)) if forked(p) else p.keys))


def some_keys(rng: random.Random, r: Request) -> Iterator[tuple[str, Keys]]:
    names = names_of(r.plan)
    yield "in the plan's order", tuple(names)
    yield "in the reversed order", tuple(names[::-1])
    yield "one more, that nobody draws", (*names[:1], "11111", *names[1:])
    yield "without one", tuple(rng.sample(names, max(len(names) - 1, 0)))
    yield "mixed, one of them twice", tuple(rng.sample(names, len(names)) + names[:1])


def compared(program: Program) -> list[str]:
    rng = random.Random(3220)
    every = program.path.parent / "all.tix"
    seen: Counter[str] = Counter()
    crossed: dict[str, Counter[str]] = {}

    def same(requests: list[str], want: list[str]) -> list[str]:
        """Each call is one new process."""
        got = [line.strip() for line in program.ask(requests, every)]
        for request, w, g in zip(requests, want, got, strict=True):
            if g != w.strip():
                fail(f"{request}: the program prints {g!r}; expected {w!r}")
        return got

    def asked(keys: Keys, whole: int) -> Asked:
        return Asked(keys, tuple(rng.randrange(whole + 2) for _ in range(rng.randrange(1, 6))), rng.choice((0, 1, 3)), rng.randrange(3))

    @dataclass(frozen=True)
    class Case:
        request: Request
        places: list[Place]
        by_name: str
        rows: list[Row]
        ask: Asked

    cases: list[Case] = []
    for r in saving.small():
        places = every_place(r)
        for what, keys in some_keys(rng, r):
            all_rows = rows(r, keys)
            cases.append(Case(r, places, what, all_rows, asked(keys, len(all_rows))))
    same([c.ask.line("n", asking(c.request)) for c in cases], [listed(pick(c.rows, c.ask.numbers)) for c in cases])
    out = same([c.ask.line("t", asking(c.request)) for c in cases], [told(pick(c.rows, c.ask.numbers)) for c in cases])

    # Every text that the first process wrote goes to another one, with keys of its own.
    @dataclass(frozen=True)
    class Resumed:
        case: Case
        number: int
        place: int
        text: str
        mine: Asked
        k: int
        want: str

    by_keys: dict[tuple[Request, Keys], list[Row]] = {(c.request, c.ask.keys): c.rows for c in cases}
    resumed: list[Resumed] = []
    for c, line in zip(cases, out, strict=True):
        order = {text_of(c.request, p.choices, p.row): q for q, p in enumerate(c.places)}
        for number, piece in zip(c.ask.numbers, line.split(";")[:-1], strict=True):
            if piece == "-":
                seen["a number without a row"] += 1
                continue
            text = piece.split(".", 1)[1]
            q = order[text]                          # every text is one of a place of the search
            keys = rng.choice([keys for _, keys in some_keys(rng, c.request) if (c.request, keys) in by_keys])
            mine = asked(keys, len(by_keys[c.request, keys]))
            k = rng.choice((1, 2, 1000))
            resumed.append(Resumed(c, number, q, text, mine, k, f"{printed(c.places, q, k)} {told(pick(by_keys[c.request, keys], mine.numbers))}"))
            seen["a place behind a split"] += bool(c.places[q].choices)
            seen["a place with a first decision"] += bool(c.request.given)
            seen["a block that is cut behind the place"] += c.places[q].behind == "c"
            seen["the other process has other keys"] += keys != c.ask.keys
    wants = [x.want for x in resumed]
    same([x.mine.line("r", f"{x.k}.", asking(x.case.request), x.text) for x in resumed], wants)
    same([x.mine.line("p", f"{x.k}.", f"{x.number}.", keys_text(x.case.ask.keys), asking(x.case.request)) for x in resumed], wants)
    same([f"z {x.place}. {x.k}. {asking(x.case.request)}" for x in resumed], [printed(x.case.places, x.place, x.k) for x in resumed])

    # Wrong on purpose: the number of the row is taken for the number of answers before it.
    taken = [line.strip() for line in program.ask([f"o {x.number}. {asking(x.case.request)}" for x in resumed], every)]
    for x, got in zip(resumed, taken, strict=True):
        want = text_of(x.case.request, (p := x.case.places[x.number]).choices, p.row) if x.number < len(x.case.places) else "done"
        if got != want:
            fail(f"the text after {x.number} answers is {got}; expected {want}")
        there = crossed.setdefault(x.case.by_name, Counter())
        there["rows"] += 1
        if got != x.text:
            there["another place"] += 1
            there["other answers from there"] += got == "done" or printed(x.case.places, x.number, 1000) != printed(x.case.places, x.place, 1000)

    # Another plan, fuel or first decision in the other process
    changed = []
    for x in resumed:
        r = x.case.request
        for what, other in (("another plan", requested(r.fuel, r.given, saving.altered(rng, r.plan))), ("another fuel", requested(r.fuel + 1, r.given, r.plan)), ("another first decision", requested(r.fuel, (("11111", 1), *r.given), r.plan))):
            changed.append((what, x.mine.line("r", "9.", asking(other), x.text), "other plan" if what == "another plan" else "other run"))
    same([line for _, line, _ in changed], [want for *_, want in changed])
    if not all(seen.values()) or not all(c["another place"] for what, c in crossed.items() if what != "in the plan's order"):
        fail(f"the cases are too weak: {seen}, {crossed}")
    empty = asking(cases[0].request)
    malformed = [" ", "t", f"t 0. 0. 0. 0. {empty} 1.", f"t 0. 0. 1. 0. {empty}", f"t 0. 0. 0. 1. {empty}", f"t 0. 0. 0. 0.0. {empty}", f"t 0. 0. 0. 0. {empty}1.", f"r 0. 0. 0. 0. {empty} 1.", f"q 0. {empty}"]
    if refused := [line for line in program.ask(malformed, every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(cases)} requests with keys, {sum(len(c.ask.numbers) for c in cases)} row numbers. One process gives each row its text, equal to the account's text; {len(resumed)} texts go to a new process with keys of its own,",
            "with the account's status, answers from there, and rows with texts for its own numbers. The same by the number again, and by reading from the start",
            *(f"  {what}: {n}" for what, n in seen.items()), "wrong on purpose, the number of the row is taken for the number of answers before it. The keys are",
            *(f"  {what}: " + ", ".join(f"{end} {c[end]}" for end in ("rows", "another place", "other answers from there")) for what, c in crossed.items()),
            f"refused: {len(changed)} texts, for " + ", ".join(f"{what} {n}" for what, n in Counter(what for what, *_ in changed).items()), f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger plans, with 64 equal bits in front of each name. None has a guard, so row number k has the bits of k.

FUEL: Final = 1000
SIXTEEN: Final = 16


def free(first: int, amount: int) -> Plan:
    made: Plan = saving.free(first, amount)
    return made


def tree(first: int, depth: int) -> Plan:
    """Each split asks another name on each level, and all blocks draw the same four names."""
    if not depth:
        return free(101, 4)
    made: Plan = saving.Split(saving.name(first), tree(first + 1, depth - 1), tree(first + 1, depth - 1))
    return made


@dataclass(frozen=True)
class Large:
    what: str
    request: Request
    number: int
    keys: Keys

    def at(self, number: int, keys: Keys) -> Row:
        row = follow(self.request, dict(zip(keys, map(int, f"{number:0{len(keys)}b}"), strict=True)))
        assert row
        return row

    @property
    def place(self) -> int:
        """How many answers come before it"""
        s = saving.read(self.at(self.number, self.keys).text)
        assert s
        before, p, below = 0, self.request.plan, dict(s.choices)

        def answers(p: Plan) -> int:
            return answers(p.left) + answers(p.right) if forked(p) else 1 << len(p.keys)
        while forked(p):
            if below[p.key]:
                before += answers(p.left)
                p = p.right
            else:
                p = p.left
        return before + int("".join(map(str, s.row[::-1])), 2)


def larger() -> Iterator[Large]:
    for what, plan in {"one block of 4 names": free(101, 4), "one block of 18 names": free(101, 18), "33 blocks of 2 names in a chain": saving.chain(32, free(101, 2)), "32 blocks of 4 names in a tree": tree(1, 5)}.items():
        keys = tuple(names_of(plan)[::-1])
        whole = 2 ** len(keys)
        for where, number in (("a third of the rows", whole // 3), ("the last row", whole - 1)):
            yield Large(f"{what}, {where}", requested(FUEL, (), plan), number, keys)


ENGINES: Final = ("n", "t", "r 0", "p 0", "z", "r 16", "p 16")


def line_for(engine: str, x: Large) -> tuple[str, str]:
    """`t` and `n` ask for 16 rows from this one down. The others go on from the row by one answer, and then have as many rows of the plan's own order."""
    whole = 2 ** len(x.keys)
    plan = asking(x.request)
    near = Asked(x.keys, tuple(max(x.number - k, 0) for k in range(SIXTEEN)), SIXTEEN - 1, 2)
    row = x.at(x.number, x.keys)
    status = "e " + row.answer
    kind, _, amount = engine.partition(" ")
    own = x.keys[::-1]
    mine = Asked(own, tuple((x.number + 5 * k) % whole for k in range(int(amount or 0))), SIXTEEN - 1, 2)
    told_mine = told([x.at(k, own) for k in mine.numbers])
    match kind:
        case "n":
            return near.line("n", plan), listed([x.at(k, x.keys) for k in near.numbers])
        case "t":
            return near.line("t", plan), told([x.at(k, x.keys) for k in near.numbers])
        case "z":
            return f"z {x.place}. 1. {plan}", status
        case "r":
            return mine.line("r", "1.", plan, row.text), f"{status} {told_mine}".strip()
        case _:
            return mine.line("p", "1.", f"{x.number}.", keys_text(x.keys), plan), f"{status} {told_mine}".strip()


EXPLAINED: Final = ("Engines: n 16 rows by number, t the same with their texts; and in another process, for one answer from the first of these rows: r with its text, p by its number and the first keys again,",
                    "z from the start with the number of answers before it. Behind r and p: so many rows by number, with texts, for the keys in the plan's own order")
COUNTED: Final = (("CA15A.Solve", "store"), ("CA23G.Cursor", "next'45'in"), ("CA11C.Compressed", "put"), ("CA22B.Text", "read'45'digit"), ("CA22B.Text", "digits'45'by"), ("CA22B.Text", "same"))


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: solver starts (CA15A.Solve.store), steps to a next row (CA23G.Cursor.next-in), writes to an index (CA11C.Compressed.put), digits read, digits written, symbols compared (CA22B.Text)",
             *EXPLAINED, "case, engine | symbols in the text | solver | rows | put | read | written | compared"]
    for x in larger():
        for engine in ENGINES:
            line, want = line_for(engine, x)
            answer, counts = program.work(line)
            if answer.strip() != want:
                fail(f"{x.what}, {engine}: {answer[:2000]}; expected {want[:2000]}")
            lines.append(f"{x.what}, {engine} | {len(x.at(x.number, x.keys).text)} | " + " | ".join(str(program.functions(counts, module)[f]) for module, f in COUNTED))
    return lines


def timed(program: Program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*((x.what, engine, *line_for(engine, x)) for x in larger() for engine in ENGINES), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(line: str, want: str) -> float:
        requests = "\n".join([line] * REPEATED) if line else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if [got.strip() for got in done.stdout.split("\n")[:-1]] != ([want] * REPEATED if line else []):
            fail(f"{line}: {done.stdout[:2000]}")
        return 1000 * taken

    for n in range(-1, ROUNDS):
        for what, engine, line, want in random.Random(n).sample(every, len(every)):
            taken = once(line, want)
            if n >= 0:
                raw.append((what, engine, n, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw.", *EXPLAINED, "case, engine | time | allocated | live"]
    for what, engine, line, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (what, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([line] * REPEATED), capture_output=True, text=True, check=True)
        found = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{what}, {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {found['bytes allocated']} | {found['max_bytes_used']}")
    return "\n".join(lines) + "\n", raw


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" | "time" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name), command != "time")
        if command == "time":
            load = os.getloadavg()[0]
            shown, raw = timed(program)
            shown = f"processors {os.cpu_count()}, load before {load:.2f}\n{shown}"
            (STUDY / "times.txt").write_text(shown)
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([("case", "engine", "round", "milliseconds"), *raw])
            print(shown, end="")
            return
        report = "\n".join([*compared(program), *counted(program)]) + "\n"
    print(report, end="")
    recorded = STUDY / "recorded.txt"
    if command == "record":
        recorded.write_text(report)
    elif report != recorded.read_text():
        fail(f"this isn't what {recorded.name} says")


if __name__ == "__main__":
    main()
