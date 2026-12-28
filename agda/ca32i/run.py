#!/usr/bin/env python3
"""Step CA32I: a saved place with its plan, as text, that one process writes and another one goes on from, compiled. The
texts, the answers and the refusals are compared with an account that has its own writer and its own strict reader of the
format, tries every row, and lists every place of a request. What a return costs in a fresh process is timed
(doc/reports/REPORT-CA32I.md). Run by hand; the study's check covers agda/clients/CA32I and agda/test/refused/CA32I only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32i/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32i/run.py record'    the same, but write agda/ca32i/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32i/run.py time'      write agda/ca32i/times.txt and raw.csv; needs an idle machine

The guards and the shapes of the plans are those of agda/ca31i/run.py and what it loads. Needs `agda` of the study's pin on
the PATH, and works on a copy.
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
from collections.abc import Iterator
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca32i"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca31i_run", HERE / "ca31i" / "run.py")
assert _spec and _spec.loader
places = importlib.util.module_from_spec(_spec)
sys.modules["ca31i_run"] = places
_spec.loader.exec_module(places)
index, before, plans = places.index, places.before, places.plans
Block, Split, Query = plans.Block, plans.Split, plans.Query


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32i: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account of the format: a list of numbers, each with a point behind it

@dataclass(frozen=True)
class Shown(Block):
    terms: tuple[int, ...]                           # 0 and 1 are bits, 2 + x is the position x


type Plan = Shown | Split
type Route = tuple[tuple[str, int], ...]


@dataclass(frozen=True)
class Request:
    fuel: int
    given: tuple[tuple[str, int], ...]               # the newest first
    plan: Plan


@dataclass(frozen=True)
class Saved:
    version: int
    request: Request
    choices: Route
    row: tuple[int, ...]                             # the last bit first


def size(plan: Plan) -> int:
    return 1 if isinstance(plan, Block) else 1 + size(plan.left) + size(plan.right)


def bits(name: str) -> list[int]:
    return [len(name), *map(int, name)]


def plan_numbers(plan: Plan) -> list[int]:
    if isinstance(plan, Block):
        return [0, len(plan.keys), *(n for k in plan.keys for n in bits(k)), len(plan.guards), *(n for g in plan.guards for n in (int(g.differ), g.left, g.right)), len(plan.terms), *plan.terms]
    return [1, *bits(plan.key), *plan_numbers(plan.left), *plan_numbers(plan.right)]


def decided(route: Route) -> list[int]:
    return [len(route), *(n for name, bit in route for n in (*bits(name), bit))]


def text(s: Saved) -> str:
    numbers = [s.version, size(s.request.plan), *plan_numbers(s.request.plan), s.request.fuel, *decided(s.request.given), *decided(s.choices), len(s.row), *s.row]
    return "".join(f"{n}." for n in numbers)


def asking(r: Request) -> str:
    return text(Saved(1, r, (), ()))


class Malformed(Exception):
    pass


class Strict:
    """The other way. Every number is looked at once, and has to be possible where it stands."""

    def __init__(self, source: str):
        if not re.fullmatch(r"((0|[1-9]\d*)\.)*", source):
            raise Malformed
        self.numbers = [int(n) for n in source.split(".")[:-1]]
        self.at = 0

    def one(self, below: int | None = None) -> int:
        if self.at == len(self.numbers) or (below is not None and self.numbers[self.at] >= below):
            raise Malformed
        self.at += 1
        return self.numbers[self.at - 1]

    def many(self, read) -> tuple:
        found = []
        for _ in range(self.one()):                  # stops at the end of the text, however large the number is
            found.append(read())
        return tuple(found)

    def bit(self) -> int:
        return self.one(2)

    def name(self) -> str:
        return "".join(map(str, self.many(self.bit)))

    def pair(self) -> tuple[str, int]:
        return self.name(), self.bit()

    def plan(self) -> Plan:
        if self.one(2):
            return Split(self.name(), self.plan(), self.plan())
        keys = self.many(self.name)
        return Shown(keys, self.many(lambda: self.guard(len(keys))), self.many(lambda: self.one(2 + len(keys))))

    def guard(self, width: int):
        return index.Guard(bool(self.bit()), self.one(2 + width), self.one(2 + width))

    def saved(self) -> Saved:
        version, nodes, plan = self.one(), self.one(), self.plan()
        found = Saved(version, Request(self.one(), (), plan), (), ())
        found = replace(found, request=replace(found.request, given=self.many(self.pair)), choices=self.many(self.pair), row=self.many(self.bit))
        if nodes != size(plan) or self.at != len(self.numbers):
            raise Malformed
        return found


def read(source: str) -> Saved | None:
    try:
        return Strict(source).saved()
    except Malformed:
        return None


# ---------------------------------------------------------------------------------------------------------------------
# The account of the answers: every place of a request, in order

@dataclass(frozen=True)
class Place:
    choices: Route
    row: tuple[int, ...]
    answer: str
    behind: str                                      # c if a later block isn't paid, else e


def every_place(r: Request) -> list[Place]:
    here = [b for b in before.entered(r.plan, r.given) if b is not None]
    cut = [paid + index.price(known, block) > r.fuel for _, known, paid, block in here]
    found = []
    for n, (route, known, paid, block) in enumerate(here):
        for shown in [] if cut[n] else places.rows(route, known, paid, block):
            row = tuple(map(int, shown.split(":")[1]))
            answer = "".join(str(t if t < 2 else row[t - 2]) for t in block.terms) + "."
            found.append(Place(known[:paid][::-1], row[::-1], answer, "c" if any(cut[n + 1:]) else "e"))
    return found


def printed(all_places: list[Place], q: int, k: int) -> str:
    return f"{all_places[q].behind} {''.join(p.answer for p in all_places[q:q + k])}"


def expected(caller: Request, found: list[Place], source: str, k: int, careless: bool = False) -> str:
    """What `r` prints. `found` are the places of the caller's request."""
    s = read(source)
    if s is None:
        return "malformed"
    if not careless and s.version != 1:
        return "other version"
    if not careless and s.request.plan != caller.plan:
        return "other plan"
    if (s.request.fuel, s.request.given) != (caller.fuel, caller.given):
        return "other run"
    at = [q for q, p in enumerate(found) if (p.choices, p.row) == (s.choices, s.row)]
    return printed(found, at[0], k) if at else "no such place"


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca32i"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca32i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return plans.earlier.Program(root / "out" / "Main", root / "ca32i" / ".hpc")


def named(rng: random.Random, plan) -> Plan:
    """Names in binary, the lowest bit first. So 0 is the empty name, and one name may begin another."""
    if isinstance(plan, Split):
        return Split(index.index.bits_of(plan.key), named(rng, plan.left), named(rng, plan.right))
    return Shown(tuple(index.index.bits_of(k) for k in plan.keys), plan.guards, tuple(rng.randrange(2 + len(plan.keys)) for _ in range(rng.randrange(4))))


def altered(rng: random.Random, plan: Plan) -> Plan:
    """One block has one guard fewer or more, or shows one term fewer or more."""
    if isinstance(plan, Split):
        return replace(plan, left=altered(rng, plan.left)) if rng.random() < .5 else replace(plan, right=altered(rng, plan.right))
    if rng.random() < .5:
        return replace(plan, terms=plan.terms[1:] if plan.terms else (1,))
    return replace(plan, guards=plan.guards[1:] if plan.guards else (index.Guard(False, 1 + len(plan.keys), rng.randrange(2)),))


def small() -> Iterator[Request]:
    rng = random.Random(32)
    for q in before.small(random.Random(3232)):
        yield Request(q.fuel, tuple((index.index.bits_of(k), b) for k, b in q.given), named(rng, q.plan))


def number(n: int) -> str:
    return f"{n}."


def compared(program) -> list[str]:
    rng = random.Random(3233)
    every = program.path.parent / "all.tix"
    seen: Counter[str] = Counter()

    def same(requests: list[str], want: list[str]) -> list[str]:
        """Each call is one new process."""
        got = [line.strip() for line in program.ask(requests, every)]
        for request, w, g in zip(requests, want, got, strict=True):
            if g != w:
                fail(f"{request}: the program prints {g!r}; expected {w!r}")
        return got

    cases = []
    for r in small():
        found = every_place(r)
        cases.append((r, found, rng.randrange(len(found) + 1), rng.choice((1, 2, 1000))))
    wants = [text(Saved(1, r, found[q].choices, found[q].row)) if q < len(found) else "done" for r, found, q, _ in cases]
    stored = same([f"s {number(q)} {asking(r)}" for r, _, q, _ in cases], wants)
    going = [(*case, t) for case, t in zip(cases, stored) if t != "done"]
    seen["nothing left to store"] = len(cases) - len(going)
    want = [printed(found, q, k) for _, found, q, k, _ in going]
    same([f"r {number(k)} {asking(r)} {t}" for r, _, _, k, t in going], want)
    same([f"z {number(q)} {number(k)} {asking(r)}" for r, _, q, k, _ in going], want)
    same([f"d {t}" for *_, t in going], [t for *_, t in going])
    seen["a place behind a split"] = sum(bool(found[q].choices) for _, found, q, _, _ in going)
    seen["a place with a first decision"] = sum(bool(r.given) for r, *_ in going)
    seen["a block that is cut behind the place"] = sum(found[q].behind == "c" for _, found, q, _, _ in going)

    # Every change below is made to a text that another process wrote.
    changed: list[tuple[str, Request, list[Place], int, str, str]] = []
    for r, found, q, k, t in going:
        at, digit = rng.randrange(len(t)), rng.choice("0123456789.")
        s = read(t)
        assert s is not None
        other = rng.randrange(len(found))
        flipped = tuple(1 - b if x == 0 else b for x, b in enumerate(s.row))
        for what, new in (("cut off", t[:at]), ("one symbol changed", t[:at] + digit + t[at + 1:]), ("one symbol more", t[:at] + digit + t[at:]), ("something behind", t + digit),
                          ("the last bit of the row changed", text(replace(s, row=flipped))), ("the place of another answer", text(replace(s, choices=found[other].choices, row=found[other].row))),
                          ("another version", text(replace(s, version=2))), ("another fuel", text(replace(s, request=replace(r, fuel=r.fuel + 1))))):
            if new != t:
                changed.append((what, r, found, k, new, expected(r, found, new, k)))
        # The caller has another plan than the text.
        plan = altered(rng, r.plan)
        theirs = replace(r, plan=plan)
        changed.append(("another plan", theirs, their := every_place(theirs), 1000, t, expected(theirs, their, t, 1000)))
    same([f"r {number(k)} {asking(r)} {t}" for _, r, _, k, t, _ in changed], [w for *_, w in changed])
    ends: dict[str, Counter[str]] = {}
    for what, *_, w in changed:
        ends.setdefault(what, Counter())["accepted" if w[1] == " " else w] += 1
    if ends["another plan"].keys() != {"other plan"} or ends["cut off"].keys() != {"malformed"} or ends["something behind"].keys() != {"malformed"} or ends["the place of another answer"].keys() != {"accepted"}:
        fail(f"a change isn't noticed: {ends}")

    # Without the plan
    loose = [(r, found, t, expected(r, found, t, 1000, True)) for what, r, found, _, t, _ in changed if what == "another plan"]
    same([f"x {number(1000)} {asking(r)} {t}" for r, _, t, _ in loose], [w for *_, w in loose])
    first, wrong = 0, 0
    for (_, _, t, w), (_, found, q, _, _) in zip(loose, going, strict=True):
        mine = printed(found, q, 1000)
        if w[1] == " " and w != mine:
            wrong += 1
            first += w.split()[1].split(".")[0] == found[q].answer[:-1]
    seen["without the plan: accepted, and then other answers or another status"] = wrong
    seen["  and the first answer is the same"] = first
    if not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    malformed = [" ", "r", "s 1. 1.", "r 1. x y", "s 1 " + asking(cases[0][0]), "s 1. 2. " + asking(cases[0][0]), "q 1."]
    if refused := [line for line in program.ask(malformed, every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(cases)} requests. One process writes the text after some answers, equal to the account's text; a new process goes on from it, with the account's answers and status",
            *(f"  {what}: {n}" for what, n in seen.items()), f"changed texts: {len(changed)}, each judged by the account's own strict reader and list of places",
            *(f"  {what}: " + ", ".join(f"{end} {n}" for end, n in sorted(c.items())) for what, c in ends.items()), f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger plans, with 64 equal bits in front of each name

FUEL: Final = 1000


def name(k: int) -> str:
    return "0" * 64 + index.index.bits_of(k)


def free(first: int, count: int) -> Shown:
    return Shown(tuple(name(first + x) for x in range(count)), (), tuple(range(2, 2 + count)))


def chain(count: int, last: Shown) -> Plan:
    plan: Plan = last
    for x in reversed(range(count)):
        plan = Split(name(1000 + x), last, plan)
    return plan


def larger() -> Iterator[tuple[str, int, Request, list[Place]]]:
    given = tuple((name(k), 0) for k in range(1, 33))[::-1]
    for what, r in {"one block of 2 names": Request(FUEL, (), free(101, 2)), "one block of 8 names": Request(FUEL, (), free(101, 8)), "one block of 10 names": Request(FUEL, (), free(101, 10)), "one block of 14 names": Request(FUEL, (), free(101, 14)),
                    "32 decisions, one block of 8 names": Request(FUEL, given, free(101, 8)), "33 blocks of 2 names in a chain": Request(FUEL, (), chain(32, free(101, 2)))}.items():
        found = every_place(r)
        for q in (0, len(found) // 2, len(found) - 1):
            yield f"{what}, after {q} answers", q, r, found


ENGINES: Final = "rzsd"


def request(engine: str, q: int, r: Request, found: list[Place]) -> tuple[str, str]:
    """One answer is asked for. What it should print is behind it."""
    t = text(Saved(1, r, found[q].choices, found[q].row))
    match engine:
        case "r":
            return f"r {number(1)} {asking(r)} {t}", printed(found, q, 1)
        case "z":
            return f"z {number(q)} {number(1)} {asking(r)}", printed(found, q, 1)
        case "s":
            return f"s {number(q)} {asking(r)}", t
        case _:
            return f"d {t}", t


COUNTED: Final = (("CA15A.Solve", "store"), ("CA23G.Cursor", "next'45'in"), ("CA11C.Compressed", "put"), ("CA22B.Text", "read'45'digit"), ("CA22B.Text", "digits'45'by"), ("CA22B.Text", "same"))


def counted(program) -> list[str]:
    lines = ["what one request enters: solver starts (CA15A.Solve.store), steps to a next row (CA23G.Cursor.next-in), writes to an index (CA11C.Compressed.put), digits read, digits written, symbols compared (CA22B.Text)",
             "Engines: r one answer from a text, z one answer from the start, s the text of a place that was reached from the start, d a text read and written", "case, engine | symbols in the text | solver | rows | put | read | written | compared"]
    for what, q, r, found in larger():
        for engine in ENGINES:
            line, want = request(engine, q, r, found)
            answer, counts = program.work(line)
            if answer.strip() != want:
                fail(f"{what}, {engine}: {answer}; expected {want}")
            lines.append(f"{what}, {engine} | {len(request('d', q, r, found)[1])} | " + " | ".join(str(program.functions(counts, module)[f]) for module, f in COUNTED))
    return lines


def timed(program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*((what, engine, *request(engine, q, r, found)) for what, q, r, found in larger() for engine in ENGINES), ("nothing", "-", "", "")]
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
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw. Engines as in recorded.txt", "case, engine | time | allocated | live"]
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
