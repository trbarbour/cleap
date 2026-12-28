#!/usr/bin/env python3
"""Step CA32Q: one report, a hunt with an index and with a limit on its work, and settling from the same report. Compared with settling at
once, with CA31Q's client that keeps a list, and with the ordinary search. Compiled, compared with an account in Python, counted and
measured (doc/reports/REPORT-CA32Q.md). Run by hand; the study's check covers agda/clients/CA32Q and agda/test/refused/CA32Q only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32q/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32q/run.py record'                the same, but write agda/ca32q/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32q/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca32q/run.py table <raw.csv>                                            the summary, from the raw samples

The questions and the accounts of the searches are step CA31Q's, with one question more. The hunt is told here in its own way, and pays as
it goes: each probe goes from the start of the numbers with a table of bits, and what a lookup reads is worked out from the common
beginnings of the keys. How often a function was entered is GHC's own count (`-fhpc`), and the times are of a build without it. Needs `agda`
of the study's pin, works on a copy; run nothing else while it measures.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca32q" / "recorded.txt"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32q: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
indexed: Final = landed("ca32c")                         # what a path passes and what a lookup reads
before: Final = indexed.before                           # the questions and the cases
desk, base, wide, dependent, pruning = before.desk, before.base, before.wide, before.dependent, before.pruning
Ask, Limits, Key = before.Ask, before.Limits, before.Key


# ---------------------------------------------------------------------------------------------------------------------
# The account

earlier_guard: Final = base.bare_guard


def bare_guard(q: object) -> object:
    """One question more: two draws, each hidden behind a coin of its own"""
    if q.name != "n":
        return earlier_guard(q)
    Choice, Numeral = pruning.Choice, pruning.Numeral
    first, second = (False, False), (False, False, True, True, True)
    y, w = (Choice((*key, *more), dependent.up_to(key, Numeral(bound)), Numeral(0)) for key, more, bound in ((first, (True,), q.b), (second, (True,), q.c)))
    return pruning.Guard(pruning.Plus(pruning.Var(0), pruning.Var(1)), q.t, (y, w), (y, w))


base.bare_guard = bare_guard                             # so the landed accounts know it
NAMES: Final = {**before.NAMES, "n": "two-hidden, a path that departs twice"}


@dataclass(frozen=True)
class Hunt:
    says: str                                            # p a path, n none, s stopped
    probes: int
    left: int                                            # of the credit
    steps: int                                           # choices that were passed
    looks: int                                           # calls to look a bit up
    failed: int                                          # probes that found nothing


class Spent(Exception):
    pass


@cache
def hunt(query: object, path: str, probes: int, credit: int) -> Hunt:
    s = base.seen(query)
    guide = desk.paths.bits_of(query, path)
    line: list[tuple[dict[Key, bool], int, int]] = [({}, len(s.of_sum), 0)]
    left, steps, looks = credit, 0, 0

    def pay(price: int) -> None:
        nonlocal left
        if price > left:
            raise Spent
        left -= price
    try:
        for used in range(probes + 1):
            if not line:
                return Hunt("n", used, left, steps, looks, used)
            if used == probes:
                break
            bits, due, above = line.pop(0)
            while due:
                met, key = indexed.passed(s.guard, bits)
                decided = list(bits)
                for k in met[above:] + ([key] if key is not None else []):
                    pay(1)
                    steps += 1
                    calls = indexed.find_calls(k, decided)      # one more than the bits that are read
                    looks += min(calls, left + 1)
                    pay(calls - 1)
                if key is None:
                    break
                above, due = len(met) + 1, due - 1
                pay(2 * len(key))
                bit = guide.get(key, True)
                line.append(({**bits, key: not bit}, due, above))
                bits = {**bits, key: bit}
            else:
                return Hunt("p", used + 1, left, steps, looks, used)
    except Spent:
        return Hunt("s", 0, 0, steps, looks, used)
    return Hunt("s", 0, left, steps, looks, probes)


@dataclass(frozen=True)
class Caps(Limits):
    """The second number is the credit, for the ways q and m."""


def printed(a: Ask, limits: Limits, way: str) -> str:
    if way in "jtq":
        return "".join(desk.truth(a))
    if way == "m":
        h = hunt(a.query, a.path, limits.probes, limits.few)
        return f"s {h.left}" if h.says == "s" else f"{h.says} {h.probes} {h.left}"
    return before.printed(a, limits, way)


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

MANY: Final = 10**9
CLIENTS: Final = (Caps(0, MANY), Caps(1, MANY), Caps(5, MANY), Caps(1000, 0), Caps(1000, 40), Caps(1000, 150), Caps(1000, MANY))
HUNTS: Final = tuple(Caps(n, c) for n in (0, 1, 2, 3, 5, 9, 1000) for c in (0, 1, 7, 20, 40, 75, 150, 400, MANY))
SMALL: Final = (*before.SMALL, *(("n", t, b, c) for b, c in ((1, 1), (2, 1)) for t in range(3)))


def questions() -> Iterator[tuple[str, int, int, int]]:
    yield from before.questions()
    yield from (("n", t, b, c) for b, c in before.product(range(3), range(3)) for t in range(b + c + 2))


def asked() -> Iterator[tuple[Ask, Limits, str]]:
    for q in questions():
        keys = desk.keys_of(*q)
        for path in desk.named_paths(keys):
            yield from ((Ask(*q, 0, 0, "", path), limits, "m") for limits in HUNTS)
        yield from ((Ask(*q, k, fuel, "", path), limits, "q") for k in desk.BUDGETS for fuel in range(keys + 2) for path in ("", "1"[:keys]) for limits in CLIENTS)
    for q in SMALL:
        keys = desk.keys_of(*q)
        for digits in ("".join(d) for d in before.product("012", repeat=keys) if any(x != "0" for x in d)):
            yield from ((Ask(*q, 0, 0, digits), limits, "m") for limits in HUNTS[::4])
            yield from ((Ask(*q, 2, fuel, digits), limits, "q") for fuel in range(min(keys, 4) + 1) for limits in CLIENTS[2::2])


def compared(program: object) -> Iterator[str]:
    asks = list(asked())

    def part(n: int) -> list[str]:
        mine = asks[n::desk.PARTS]
        got = program.ask([limits.text(a, way) for a, limits, way in mine], program.path.parent / f"part-{n}.tix")
        return [f"{limits.text(a, way)}: {line!r}, expected {printed(a, limits, way)!r}" for (a, limits, way), line in zip(mine, got, strict=True) if line != printed(a, limits, way)]
    with ThreadPoolExecutor(4) as pool:
        bad = [line for some in pool.map(part, range(desk.PARTS)) for line in some]
    if bad:
        fail(f"{len(bad)} replies differ, the first for {bad[0]}")
    malformed = [line[0] + "q" + line[2:] if line[1:2] == "s" else line for line in before.MALFORMED]
    if answered := [line for line in program.ask(malformed, program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    alone = [(limits, hunt(a.query, a.path, limits.probes, limits.few)) for a, limits, way in asks if way == "m"]
    for limits, h in alone:
        if h.steps > limits.few:
            fail(f"{h} passes more than the credit {limits}")
    yield f"compared: {len(asks)} requests, {len(alone)} of them hunts alone, {sum(not a.fresh for a, *_ in asks)} after decisions; {len(malformed)} malformed requests refused"
    yield f"of the hunts, with a path {sum(h.says == 'p' for _, h in alone)}, without one {sum(h.says == 'n' for _, h in alone)}, stopped for want of probes {sum(h.says == 's' and h.failed == limits.probes for limits, h in alone)}, for want of credit {sum(h.says == 's' and h.failed < limits.probes for limits, h in alone)}"
    yield "question | arguments | a path, with the most probes and the most credit it takes | none, the same"
    rows: dict[str, list[Hunt]] = {}
    for q in questions():
        rows.setdefault(q[0], []).append(hunt(Ask(*q, 0, 0).query, "", MANY, MANY))
    for name, hunts in rows.items():
        cells = [f"{len(some)}: {max((h.probes for h in some), default=0)}, {max((MANY - h.left for h in some), default=0)}" for some in ([h for h in hunts if h.says == says] for says in "pn")]
        yield f"{NAMES[name]} | {len(hunts)} | " + " | ".join(cells)


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {**before.CASES, "two-hidden, cut": Ask("n", 999, 40, 40, 8, 40), "two-hidden, long, cut": Ask("n", 999, 120, 120, 8, 120)}
SHOWN: Final = {"at once": ("j", Limits(0, 0)), "2 probes with a list": ("j", Limits(2, 0)), "2 probes": ("q", Caps(2, MANY)), "128 probes": ("q", Caps(128, MANY)),
                "credit 1,000": ("q", Caps(MANY, 1000)), "credit 20,000": ("q", Caps(MANY, 20_000)), "credit 200,000": ("q", Caps(MANY, 200_000)), "ordinary": ("o", Limits(0, 0))}
COUNTED: Final = {"nodes": ("CA22O.Search", "walk"), "hunt": ("CA32Q.Metered", "chosen"), "looks": ("CA32Q.Metered", "look'45'with"), "ordinary": ("Kics.Runtime", "search"), "same": ("Kics.Runtime", "sameID")}


def counted(program: object) -> Iterator[str]:
    jobs = [(case, col) for case in CASES for col in SHOWN]

    def one(job: tuple[str, str]) -> dict[str, int]:
        a, (way, limits) = CASES[job[0]], SHOWN[job[1]]
        file = program.path.parent / f"{list(CASES).index(job[0])}-{list(SHOWN).index(job[1])}.tix"
        if (got := program.ask([limits.text(a, way)], file)[0]) != printed(a, limits, way):
            fail(f"{limits.text(a, way)}: the program prints {got[:200]!r}; expected {printed(a, limits, way)[:200]!r}")
        counts = file.read_text()
        file.unlink()
        return {what: wide.entered(program, counts, *place) for what, place in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "choices that the hunt with a credit passes / its calls to look a bit up / calls of the ordinary search / calls of sameID, in all parts of the program"
    yield "case | the search; its first reply; the whole hunt: what it says, probes, credit | " + " | ".join(SHOWN)
    for case, a in CASES.items():
        first, whole = base.pruned(a.query, a.budget, a.fuel), base.reference(a.query, a.fuel)
        unknown, at_once, free = first.status == "u", done[case, "at once"], hunt(a.query, a.path, 100_000, MANY)
        for col, (way, limits) in SHOWN.items():
            if way == "q":
                work, h = done[case, col], hunt(a.query, a.path, limits.probes, limits.few)
                hunted = (h.steps, h.looks) if unknown else (0, 0)
                if (work["hunt"], work["looks"]) != hunted or work["nodes"] != at_once["nodes"] or work["ordinary"] != (0 if h.says == "p" else at_once["ordinary"]):
                    fail(f"{case}, {col}: counted {work}, but the account has {h}, {first}, {whole}")
        yield (f"{case} | {whole.status}, {whole.found.count('(')} answers; {'u' if unknown else 'known'}; {free.says} {free.probes}, {MANY - free.left} | "
               + " | ".join(" / ".join(str(n) for what, n in done[case, col].items() if what != "nodes") for col in SHOWN))


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED: Final = [("startup", ""), *((case, way) for case in CASES for way in SHOWN)]


def job_of(job: tuple[str, str]) -> tuple[str, str]:
    """What is asked, and what must be printed"""
    a, (way, limits) = (CASES[job[0]], SHOWN[job[1]]) if job[1] else (Ask("x", 0, 0, 0, 0, 0), ("o", Limits(0, 0)))
    return limits.text(a, way), printed(a, limits, way) + "\n"


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {job: job_of(job) for job in TIMED}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for job in TIMED if turn % 2 else reversed(TIMED):
                sample = wide.timing.run(program, wanted[job][0])
                if sample is None or sample.output != wanted[job][1]:
                    fail(f"{job}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow([turn, *job, f"{sample.elapsed:.5f}", f"{sample.cpu:.5f}", f"{sample.allocated:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["way"]), []).append(row)

    def cell(rows: list[dict[str, str]]) -> str:
        times = [1000 * float(row["elapsed s"]) for row in rows]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}"
    print(f"ms for a process, the start included: median (range); allocated MB\nstartup: {cell(timed['startup', ''])}\ncase | " + " | ".join(SHOWN))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell(timed[case, way]) for way in SHOWN))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca32q"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca32q", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        fail("the driver is not compiled")
    return root / "out" / "Main"


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name), "-rtsopts"), int(number), Path(file).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca32q" / ".hpc")
                report = "\n".join([*counted(program), "", *compared(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
