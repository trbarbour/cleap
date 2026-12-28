#!/usr/bin/env python3
"""Step CA32C: CA31C's hunt with an index of the decided keys instead of a list. The two hunts alone, and the hunt with no probe. Compiled,
compared with an account in Python, counted and measured (doc/reports/REPORT-CA32C.md). Run by hand; the study's check covers
agda/clients/CA32C and agda/test/refused/CA32C only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32c/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32c/run.py record'                the same, but write agda/ca32c/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32c/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca32c/run.py table <raw.csv>                                            the summary, from the raw samples

The questions are step CA31C's. The hunt is told here in its own way: each probe goes from the start of the numbers with a table of bits, and
what a lookup costs is worked out from the common beginnings of the keys. How often a function was entered is GHC's own count (`-fhpc`), and
the times are of a build without it. Needs `agda` of the study's pin, works on a copy; run nothing else while it measures.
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
RECORDED: Final = HERE / "ca32c" / "recorded.txt"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32c: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
before: Final = landed("ca31c")                          # the questions, the hunt and the cases
desk, base, wide, dependent, pruning = before.desk, before.base, before.wide, before.dependent, before.pruning
Ask, Limits, Key = before.Ask, before.Limits, before.Key


# ---------------------------------------------------------------------------------------------------------------------
# The account

def shared(i: Key, j: Key) -> int:
    n = 0
    while n < min(len(i), len(j)) and i[n] == j[n]:
        n += 1
    return n


def list_calls(i: Key, decided: list[Key]) -> int:
    """Calls of `sameID`: one more than the bits that both keys begin with, for each key until the same one"""
    calls = 0
    for j in decided:
        calls += shared(i, j) + 1
        if i == j:
            break
    return calls


def find_calls(i: Key, decided: list[Key]) -> int:
    """Calls of `find`: down as far as some key goes along, and one more to see that there is nothing, or the end of the key"""
    if not decided:
        return 1
    deep = max(shared(i, j) for j in decided)
    return deep + (1 if deep == len(i) else 2)


def passed(guard: object, bits: dict[Key, bool]) -> tuple[list[Key], Key | None]:
    """The keys with a bit that this path passes, with repetitions, and the first one without a bit, if the path comes to one"""
    met: list[Key] = []
    for a in (guard.env[i] for i in pruning.items(guard.total) if i is not None):
        while not isinstance(a, pruning.Numeral):
            match a:
                case pruning.More(_, of):
                    a = of
                case pruning.Choice(k, off, on):
                    if k not in bits:
                        return met, k
                    met.append(k)
                    a = on if bits[k] else off
                case _:
                    return met, None
    return met, None


@dataclass(frozen=True)
class Hunt:
    says: str                                            # p a path, n none, s stopped
    probes: int
    steps: int                                           # choices that were passed
    in_list: int                                         # calls of `sameID` for the lookups
    in_index: int                                        # calls of `find` for the same lookups
    written: int                                         # calls of `insert`, if every index was made completely
    path: tuple[tuple[Key, bool], ...]


@cache
def hunt(query: object, guide_path: str, start: str, probes: int) -> Hunt:
    s = base.seen(query)
    guide, early = desk.paths.bits_of(query, guide_path), desk.paths.bits_of(query, start)
    due = len(set(s.of_sum) - set(early))
    # A part of the line: its bits in the order of the list, how many keys are open, and the choices above it
    line: list[tuple[dict[Key, bool], int, int]] = [(dict(reversed(early.items())), due, 0)]
    steps = in_list = in_index = written = 0

    def reply(says: str, used: int, bits: dict[Key, bool]) -> Hunt:
        return Hunt(says, used, steps, in_list, in_index, written, tuple(bits.items()))
    for used in range(probes + 1):
        if not line:
            return reply("n", used, {})
        if used == probes:
            break
        bits, left, above = line.pop(0)
        while left:
            met, key = passed(s.guard, bits)
            decided = list(reversed(bits))               # the newest first
            for k in met[above:] + ([key] if key is not None else []):
                steps += 1
                in_list += list_calls(k, decided)
                in_index += find_calls(k, decided)
            if key is None:
                break
            above = len(met) + 1
            left -= 1
            written += 2 * (len(key) + 1)
            bit = guide.get(key, True)
            line.append(({**bits, key: not bit}, left, above))
            bits = {**bits, key: bit}
        else:
            return reply("p", used + 1, bits)
    return reply("s", probes, {})


WAYS: Final = {"x": (False, True), "Z": (False, False), "y": (True, True), "z": (True, False)}       # are the decisions there from the start; the index


def account(a: Ask, probes: int, way: str) -> Hunt:
    if WAYS[way][0]:
        return hunt(base.Query(a.name, a.t, 0, a.b, a.c, ""), a.path, a.preset, probes)
    return hunt(a.query, a.path, "", probes)


def printed(a: Ask, limits: Limits, way: str) -> str:
    if way not in WAYS:
        return before.printed(a, limits, way)
    h = account(a, limits.probes, way)
    if h.says == "s":
        return "s"
    if h.says == "n":
        return f"n {h.probes}"
    bits = dict(h.path)
    digits = "".join("2" if bits.get(k, True) else "1" for k in dependent.lists(base.bare_guard(a.query))[0])
    return f"p {h.probes} {digits}"


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

PROBES: Final = (0, 1, 2, 3, 4, 6, 9, 1000)


def asked() -> Iterator[tuple[Ask, Limits, str]]:
    for q in before.questions():
        for path in desk.named_paths(desk.keys_of(*q)):
            yield from ((Ask(*q, 0, 0, "", path), Limits(n, 0), way) for n in PROBES for way in "xZ")
    for q in before.SMALL:
        keys = desk.keys_of(*q)
        for digits in ("".join(d) for d in before.product("012", repeat=keys) if any(x != "0" for x in d)):
            yield from ((Ask(*q, 0, 0, digits, path), Limits(n, 0), way) for path in ("", "1"[:keys]) for n in PROBES for way in WAYS)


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
    ways = {"s": "x", "y": "v"}                          # y is a way here, and v is none
    malformed = [line[0] + ways.get(line[1:2], line[1:2]) + line[2:] for line in before.MALFORMED]
    if answered := [line for line in program.ask(malformed, program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    said = Counter(account(a, limits.probes, way).says for a, limits, way in asks)
    # The landed account knows the hunt without decisions from the start. It must agree too.
    for a, limits, way in asks:
        if way == "x":
            h, old = account(a, limits.probes, way), before.hunt(a.query, a.path, limits.probes, 0)
            if (h.says, h.probes, h.steps) != (old.says, old.probes, old.steps):
                fail(f"{limits.text(a, way)}: {h}, but CA31C's account has {old}")
    yield (f"compared: {len(asks)} hunts, {sum(not a.fresh for a, *_ in asks)} after decisions, {sum(WAYS[way][0] for *_, way in asks)} of these with the decisions there from the start; "
           f"{len(malformed)} malformed requests refused")
    yield f"a path {said['p']}, none {said['n']}, stopped {said['s']}"
    more = [account(a, limits.probes, way) for a, limits, way in asks if way == "x"]
    yield f"with an index, of {sum(h.steps > 0 for h in more)} hunts that pass a choice: fewer calls to look up than with a list {sum(h.in_index < h.in_list for h in more)}, as many {sum(h.in_index == h.in_list > 0 for h in more)}, more {sum(h.in_index > h.in_list for h in more)}"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "long, 1 probe loses": (Ask("b", 999, 1, 150, 8, 100), 1),
    "long, 2 probes find a path": (Ask("b", 999, 1, 150, 8, 100), 2),
    "twice as long, 1 probe loses": (Ask("b", 999, 1, 300, 8, 100), 1),
    "half as long, 1 probe loses": (Ask("b", 999, 1, 75, 8, 100), 1),
    "computed, up to 120, 1 probe": (Ask("d", 999, 120, 0, 8, 60), 1),
    "no path, 2 probes": (Ask("b", 999, 2, 60, 8, 40), 2),
    "no path, 128 probes": (Ask("b", 999, 2, 60, 8, 40), 128),
    "short, no path, 2 probes": (Ask("b", 999, 20, 10, 8, 32), 2),
    "short, no path, 128 probes": (Ask("b", 999, 20, 10, 8, 32), 128),
    "both-after, 2 probes": (Ask("p", 99, 40, 40, 8, 30), 2),
    "very short, 9 probes": (Ask("b", 99, 1, 4, 8, 5), 9)}
SHOWN: Final = {"list": "Z", "index": "x"}
COUNTED: Final = {"in a list": ("CA31C.Hunt", "chosen"), "by index": ("CA32C.Indexed", "chosen"), "same": ("Kics.Runtime", "sameID"), "find": ("CA19G.Index", "find"), "insert": ("CA19G.Index", "insert")}


def counted(program: object) -> Iterator[str]:
    jobs = [(case, col) for case in CASES for col in SHOWN]

    def one(job: tuple[str, str]) -> dict[str, int]:
        (a, probes), way = CASES[job[0]], SHOWN[job[1]]
        limits = Limits(probes, 0)
        file = program.path.parent / f"{list(CASES).index(job[0])}-{way}.tix"
        if (got := program.ask([limits.text(a, way)], file)[0]) != printed(a, limits, way):
            fail(f"{limits.text(a, way)}: the program prints {got[:200]!r}; expected {printed(a, limits, way)[:200]!r}")
        counts = file.read_text()
        file.unlink()
        return {what: wide.entered(program, counts, *place) for what, place in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "Both hunts make the same list of keys, which looks keys up too. So what a lookup takes is the difference between the two programs."
    yield "case | says; choices passed | list: calls of sameID | index: calls of find; of insert, and if every index was made completely"
    for case, (a, probes) in CASES.items():
        h, old, new = account(a, probes, "x"), done[case, "list"], done[case, "index"]
        # A path that is printed is looked at once more, key by key.
        keys = [k for k in dependent.lists(base.bare_guard(a.query))[0]] if h.says == "p" else []
        decided = [k for k, _ in reversed(h.path)]
        same = old["same"] - new["same"] - sum(list_calls(k, decided) for k in keys)
        find = new["find"] - old["find"] - sum(find_calls(k, decided) for k in keys)
        insert = new["insert"] - old["insert"]
        if (old["in a list"], old["by index"], new["in a list"], new["by index"]) != (h.steps, 0, 0, h.steps) or same != h.in_list or find != h.in_index or not 0 <= insert <= h.written:
            fail(f"{case}: counted {old} and {new}, but the account has {h.steps}, {h.in_list}, {h.in_index}, {h.written}")
        yield f"{case} | {h.says}; {h.steps} | {same} | {find}; {insert}, {h.written}"


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED_WAYS: Final = (*SHOWN, "no probe")
TIMED: Final = [("startup", ""), *((case, way) for case in CASES for way in TIMED_WAYS)]


def job_of(job: tuple[str, str]) -> tuple[str, str]:
    """What is asked, and what must be printed"""
    if not job[1]:
        a, limits, way = Ask("x", 0, 0, 0, 0, 0), Limits(0, 0), "o"
    else:
        a, probes = CASES[job[0]]
        limits, way = Limits(probes if job[1] in SHOWN else 0, 0), SHOWN.get(job[1], "x")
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
    print(f"ms for a process, the start included: median (range); allocated MB\nstartup: {cell(timed['startup', ''])}\ncase | " + " | ".join(TIMED_WAYS))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell(timed[case, way]) for way in TIMED_WAYS))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca32c"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca32c", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca32c" / ".hpc")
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
