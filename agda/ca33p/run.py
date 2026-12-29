#!/usr/bin/env python3
"""Step CA33P: a test set for CA32Q's client that was fixed before tuning, and one rule for the credit, compared with fixed credits, with the
installed client and with the ordinary search. Compiled, compared with an account in Python, counted and measured
(doc/reports/REPORT-CA33P.md). Run by hand; the study's check covers agda/clients/CA33P and agda/test/refused/CA33P only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33p/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33p/run.py record'                the same, but write agda/ca33p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33p/run.py measure 7 <raw.csv>'   the held-out part: a warm-up and 7 rounds
    python3 agda/ca33p/run.py table <raw.csv>                                            the summary, from the raw samples

The test set is agda/ca33p/cases.txt, by cases.py. The accounts of the searches and of the hunt are step CA32Q's. How often a function was
entered is GHC's own count (`-fhpc`), and the times are of a build without it. Needs `agda` of the study's pin, works on a copy; run
nothing else while it measures.
"""
import csv
import math
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import cases                                             # noqa: E402  the test set, and one question more
from cases import Case, HERE, capped                     # noqa: E402

desk, base, wide = capped.desk, capped.base, capped.wide
Ask, Limits, Hunt, MANY = capped.Ask, capped.Limits, capped.Hunt, capped.MANY
RECORDED: Final = HERE / "ca33p" / "recorded.txt"
ROUNDS: Final = 4                                        # the rule: clients/CA33P/Rule.agda


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33p: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

def one_round(a: Ask) -> int:
    return sum(1 + 3 * len(key) for key in base.seen(a.query).of_sum)


def ruled_hunt(a: Ask, rounds: int) -> Hunt:
    credit = rounds * one_round(a)
    return capped.hunt(a.query, a.path, credit, credit)


def printed(a: Ask, limits: Limits, way: str) -> str:
    """For the ways u, U and y the second number is the number of rounds."""
    match way:
        case "u":
            return "".join(desk.truth(a))
        case "x" | "y" | "z":
            found = desk.truth(a)[1]
            return found[:found.index(")") + 1].strip() if found else "none"
        case "K":
            return str(one_round(a))
        case "R":
            return str(base.pruned(a.query, a.budget, a.fuel).found.count("("))
        case "U":
            h = ruled_hunt(a, limits.few)
            return f"{h.says} {h.left}"
    return capped.printed(a, limits, way)


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

WAYS: Final = (*(("u", n) for n in (0, 1, ROUNDS, 99)), *(("U", n) for n in (0, 1, 2, ROUNDS, 9)), *((way, ROUNDS) for way in "yzxKR"))


def questions() -> Iterator[tuple[str, int, int, int]]:
    yield from capped.questions()
    yield from (("h", t, b, c) for b, c in product(range(2), range(2)) for t in range(b + c + 2))


def asked() -> Iterator[tuple[Ask, Limits, str]]:
    for q in questions():
        keys = desk.keys_of(*q)
        for k in desk.BUDGETS:
            for fuel in range(keys + 2):
                for path in ("", "1"[:keys]):
                    yield from ((Ask(*q, k, fuel, "", path), Limits(0, n), way) for way, n in WAYS)
    for q in capped.SMALL:
        keys = desk.keys_of(*q)
        for digits in ("".join(d) for d in product("012", repeat=keys) if any(x != "0" for x in d)):
            yield from ((Ask(*q, 2, fuel, digits), Limits(0, n), way) for fuel in range(min(keys, 4) + 1) for way, n in WAYS[1:9:2])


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
    malformed = [line[0] + "u" + line[2:] if line[1:2] == "s" else line for line in capped.before.MALFORMED if line[1:2] != "y" and line[:1] != "y"]
    malformed += ["yu/ 9 1 1 1 1 1 1", "cv/ 9 1 1 1 1 1 1"]
    if answered := [line for line in program.ask(malformed, program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    hunts = [ruled_hunt(a, limits.few) for a, limits, way in asks if way == "U"]
    yield (f"compared: {len(asks)} requests, {sum(way == 'u' for *_, way in asks)} of them this step's client, {len(hunts)} its hunt alone, "
           f"{sum(not a.fresh for a, *_ in asks)} after decisions; {len(malformed)} malformed requests refused")
    yield f"of the hunts, with a path {sum(h.says == 'p' for h in hunts)}, without one {sum(h.says == 'n' for h in hunts)}, stopped {sum(h.says == 's' for h in hunts)}"
    yield "question | arguments | with a path, and four rounds find it | without a path, and four rounds show it"
    rows: dict[str, list[tuple[Hunt, Hunt]]] = {}
    for q in questions():
        a = Ask(*q, 0, 0)
        rows.setdefault(q[0], []).append((capped.hunt(a.query, "", MANY, MANY), ruled_hunt(a, ROUNDS)))
    for name, some in rows.items():
        cells = [f"{sum(h.says == says for h, _ in some)}, {sum(r.says == says for _, r in some)}" for says in "pn"]
        yield f"{ {**capped.NAMES, 'h': 'three-hidden'}[name]} | {len(some)} | " + " | ".join(cells)


# ---------------------------------------------------------------------------------------------------------------------
# What is computed, for the whole test set

CLIENTS: Final = {"credit 0": ("q", Limits(MANY, 0)), "credit 1,000": ("q", Limits(MANY, 1000)), "credit 200,000": ("q", Limits(MANY, 200_000)),
                  "the rule": ("u", Limits(0, ROUNDS)), "ordinary": ("o", Limits(0, 0)), "installed": ("c", Limits(0, 0))}
PARTS: Final = {"keys": ("K", Limits(0, ROUNDS)), "keys, report": ("R", Limits(0, ROUNDS)), "keys, hunt": ("U", Limits(0, ROUNDS)),
                "first, the rule": ("y", Limits(0, ROUNDS)), "first, ordinary": ("z", Limits(0, ROUNDS)), "first, installed": ("x", Limits(0, ROUNDS))}
SHOWN: Final = {**CLIENTS, **PARTS}
COUNTED: Final = {"nodes": ("CA22O.Search", "walk"), "hunt": ("CA32Q.Metered", "chosen"), "looks": ("CA32Q.Metered", "look'45'with"), "grows": ("CA19G.Index", "insert"),
                  "ordinary": ("Kics.Runtime", "search"), "same": ("Kics.Runtime", "sameID")}


def counted(program: object) -> Iterator[str]:
    test, columns = cases.frozen(), list(CLIENTS)[:4]
    jobs = [(n, col) for n in range(len(test)) for col in columns]

    def one(job: tuple[int, str]) -> dict[str, int]:
        a, (way, limits) = test[job[0]].ask, CLIENTS[job[1]]
        file = program.path.parent / f"{job[0]}-{columns.index(job[1])}.tix"
        if (got := program.ask([limits.text(a, way)], file)[0]) != printed(a, limits, way):
            fail(f"{limits.text(a, way)}: the program prints {got[:200]!r}; expected {printed(a, limits, way)[:200]!r}")
        counts = file.read_text()
        file.unlink()
        return {what: wide.entered(program, counts, *place) for what, place in COUNTED.items()}
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(one, jobs), strict=True))
    yield "choices that the hunt passes / its calls to look a bit up / calls to add to an index, the solver's included / calls of the ordinary search / calls of sameID"
    yield "part | family | question | status, answers; the first reply | one round | what the rule's hunt says, probes, credit spent | " + " | ".join(columns)
    for n, case in enumerate(test):
        a = case.ask
        first, whole = base.pruned(a.query, a.budget, a.fuel), base.reference(a.query, a.fuel)
        at_once, ruled = done[n, "credit 0"], ruled_hunt(a, ROUNDS)
        for col in columns:
            _, limits = CLIENTS[col]
            h, work = ruled if col == "the rule" else capped.hunt(a.query, a.path, limits.probes, limits.few), done[n, col]
            hunted = (h.steps, h.looks) if first.status == "u" else (0, 0)
            if (work["hunt"], work["looks"]) != hunted or work["nodes"] != at_once["nodes"] or work["ordinary"] != (0 if h.says == "p" and first.status == "u" else at_once["ordinary"]):
                fail(f"{case}, {col}: counted {work}, but the account has {h}, {first.status}")
        yield (f"{case} | {whole.status}, {whole.found.count('(')}; {'u' if first.status == 'u' else 'known'} | {one_round(a)} | {ruled.says} {ruled.probes}, {ROUNDS * one_round(a) - ruled.left} | "
               + " | ".join(" / ".join(str(k) for what, k in done[n, col].items() if what != "nodes") for col in columns))


# ---------------------------------------------------------------------------------------------------------------------
# Times, for the part that is held out

HELD: Final = {case.ask.text(""): case for case in cases.frozen() if case.part == "held out"}
TIMED: Final = [("startup", ""), *((case, way) for case in HELD for way in SHOWN)]


def job_of(job: tuple[str, str]) -> tuple[str, str]:
    """What is asked, and what must be printed"""
    if not job[1]:
        a = Ask("x", 0, 0, 0, 0, 0)
        return Limits(0, 0).text(a, "o"), printed(a, Limits(0, 0), "o") + "\n"
    a, (way, limits) = HELD[job[0]].ask, SHOWN[job[1]]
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
    ms = {job: [1000 * float(row["elapsed s"]) for row in rows] for job, rows in timed.items()}
    mid = {job: statistics.median(times) for job, times in ms.items()}

    def cell(job: tuple[str, str]) -> str:
        return f"{mid[job]:.1f} ({min(ms[job]):.1f} to {max(ms[job]):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[job]):.1f}"

    def mean(ratios: list[float]) -> str:
        return f"{math.exp(statistics.mean(map(math.log, ratios))):.2f}"
    families = list(dict.fromkeys(case.family for case in HELD.values()))
    clients = list(CLIENTS)
    print("\nthe client's time divided by that with credit 0, geometric means\nfamily | " + " | ".join(clients))
    for family in families:
        print(f"{family} | " + " | ".join(mean([mid[q, way] / mid[q, "credit 0"] for q, case in HELD.items() if case.family == family]) for way in clients))
    print("all | " + " | ".join(mean([mid[q, way] / mid[q, "credit 0"] for q in HELD]) for way in clients))
    print("largest ratio | " + " | ".join(f"{max(mid[q, way] / mid[q, 'credit 0'] for q in HELD):.2f}" for way in clients))
    print("most ms lost, won | " + " | ".join(f"{max(mid[q, way] - mid[q, 'credit 0'] for q in HELD):.1f}, {max(mid[q, 'credit 0'] - mid[q, way] for q in HELD):.1f}" for way in clients))
    print("sum of the medians, ms | " + " | ".join(f"{sum(mid[q, way] for q in HELD):.0f}" for way in clients))
    print("\nclearly faster or slower than with credit 0: every sample of one is below every sample of the other")
    for way in clients[1:]:
        faster, slower = (sum(max(ms[q, x]) < min(ms[q, y]) for q in HELD) for x, y in ((way, "credit 0"), ("credit 0", way)))
        print(f"{way} | faster {faster}, slower {slower}, neither {len(HELD) - faster - slower}")
    print(f"\nms for a process, the start included: median (range); allocated MB\nstartup: {cell(('startup', ''))}\nfamily | question | " + " | ".join(SHOWN))
    for q, case in HELD.items():
        print(f"{case.family} | {q} | " + " | ".join(cell((q, way)) for way in SHOWN))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca33p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca33p", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca33p" / ".hpc")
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
