#!/usr/bin/env python3
"""Step CA10F: the shared workload compiled, compared with an independent account of its answers, and measured
(doc/reports/REPORT-CA10F.md). Run by hand; the study's check covers agda/clients/CA10F and agda/test/refused/CA10F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca10f/run.py check'
    nix-shell agda/toolchain.nix --run 'python3 agda/ca10f/run.py measure [samples]'
    nix-shell agda/toolchain.nix --run 'python3 agda/ca10f/run.py fault'     a fault inside the generator
    nix-shell agda/toolchain.nix --run 'python3 agda/ca10f/run.py roots'     what the proofs import, and in which mode

Needs `agda` of the study's pin on the PATH, and works on a copy. `measure` checks first: every request that it times has
its order, status and multiplicities compared before any clock starts. Run nothing else on the machine meanwhile.
"""
import os
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
TIME_LIMIT: Final = 60.0           # seconds for one run; a run that reaches it is reported as censored
MEMORY_LIMIT: Final = "4g"         # heap of one run

Member = Literal["t", "f", "s", "m", "i", "u"]
Answer = tuple[int, ...]
NAMES: Final[dict[Member, str]] = {
    "t": "full pair", "f": "lazy first", "s": "lazy second", "m": "mapped first", "i": "independent", "u": "up-to"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca10f: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The independent account. Answers are found by filtering a grid with the inequalities, and not by drawing. An answer's
# price is the number of open choices before it: a draw from m costs m - x + 1 for x > 0, and m for 0, since the last
# choice decides both 1 and 0. A budget returns the answers that it can pay for. It has nothing in common with
# CA10F.Closed, which says how the search walks.

def price(m: int, x: int) -> int:
    return m if x == 0 else m - x + 1


def priced(member: Member, n: int) -> list[tuple[Answer, int]]:
    """Every answer with its price, in the order in which the search returns them."""
    down = range(n, -1, -1)
    grid = [(x, y) for x in down for y in down if y <= x]
    pairs: list[tuple[Answer, int]] = [((x, y), price(n, x) + price(x, y)) for x, y in grid]
    match member:
        case "t":
            return pairs
        case "f" | "u":
            return [((x,), price(n, x)) for x in down]
        case "s":
            return [((answer[1],), cost) for answer, cost in pairs]
        case "m":
            return [((answer[0],), cost) for answer, cost in pairs]
        case "i":
            return [((x, y), price(n, x) + price(n, b) + price(b, y)) for x in down for b, y in grid]


def predicted(member: Member, n: int, fuel: int) -> tuple[str, list[Answer]]:
    every = priced(member, n)
    status = "exhausted" if all(cost <= fuel for _, cost in every) else "cut"
    return status, [answer for answer, cost in every if cost <= fuel]


def rendered(status: str, answers: list[Answer]) -> str:
    return " ".join([status, *(str(a[0]) if len(a) == 1 else f"({a[0]},{a[1]})" for a in answers)]) + "\n"


def totals(status: str, answers: list[Answer]) -> str:
    return f"{status} {len(answers)} {sum(map(sum, answers))}\n"


def enough(member: Member, n: int) -> int:
    return max(cost for _, cost in priced(member, n))


# ---------------------------------------------------------------------------------------------------------------------
# Building and running

@dataclass(frozen=True)
class Sample:
    output: str
    elapsed: float        # seconds, seen from outside
    cpu: float            # user and system seconds of the process
    allocated: float      # megabytes over the whole run
    live: float           # megabytes, the greatest amount that a major collection found in use
    held: float           # megabytes, the most that the runtime system had from the operating system


def copy(root: Path) -> None:
    for part in ("src", "clients", "test", "ca10f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    shutil.copy(HERE / "cleap-agda.agda-lib", root)


def agda(root: Path, *arguments: str) -> tuple[bool, str]:
    done = subprocess.run(["agda", *arguments], cwd=root, capture_output=True, text=True)
    return done.returncode == 0, done.stdout + done.stderr


def build(root: Path) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca10f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return root / "out" / "Main"


def run(program: Path, request: str, options: tuple[str, ...] = ()) -> Sample | None:
    """None when the time or the memory limit stops the run. The peak resident memory that the kernel reports isn't used:
    a process started from here begins with the peak of this one, which is far above that of a small run."""
    with tempfile.TemporaryDirectory() as name:
        given, printed, numbers = Path(name) / "in", Path(name) / "out", Path(name) / "rts"
        given.write_text(request + "\n")
        with given.open() as source, printed.open("w") as target:
            start = time.monotonic()
            process = subprocess.Popen([str(program), "+RTS", f"-M{MEMORY_LIMIT}", f"-t{numbers}", "--machine-readable", *options, "-RTS"],
                                       stdin=source, stdout=target, stderr=subprocess.DEVNULL)
            while True:
                pid, status, usage = os.wait4(process.pid, os.WNOHANG if time.monotonic() - start < TIME_LIMIT else 0)
                if pid:
                    break
                time.sleep(0.0005)
                if time.monotonic() - start >= TIME_LIMIT:
                    process.kill()
            elapsed = time.monotonic() - start
        if status != 0:
            return None
        lines = numbers.read_text().splitlines()
        stats = dict(eval_pairs("\n".join(lines[1:])))
        return Sample(printed.read_text(), elapsed, usage.ru_utime + usage.ru_stime, float(stats["bytes allocated"]) / 1e6,
                      float(stats["max_bytes_used"]) / 1e6, float(stats["max_mem_in_use_bytes"]) / 1e6)


def eval_pairs(text: str) -> list[tuple[str, str]]:
    """GHC prints a Haskell list of pairs of strings."""
    fields = text.split('"')[1::2]
    return list(zip(fields[::2], fields[1::2], strict=True))


# One generation and a small nursery, so every collection is a major one and sees `live`. Slower, so these runs aren't timed.
# `-F0.01` keeps the nursery small when much is live. The figures recorded up to step CA10J were made without it, and some of
# them are too low (step CA11I). With it there is a collection for every 60 to 150 KB, so `live` is still a lower bound.
OFTEN: Final = ("-G1", "-A64k", "-F0.01")


def compare(program: Path, member: Member, n: int, fuel: int) -> None:
    status, answers = predicted(member, n, fuel)
    for mode, want in (("r", rendered(status, answers)), ("v", totals(status, answers))):
        request = f"{member} {mode} {n} {fuel}"
        sample = run(program, request)
        if sample is None:
            fail(f"{request} was stopped by a limit")
        if sample.output != want:
            fail(f"{request} prints {sample.output[:200]!r}; expected {want[:200]!r}")


def check(program: Path) -> None:
    written = 0
    for line in (HERE / "ca10f" / "vectors.txt").read_text().splitlines():
        if line.startswith("#"):
            continue
        request, want = (part.strip() for part in line.split("|"))
        sample = run(program, request)
        if sample is None or sample.output.strip() != want:
            fail(f"{request} prints {sample.output if sample else 'nothing'!r}; expected {want!r}")
        written += 1
    if written == 0:
        fail("vectors.txt is empty")
    print(f"vectors: {written} requests printed what is written by hand")
    compared = 0
    for member in NAMES:
        for n in range(6):
            for fuel in range(enough(member, n) + 2):
                compare(program, member, n, fuel)
                compared += 1
    print(f"family: {compared} pairs of a number up to 5 and a fuel agree with the inequalities, in order, status and count")
    # Without the proofs: what the program was built from.
    code = program.parent / "MAlonzo" / "Code"
    own = sorted(p.stem for p in (code / "CA10F").glob("*.hs"))
    if own != ["Program", "Workload"] or (code / "Cubical").exists() or (code / "Translated.hs").exists():
        fail(f"other modules are compiled: {own}")
    print(f"compiled: {len(list(code.rglob('*.hs')))} modules, of this step {' and '.join(own)}, and no proof")


def fault(root: Path) -> None:
    """The second fault of agda/scripts/check.sh: a call is given the supply of the whole clause. The generated workload
    replays and compiles, and loses answers; the link to the source is refused."""
    lift = root / "src" / "Kics" / "Lift.agda"
    text = lift.read_text()
    changes = (("goLeft goRight under : Place → Place\n", "whole : Place → Place\nwhole (place k _) = place k []\ngoLeft goRight under : Place → Place\n"),
               ("inr (def fᴸ (vArg (supplyTerm (goLeft p)", "inr (def fᴸ (vArg (supplyTerm (whole p)"))
    for old, new in changes:
        if text.count(old) != 1:
            fail(f"the fault was not put in: {old!r} occurs {text.count(old)} times")
        text = text.replace(old, new)
    lift.write_text(text)
    program = build(root)
    status, answers = predicted("t", 2, 3)
    sample = run(program, "t r 2 3")
    if sample is None or sample.output == rendered(status, answers):
        fail("the fault shows in no answer; the test shows nothing")
    accepted, said = agda(root, "clients/CA10F/Linked.agda")
    if accepted or "Translated.agda" not in said or "upToᴸ" not in said:
        fail(f"the link to the source is not refused at the translation of upTo: {said}")
    print(f"fault: compiled, and prints {sample.output.strip()!r} for {rendered(status, answers).strip()!r}; "
          "the link is refused at the translation of upTo")


def roots(root: Path) -> None:
    for name in ("Linked", "Exact", "Projected", "Ranked", "Program"):
        accepted, said = agda(root, f"--dependency-graph={root / 'graph.dot'}", f"clients/CA10F/{name}.agda")
        if not accepted:
            fail(f"{name} is not accepted: {said}")
        reached = sorted({line.split('"')[1] for line in (root / "graph.dot").read_text().splitlines() if '[label="' in line})
        if f"CA10F.{name}" not in reached:
            fail(f"the graph of {name} doesn't show {name}")
        outside = [module for module in reached if module.startswith("Agda.")]
        for module in set(reached) - set(outside):
            file = next((root / part / (module.replace(".", "/") + ".agda") for part in ("src", "clients")
                         if (root / part / (module.replace(".", "/") + ".agda")).exists()), None)
            if file is None:
                fail(f"{name} reaches {module}, which isn't one of the study's modules")
            options = [line for line in file.read_text().splitlines() if "OPTIONS" in line]
            if options != ["{-# OPTIONS --safe --cubical-compatible #-}"]:
                fail(f"{name} reaches {module}, whose options are {options}")
        print(f"{name}: {len(reached) - len(outside)} modules of ours, each with --safe --cubical-compatible and no other option; "
              f"builtins: {' '.join(module.removeprefix('Agda.') for module in outside)}")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

@dataclass(frozen=True)
class Point:
    member: Member
    n: int
    fuel: int


def points() -> list[Point]:
    sizes = (2, 4, 8, 16, 32, 64, 128)
    members: tuple[Member, ...] = ("t", "f", "s", "m")
    found = [Point(member, n, enough(member, n)) for n in sizes for member in members]
    found += [Point("i", n, enough("i", n)) for n in sizes[:4]]
    # Budgets for one size: none, shallow, half, nearly enough, and more than enough.
    found += [Point("t", 32, fuel) for fuel in (0, 4, 16, 32, 66)]
    found += [Point("u", n, n) for n in (0, 100, 300, 600)]
    return found


def spread(values: list[float], digits: int) -> str:
    return f"{statistics.median(values):.{digits}f} ({min(values):.{digits}f}-{max(values):.{digits}f})"


def measure(program: Path, samples: int) -> None:
    todo = points()
    for point in todo:
        compare(program, point.member, point.n, point.fuel)
    print(f"validated: order, status and count of {len(todo)} requests")
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    revision = subprocess.run(["git", "-C", str(HERE), "describe", "--always", "--dirty"], capture_output=True, text=True).stdout.strip()
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; revision {revision}")
    print(f"limits: {TIME_LIMIT:.0f} s, heap {MEMORY_LIMIT}; one warm-up, then {samples} rounds of all requests in turn")
    requests = [(point, mode) for point in todo for mode in ("v", "r")]
    taken: dict[tuple[Point, str], list[Sample]] = {key: [] for key in requests}
    startup: list[Sample] = []
    stopped: set[tuple[Point, str]] = set()
    for turn in range(samples + 1):
        idle = run(program, "-")            # refused at the first character: starting, reading and stopping
        if idle is None:
            fail("the empty request was stopped")
        if turn:
            startup.append(idle)
        for key in requests:
            point, mode = key
            if key in stopped:
                continue
            sample = run(program, f"{point.member} {mode} {point.n} {point.fuel}")
            if sample is None:
                stopped.add(key)
            elif turn:
                taken[key].append(sample)
    base = statistics.median(s.allocated for s in startup)
    live: dict[tuple[Point, str], str] = {}
    for key in requests:
        point, mode = key
        seen = None if key in stopped else run(program, f"{point.member} {mode} {point.n} {point.fuel}", OFTEN)
        live[key] = f"{seen.live:.2f}" if seen else "censored"
    print(f"start and stop: {spread([1000 * s.elapsed for s in startup], 1)} ms, {base:.2f} MB allocated, "
          f"{max(s.held for s in startup):.1f} MB held")
    print("member | n | fuel | mode | answers | elapsed ms | cpu ms | allocated MB | KB per answer | peak live MB | held MB")
    for key in requests:
        point, mode = key
        count = len(predicted(point.member, point.n, point.fuel)[1])
        label = f"{NAMES[point.member]} | {point.n} | {point.fuel} | {'values' if mode == 'v' else 'render'} | {count}"
        if key in stopped:
            print(f"{label} | censored")
            continue
        runs = taken[key]
        allocated = statistics.median(s.allocated for s in runs)
        each = f"{1000 * (allocated - base) / count:.1f}" if count else "-"
        print(f"{label} | {spread([1000 * s.elapsed for s in runs], 1)} | {spread([1000 * s.cpu for s in runs], 1)} | {allocated:.2f} | {each} | "
              f"{live[key]} | {max(s.held for s in runs):.1f}")


def main() -> None:
    arguments = sys.argv[1:]
    if not arguments or arguments[0] not in ("check", "measure", "fault", "roots") or len(arguments) > 2:
        fail("give `check`, `measure [samples]`, `fault` or `roots`")
    samples = int(arguments[1]) if len(arguments) == 2 else 7
    if samples < 5:
        fail("a timed comparison takes at least five samples")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        copy(root)
        match arguments[0]:
            case "fault":
                fault(root)
            case "roots":
                roots(root)
            case _:
                program = build(root)
                check(program)
                if arguments[0] == "measure":
                    measure(program, samples)


if __name__ == "__main__":
    main()
