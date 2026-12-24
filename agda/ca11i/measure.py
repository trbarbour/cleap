"""Step CA11I: see run.sh beside this file for the ways to call it, and doc/reports/REPORT-CA11I.md for what it found.

Four amounts of memory are told apart, and never added or put in one column:

  process     the most memory of the process that was resident at once, by the kernel (`ru_maxrss`, KiB). It covers the
              program's code, libraries and stack as well as its heap. It is exact, or only an upper bound: launch.c says when.
  held        the most that GHC's runtime had from the operating system (bytes), resident or not.
  allocated   all that the program ever allocated on the heap (bytes). It doesn't say how much was there at once.
  live        the most data that a major collection found in use (bytes). An ordinary run has few of those, so what it saw is a
              lower bound. A run with a major collection after each 64 KB or so sees the peak closely; it is slow and copies
              much, so its time, its `held` and its `process` say nothing about ordinary runs.
"""
import csv
import importlib.util
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import Final, Literal, NoReturn, get_args

HERE: Final = Path(__file__).resolve().parent
AGDA: Final = HERE.parent
HEAP: Final = "-M4g"
LIMIT: Final = 120                          # seconds for one run of a client
# One generation and a small nursery, so that every collection is a major one. That alone isn't frequent: the runtime then
# makes the nursery as large as the live data asks for, times the factor -F, which is 2 if nothing is said.
SPARSE: Final = ("-G1", "-A64k")            # the options of CA10C, CA10F and CA10J
OFTEN: Final = (*SPARSE, "-F0.01")
CLIENTS: Final = ("MainSearchPlain", "MainSearchCertified", "MainSearchWithEvidence")

Start = Literal["fork", "spawn"]
After = Literal["keep", "free"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11i: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# One run

@dataclass(frozen=True)
class Process:
    """What the kernel says of the ended process."""
    peak_kib: int               # of the largest of it and the descendants that it waited for
    launcher_kib: int           # the launcher's own peak: what `peak_kib` may be by the launcher's doing
    elapsed: float              # seconds
    cpu: float                  # seconds, user and system

    @property
    def exact(self) -> bool:
        return self.peak_kib > self.launcher_kib


@dataclass(frozen=True)
class Heap:
    """What GHC's runtime says at its end, in bytes."""
    held: int
    allocated: int
    live: int
    major: int                  # collections at which `live` was looked at


@dataclass(frozen=True)
class Finished:
    process: Process
    heap: Heap | None           # None: the program wasn't asked, or isn't GHC's
    output: str


@dataclass(frozen=True)
class Stopped:
    """The program didn't end with 0. Its figures belong to no measurement, whatever they are."""
    how: Literal["exit", "signal", "timeout", "nostart"]
    code: int
    process: Process
    output: str

    def __str__(self) -> str:
        return {"exit": f"exit code {self.code}", "signal": f"killed by signal {self.code}", "timeout": "stopped by the time limit",
                "nostart": f"not started: {os.strerror(self.code)}"}[self.how]


def read_report(text: str) -> tuple[str, int, Process]:
    fields = dict(line.split("=", 1) for line in text.splitlines())
    names = {"outcome", "code", "launcher_peak_kib", "maxrss_kib", "user_us", "system_us", "elapsed_ns"}
    if set(fields) != names:
        fail(f"the launcher's report isn't complete: {text!r}")
    number = {name: int(fields[name]) for name in names - {"outcome"}}
    return fields["outcome"], number["code"], Process(
        number["maxrss_kib"], number["launcher_peak_kib"], number["elapsed_ns"] / 1e9, (number["user_us"] + number["system_us"]) / 1e6)


def read_heap(text: str) -> Heap:
    fields = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', text))
    try:
        return Heap(int(fields["max_mem_in_use_bytes"]), int(fields["allocated_bytes"]), int(fields["max_live_bytes"]), int(fields["major_gcs"]))
    except KeyError as missing:
        fail(f"the runtime's report has no {missing}")


@dataclass(frozen=True)
class Launcher:
    program: Path
    start: Start = "fork"
    ballast: int = 0            # MiB
    after: After = "free"

    def run(self, command: Sequence[str | Path], given: str = "", *, rts: Sequence[str] | None = None, limit: int = LIMIT,
            cwd: Path | None = None) -> Finished | Stopped:
        """`rts`: options for GHC's runtime, whose own report is then read too. None: the program is run as it is."""
        with tempfile.TemporaryDirectory() as name:
            source, target, report, numbers = (Path(name) / n for n in ("in", "out", "report", "rts"))
            source.write_text(given)
            options = [] if rts is None else ["+RTS", *rts, f"-t{numbers}", "--machine-readable", "-RTS"]
            with source.open() as stdin, target.open("w") as stdout:
                done = subprocess.run([self.program, self.start, str(limit), report, str(self.ballast), self.after, *command, *options],
                                      stdin=stdin, stdout=stdout, stderr=subprocess.STDOUT, cwd=cwd)
            if done.returncode != 0:
                fail(f"the launcher failed: {target.read_text()}")
            how, code, process = read_report(report.read_text())
            output = target.read_text()
            if how == "exit" and code == 0:
                return Finished(process, None if rts is None else read_heap(numbers.read_text()), output)
            assert how in ("exit", "signal", "timeout", "nostart")
            return Stopped(how, code, process, output)      # type: ignore[arg-type]


def finished(what: str, result: Finished | Stopped, want: str | None = None) -> Finished:
    """The only way from a run to a figure: it ended well, and printed what was expected."""
    if isinstance(result, Stopped):
        fail(f"{what}: {result}: {result.output[-2000:]}")
    if want is not None and result.output != want:
        fail(f"{what} prints {result.output[:200]!r}; expected {want[:200]!r}")
    return result


def compile_c(root: Path) -> tuple[Path, Path]:
    for name in ("launch", "child"):
        subprocess.run(["cc", "-O2", "-Wall", "-Wextra", "-Werror", "-o", root / name, HERE / f"{name}.c"], check=True)
    return root / "launch", root / "child"


# ---------------------------------------------------------------------------------------------------------------------
# The programs measured

def expected(request: str) -> str:
    """What a client of CA8 prints, by counting down here. A budget f < n pays for the f greatest answers."""
    match request.split():
        case ["u", n, fuel]:
            status, low = ("cut", int(n) - int(fuel) + 1) if int(fuel) < int(n) else ("exhausted", 0)
            return " ".join([status, *map(str, range(int(n), low - 1, -1))]) + "\n"
        case _:
            return "not a request\n"


def fresh(root: Path) -> Path:
    """A copy of the study's sources without interface files of ours. Gives the directory of the clients."""
    root.mkdir()
    for part in ("src", "clients"):
        shutil.copytree(AGDA / part, root / part, ignore=shutil.ignore_patterns("_build"))
    return root / "clients"


def load(name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


@dataclass(frozen=True)
class Built:
    name: str
    shipped: Path               # compiled as CA8 did
    asked: Path                 # the same, linked so that it takes options for the runtime
    steps: tuple[tuple[str, Process], ...]


def build(launcher: Launcher, root: Path, name: str) -> Built:
    """The steps of agda/scripts/measure.py, each in a process tree of its own."""
    clients = fresh(root / name)
    compiling = ["agda", "--compile", "--compile-dir=../out", f"main/{name}.agda"]
    commands = {"check": ["agda", f"main/{name}.agda"], "generate Haskell": [*compiling, "--ghc-dont-call-ghc"], "GHC and linking": compiling}
    steps = tuple((what, finished(f"{what}: {name}", launcher.run(command, limit=0, cwd=clients)).process) for what, command in commands.items())
    out = root / name / "out" / name
    shipped = shutil.copy(out, root / name / "shipped")
    finished(f"relinking {name}", launcher.run([*compiling, "--ghc-flag=-rtsopts"], limit=0, cwd=clients))
    return Built(name, Path(shipped), out, steps)


def build_all(launcher: Launcher, root: Path, together: bool) -> list[Built]:
    if not together:
        return [build(launcher, root, name) for name in CLIENTS]
    with ThreadPoolExecutor(len(CLIENTS)) as pool:
        return list(pool.map(lambda name: build(launcher, root, name), CLIENTS))


def machine() -> None:
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"# {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}, pages of {os.sysconf('SC_PAGE_SIZE')} bytes; "
          f"Python {platform.python_version()}; {subprocess.run(['agda', '--version'], capture_output=True, text=True).stdout.splitlines()[0]}")
    print("# KiB = 1024 bytes, as the kernel counts; MiB = 1024 KiB; MB = 1000000 bytes")


def spread(values: Iterable[float], digits: int) -> str:
    seen = list(values)
    return f"{statistics.median(seen):.{digits}f} ({min(seen):.{digits}f}-{max(seen):.{digits}f})"


def peak(processes: Sequence[Process]) -> str:
    """In MiB. One run in which the launcher may have set the figure makes the whole row an upper bound."""
    return ("" if all(p.exact for p in processes) else "at most ") + spread((p.peak_kib / 1024 for p in processes), 1)


# ---------------------------------------------------------------------------------------------------------------------
# selftest

def selftest(launch: Path, child: Path) -> None:
    plain = Launcher(launch)
    cases: list[tuple[str, Launcher, list[str | Path], int, str, int]] = [
        ("ends well", plain, [child, "0", "0"], 10, "exit", 0),
        ("ends with 3", plain, [child, "0", "3"], 10, "exit", 3),
        ("is killed", plain, [child, "30", "killed"], 10, "signal", 9),
        ("doesn't end", plain, [child, "30", "waits"], 1, "timeout", 9),
        ("doesn't end, spawned", Launcher(launch, "spawn"), [child, "30", "waits"], 1, "timeout", 9),
        ("leaves a child waiting", plain, ["sh", "-c", f"{child} 0 waits; true"], 1, "timeout", 9),
        ("isn't there", plain, [child.with_name("missing"), "0", "0"], 10, "nostart", 2),
        ("isn't there, spawned", Launcher(launch, "spawn"), [child.with_name("missing"), "0", "0"], 10, "nostart", 2)]
    for what, launcher, command, limit, how, code in cases:
        result = launcher.run(command, limit=limit)
        got = ("exit", 0) if isinstance(result, Finished) else (result.how, result.code)
        if got != (how, code):
            fail(f"a program that {what} is reported as {got}")
        try:
            finished(what, result, result.output)
            accepted = True
        except SystemExit:
            accepted = False
        if accepted != (what == "ends well"):
            fail(f"a program that {what} gives a figure: {accepted}")
    good = plain.run([child, "0", "0"])
    refused: list[tuple[str, Callable[[], object]]] = [
        ("another output", lambda: finished("x", good, "something else\n")),
        ("a report cut short", lambda: read_report("outcome=exit\ncode=0\n")),
        ("a runtime's report without a field", lambda: read_heap('[("allocated_bytes", "1")]')),
        ("a launcher that fails", lambda: Launcher(launch, ballast=-1).run([child, "0", "0"]))]
    for what, action in refused:
        try:
            action()
        except SystemExit:
            continue
        fail(f"{what} is accepted")
    # The peak of 64 MiB is seen, to within the kernel's counting; and an upper bound isn't taken for the program's peak.
    result = finished("64 MiB", plain.run([child, "64", "0"]))
    own = int(result.output)
    if not result.process.exact or abs(result.process.peak_kib - own) > 1024 or own < 64 * 1024:
        fail(f"64 MiB touched, {own} KiB by the program itself, reported {result.process}")
    if finished("ballast", Launcher(launch, "spawn", 100, "free").run([child, "64", "0"])).process.exact:
        fail("a launcher's peak is taken for the program's")
    if peak([Process(9, 1, 0, 0), Process(9, 9, 0, 0)])[:7] != "at most":
        fail("a row with one bound isn't marked")
    print(f"selftest: {len(cases)} ways to end, {len(refused)} damaged inputs, and the two kinds of peak are told apart")


# ---------------------------------------------------------------------------------------------------------------------
# floor

BALLAST: Final = (0, 40, 100, 200)


def predicted(launcher: Launcher, own_kib: int, launcher_kib: int) -> int:
    """The rule under test, in KiB: spawned, the launcher's peak counts; forked, only what it still has."""
    kept = launcher.start == "spawn" or launcher.after == "keep"
    return max(own_kib, launcher_kib if kept else 0)


def floor(launch: Path, child: Path, root: Path, raw: Path) -> None:
    built = build_all(Launcher(launch), root, together=True)
    programs: list[tuple[str, list[str | Path], str, str | None]] = [(f"child, {m} MiB", [child, str(m), "0"], "", None) for m in (0, 20, 100)]
    programs += [(f"{b.name}, {what}", [b.shipped], request + "\n", expected(request))
                 for b in built for what, request in (("empty request", ""), ("u 1500 1500", "u 1500 1500"))]
    ways: list[tuple[int, After]] = [(ballast, after) for ballast in BALLAST for after in get_args(After) if ballast or after == "free"]
    launchers = [Launcher(launch, start, ballast, after) for start in get_args(Start) for ballast, after in ways]
    jobs = [(launcher, program) for launcher in launchers for program in programs]

    def measured(job: tuple[Launcher, tuple[str, list[str | Path], str, str | None]]) -> Finished:
        launcher, (what, command, given, want) = job
        return finished(what, launcher.run(command, given), want)
    with ThreadPoolExecutor(os.cpu_count()) as pool:            # memory, not time, is looked at here
        results = dict(zip(((launcher, program[0]) for launcher, program in jobs), pool.map(measured, jobs), strict=True))

    worst = 0
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["start", "ballast MiB", "ballast then", "program", "launcher peak KiB", "own peak KiB", "process peak KiB", "predicted KiB", "exact"])
        for (launcher, what), result in results.items():
            # The child knows its own peak. For a client it is what the launcher without ballast sees, forking.
            peak_itself = int(result.output) if what.startswith("child") else results[launchers[0], what].process.peak_kib
            p = result.process
            rule = predicted(launcher, peak_itself, p.launcher_kib)
            worst = max(worst, abs(p.peak_kib - rule))
            table.writerow([launcher.start, launcher.ballast, launcher.after, what, p.launcher_kib, peak_itself, p.peak_kib, rule, "yes" if p.exact else "at most"])
            if p.exact and abs(p.peak_kib - peak_itself) > 2048:
                fail(f"{what} from {launcher}: {p.peak_kib} KiB is called exact, and its own peak is {peak_itself}")
    print("process peak in MiB, by launcher (rows) and program (columns); * where the launcher's peak isn't below it")
    print("launcher | " + " | ".join(p[0].replace("MainSearch", "") for p in programs))
    for launcher in launchers:
        cells = [results[launcher, p[0]].process for p in programs]
        print(f"{launcher.start}, {launcher.ballast} MiB{'' if launcher.ballast == 0 else ' kept' if launcher.after == 'keep' else ' given back'} | "
              + " | ".join(f"{c.peak_kib / 1024:.1f}{'' if c.exact else '*'}" for c in cells))
    print(f"the rule max(program's own, launcher's part) holds for all {len(results)} runs to within {worst} KiB")
    if worst > 2048:
        fail("the rule doesn't hold")

    # The two scripts that gave the figures in question start their programs from Python. What had each used by then?
    own = "print(next(l.split()[1] for l in open('/proc/self/status') if l.startswith('VmHWM')))"
    for what, body in (("agda/scripts/measure.py, once loaded", "load('m', 'scripts/measure.py')"),
                       ("agda/ca10f/run.py, once loaded", "load('ca10f', 'ca10f/run.py')"),
                       ("agda/ca10f/run.py, once it has worked out the answers of its requests",
                        "f = load('ca10f', 'ca10f/run.py'); [f.rendered(*f.predicted(p.member, p.n, p.fuel)) for p in f.points()]")):
        code = ("import importlib.util, sys\ndef load(name, path):\n s = importlib.util.spec_from_file_location(name, path)\n"
                " m = importlib.util.module_from_spec(s); sys.modules[name] = m; s.loader.exec_module(m); return m\n"
                f"{body}\n{own}\n"
                "import os, subprocess\n"
                f"p = subprocess.Popen([{str(built[0].shipped)!r}], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL); print(os.wait4(p.pid, 0)[2].ru_maxrss)\n")
        done = subprocess.run([sys.executable, "-B", "-c", code], cwd=AGDA, capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"{what}: {done.stderr}")
        peak_kib, seen_kib = map(int, done.stdout.split())
        print(f"{what}: {peak_kib / 1024:.1f} MiB; an empty request started from there is reported at {seen_kib / 1024:.1f} MiB")


# ---------------------------------------------------------------------------------------------------------------------
# clients

REQUESTS: Final = ("", "u 2 2", "u 600 600", "u 1500 1500")
Kind = Literal["as shipped", "ordinary", "frequent collections"]
COLUMNS: Final = ["phase", "program", "request", "round", "elapsed s", "cpu s", "process peak KiB", "process peak is", "launcher peak KiB",
                  "runtime held bytes", "allocated bytes", "live bytes", "major collections"]


def record(phase: str, program: str, request: str, turn: int, result: Process, heap: Heap | None) -> list[object]:
    return [phase, program, request or "(empty)", turn, f"{result.elapsed:.6f}", f"{result.cpu:.6f}", result.peak_kib, "exact" if result.exact else "at most",
            result.launcher_kib, *((heap.held, heap.allocated, heap.live, heap.major) if heap else [""] * 4)]


def print_runs(rows: dict[tuple[str, str], list[Finished]]) -> None:
    print("program | request | elapsed s | process peak MiB | runtime held MB | allocated MB | live seen MB | major collections")
    for (program, request), runs in rows.items():
        heaps = [r.heap for r in runs if r.heap]
        said = (["-"] * 4 if not heaps else
                [spread((h.held / 1e6 for h in heaps), 1), spread((h.allocated / 1e6 for h in heaps), 3), spread((h.live / 1e6 for h in heaps), 3),
                 spread((h.major for h in heaps), 0)])
        print(" | ".join([program, request or "(empty)", spread((r.process.elapsed for r in runs), 3), peak([r.process for r in runs]), *said]))


def clients(launch: Path, root: Path, samples: int, raw: Path) -> None:
    launcher = Launcher(launch)
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(COLUMNS)
        built = build_all(launcher, root, together=False)
        print("\n## Building: once each, one at a time. `process` is the largest of agda, GHC and what they start")
        print("program | step | elapsed s | process peak MiB")
        for b in built:
            for what, p in b.steps:
                table.writerow(record(what, b.name, "-", 1, p, None))
                print(f"{b.name} | {what} | {p.elapsed:.1f} | {peak([p])}")

        # A client stopped by a limit must be seen as that, also in the very set-up that measures.
        for what, options, limit, how in (("a heap of 10 MB", ["-M10m"], LIMIT, "exit code 251"), ("a second", [HEAP], 1, "stopped by the time limit")):
            result = launcher.run([built[0].asked], "u 1500 1500\n", rts=options, limit=limit)
            if str(result) != how:
                fail(f"with a limit of {what} the client is reported as {result}")
            print(f"censored as it should be, with a limit of {what}: {result}")

        kinds: list[tuple[Kind, int]] = [("as shipped", samples), ("ordinary", samples), ("frequent collections", 2)]
        taken: dict[Kind, dict[tuple[str, str], list[Finished]]] = {kind: {(b.name, r): [] for r in REQUESTS for b in built} for kind, _ in kinds}
        for turn in range(samples + 1):                         # the first round is a warm-up
            work = [(kind, b, r) for r in REQUESTS for b in built[turn % 3:] + built[:turn % 3] for kind, rounds in kinds if turn <= rounds
                    and not (turn == 0 and kind == "frequent collections")]
            for kind, b, request in work if turn % 2 else reversed(work):
                program = b.shipped if kind == "as shipped" else b.asked
                asked: list[str] | None = None if kind == "as shipped" else [HEAP] if kind == "ordinary" else [HEAP, *OFTEN]
                result = finished(f"{b.name}: '{request}'", launcher.run([program], request + "\n", rts=asked), expected(request))
                if turn:
                    taken[kind][b.name, request].append(result)
                    table.writerow(record(kind, b.name, request, turn, result.process, result.heap))
        for kind, rounds in kinds:
            print(f"\n## Runs, {kind}: median (range) of {rounds}"
                  + {"as shipped": ". The program as CA8 linked it, which takes no question for the runtime",
                     "ordinary": f". Options {HEAP}. `live seen` is a lower bound",
                     "frequent collections": f". Options {HEAP} {' '.join(OFTEN)}. For `live` alone: nothing else here is that of an ordinary run"}[kind])
            print_runs(taken[kind])


# ---------------------------------------------------------------------------------------------------------------------
# compare

COMPARED: Final = [f"{engine}{request}" for request in ("uv 0 0", "tv 128 64", "tv 128 129", "uv 1500 1500") for engine in ("ls", "tw")]


def searches(root: Path) -> tuple[ModuleType, Path]:
    """CA10J's harness, and its program built by it on a copy."""
    joint = load("ca10j", AGDA / "ca10j" / "joint.py")
    root.mkdir()
    for part in ("src", "clients", "test", "ca10j"):
        shutil.copytree(AGDA / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    program: Path = joint.build(root, "Main", "out")
    return joint, program


def compare(launch: Path, root: Path, samples: int, raw: Path) -> None:
    """CA10J's harness as it stands, from its own module, and this one, on the program that it builds."""
    joint, program = searches(root)
    launcher = Launcher(launch)
    want = {request: joint.expected(request[2:]) for request in COMPARED}
    ours: dict[str, list[Finished]] = {request: [] for request in COMPARED}
    theirs: dict[str, list[object]] = {request: [] for request in COMPARED}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["harness", *COLUMNS])

        def one(request: str, turn: int, options: tuple[str, ...]) -> None:
            kind = " ".join(options) or "ordinary"
            for harness in ("CA10J", "CA11I") if turn % 2 else ("CA11I", "CA10J"):
                if harness == "CA11I":
                    result = finished(request, launcher.run([program], request + "\n", rts=[HEAP, *options]), want[request])
                    if turn:
                        table.writerow([harness, *record(kind, "Main", request, turn, result.process, result.heap)])
                        if not options:
                            ours[request].append(result)
                        frequent[harness, request] = result.heap
                else:
                    s = joint.f.run(program, request, options)
                    if s is None or s.output != want[request]:
                        fail(f"CA10J's harness: '{request}' is stopped, or prints something else")
                    if turn:
                        table.writerow([harness, kind, "Main", request, turn, f"{s.elapsed:.6f}", f"{s.cpu:.6f}", "", "", "",
                                        round(s.held * 1e6), round(s.allocated * 1e6), round(s.live * 1e6), ""])
                        if not options:
                            theirs[request].append(s)
                        frequent[harness, request] = s
        frequent: dict[tuple[str, str], object] = {}
        for turn in range(samples + 1):
            for request in COMPARED if turn % 2 else reversed(COMPARED):
                one(request, turn, ())
        for request in COMPARED:
            one(request, 1, SPARSE)
    print(f"ordinary runs, median (range) of {samples}; CA10J's harness / this one, on one executable")
    print(f"request | elapsed ms | cpu ms | allocated MB | held MB | live seen MB | process peak MiB (this one only) | most live MB with {' '.join(SPARSE)}")
    for request in COMPARED:
        a, b = theirs[request], ours[request]
        heaps = [r.heap for r in b if r.heap]
        for name, theirs_, ours_ in (("allocated", [s.allocated for s in a], [h.allocated / 1e6 for h in heaps]),       # type: ignore[attr-defined]
                                     ("held", [s.held for s in a], [h.held / 1e6 for h in heaps]),                      # type: ignore[attr-defined]
                                     ("live", [s.live for s in a], [h.live / 1e6 for h in heaps])):                     # type: ignore[attr-defined]
            if abs(statistics.median(theirs_) - statistics.median(ours_)) > 0.001 * statistics.median(ours_) + 0.001:
                print(f"DIFFERENT: {request}: {name}: {theirs_} / {ours_}")
        print(" | ".join([
            request, f"{spread((1000 * s.elapsed for s in a), 1)} / {spread((1000 * r.process.elapsed for r in b), 1)}",                # type: ignore[attr-defined]
            f"{spread((1000 * s.cpu for s in a), 1)} / {spread((1000 * r.process.cpu for r in b), 1)}",                                 # type: ignore[attr-defined]
            f"{statistics.median(s.allocated for s in a):.3f} / {statistics.median(h.allocated for h in heaps) / 1e6:.3f}",             # type: ignore[attr-defined]
            f"{statistics.median(s.held for s in a):.1f} / {statistics.median(h.held for h in heaps) / 1e6:.1f}",                       # type: ignore[attr-defined]
            f"{statistics.median(s.live for s in a):.3f} / {statistics.median(h.live for h in heaps) / 1e6:.3f}",                       # type: ignore[attr-defined]
            peak([r.process for r in b]),
            f"{frequent['CA10J', request].live:.3f} / {frequent['CA11I', request].live / 1e6:.3f}"]))                                   # type: ignore[attr-defined]


# ---------------------------------------------------------------------------------------------------------------------
# sampling

def sampling(launch: Path, root: Path, raw: Path) -> None:
    """CA10J's requests, looked at as often as its harness does, and as often as this one does. Not timed, so side by side."""
    joint, program = searches(root)
    launcher = Launcher(launch)
    requests: list[str] = [r for r in dict.fromkeys([*joint.REQUESTS, *joint.PRINTED]) if r not in ("uv 1200 1200", "uv 1500 3000")]
    names = [engine + request for request in requests for engine in joint.ENGINES]
    want = {name: joint.expected(name[2:]) for name in names}

    def heap(job: tuple[str, tuple[str, ...]]) -> Heap:
        name, options = job
        seen = finished(name, launcher.run([program], name + "\n", rts=[HEAP, *options]), want[name]).heap
        assert seen
        return seen
    jobs = [(name, options) for name in names for options in (SPARSE, OFTEN)]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        seen = dict(zip(jobs, pool.map(heap, jobs), strict=True))
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["request", *(f"{what}, {' '.join(options)}" for options in (SPARSE, OFTEN) for what in ("live bytes", "major collections"))])
        table.writerows([name, *(n for options in (SPARSE, OFTEN) for n in (seen[name, options].live, seen[name, options].major))] for name in names)
    print(f"most live MB (major collections), with {' '.join(SPARSE)} -> with {' '.join(OFTEN)}")
    print("request | " + " | ".join(joint.ENGINES.values()))
    for request in requests:
        print(f"{request} | " + " | ".join(" -> ".join(f"{h.live / 1e6:.2f} ({h.major})" for h in (seen[e + request, SPARSE], seen[e + request, OFTEN])) for e in joint.ENGINES))
    gains = sorted(((seen[n, OFTEN].live / seen[n, SPARSE].live, n) for n in names), reverse=True)
    more = [g for g, _ in gains if g > 1.1]
    print(f"{len(more)} of {len(names)} are more than a tenth higher when looked at more often; the most: "
          + ", ".join(f"{n} {g:.2f} times" for g, n in gains[:4]) + f"; the least: {gains[-1][1]} {gains[-1][0]:.2f} times")


# ---------------------------------------------------------------------------------------------------------------------
# one, proposed

def one(launch: Path, program: str, request: str | None, options: Sequence[str]) -> None:
    result = Launcher(launch).run([Path(program).resolve()], "" if request is None else request + "\n", rts=options)
    if isinstance(result, Stopped):
        fail(f"{result}: no figures. It printed {result.output[-2000:]!r}")
    p, h = result.process, result.heap
    assert h
    print(result.output, end="" if result.output.endswith("\n") else "\n")
    print(f"elapsed                {p.elapsed:.4f} s\ncpu                    {p.cpu:.4f} s")
    print(f"process, peak          {'' if p.exact else 'at most '}{p.peak_kib} KiB resident (launcher: {p.launcher_kib} KiB)")
    print(f"runtime, most held     {h.held} bytes\nheap, allocated        {h.allocated} bytes in all")
    print(f"heap, most live        {h.live} bytes, seen at {h.major} major collections" + ("" if set(OFTEN) <= set(options) else
          f"; a lower bound, ask again with {' '.join(OFTEN)}"))


def proposed(root: Path) -> None:
    root.mkdir()
    for name in ("agda/scripts/measure.py", "doc/reports/REPORT-CA8.md"):
        (root / name).parent.mkdir(parents=True)
        shutil.copy(AGDA.parent / name, root / name)
    before = (root / "doc/reports/REPORT-CA8.md").read_text().splitlines()
    for patch in sorted((HERE / "proposed").glob("*.patch")):
        done = subprocess.run(["patch", "-p1", "--fuzz=0", "-i", patch], cwd=root, capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"{patch.name} doesn't apply: {done.stdout}{done.stderr}")
    after = (root / "doc/reports/REPORT-CA8.md").read_text().splitlines()
    old = [line for line in before if line.startswith("|")]
    kept = [line for line in after if line.startswith("|")]
    if [line for line in old if line not in kept] != ["| Peak memory of that run | 62 MB | 62 MB | 62 MB |"] or not any("| 62 MB | 62 MB | 62 MB |" in line for line in kept):
        fail("a figure of CA8's tables is lost")
    compile((root / "agda/scripts/measure.py").read_text(), "measure.py", "exec")
    print("proposed: both patches apply, and every figure of CA8's tables is still there")


def main() -> None:
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        match sys.argv[1:]:
            case ["proposed"]:
                return proposed(root / "tree")
            case ["selftest"] | ["floor" | "sampling", _] | ["one", _, *_]:
                pass
            case ["clients" | "compare", number, _] if number.isdigit() and int(number) >= 5:
                pass
            case _:
                fail("see run.sh for the ways to call this; a comparison takes at least 5 samples")
        launch, child = compile_c(root)
        match sys.argv[1:]:
            case ["selftest"]:
                selftest(launch, child)
            case ["one", program, *rest]:
                one(launch, program, rest[0] if rest else None, rest[1:])
            case ["floor", raw]:
                machine()
                floor(launch, child, root, Path(raw).resolve())
            case ["sampling", raw]:
                machine()
                sampling(launch, root / "ca10j", Path(raw).resolve())
            case ["clients", number, raw]:
                machine()
                clients(launch, root, int(number), Path(raw).resolve())
            case ["compare", number, raw]:
                machine()
                compare(launch, root / "ca10j", int(number), Path(raw).resolve())


if __name__ == "__main__":
    main()
