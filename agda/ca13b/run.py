#!/usr/bin/env python3
"""Step CA13B: the pausing machine with a list and with compressed stores, compiled in one program, compared with an
account that shares no code with it, and measured (doc/reports/REPORT-CA13B.md). Run by hand; the study's check covers
agda/clients/CA13B and agda/test/refused/CA13B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca13b/run.py check'                 what is released, when, and what is kept
    nix-shell agda/toolchain.nix --run 'python3 agda/ca13b/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca13b/run.py memory'                resident and live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca13b/run.py counts'                slices, items pending, what their stores hold
    nix-shell agda/toolchain.nix --run 'python3 agda/ca13b/run.py fault'                 a wrong store on one side; the answers must show it
    python3 agda/ca13b/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run, its limits (60 s, 4 GB) and the answers of the shared workload are step CA10F's (agda/ca10f/run.py).
"""
import csv
import importlib.util
import json
import os
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)

ENGINES: Final = {"l": "list", "c": "compressed"}
Answer = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca13b: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed. The answers and the status come from CA10F's inequalities, which know of no search.

def enough(member: str, k: int) -> int:
    return k if member == "d" else f.enough({"t": "t", "p": "s"}.get(member, "u"), k)


def answers(member: str, k: int, fuel: int) -> tuple[str, list[Answer]]:
    if member == "d":           # the right side of the d-th choice from the root costs d, and so does what is left at the end
        found = [(0,)] if fuel >= k else []
        return "exhausted" if fuel >= k else "cut", found + [(x,) for x in range(1, k + 1) if k - x + 1 <= fuel]
    return f.predicted({"t": "t", "p": "s"}.get(member, "u"), k, fuel)


# When something is released, and what is pending then, follows from a walk over the tree in the order of the search. Each
# subtree is there from the visit of the choice above it until its own visit. There is no frontier and no store: what a
# store would hold is counted from the set of keys. A compressed trie has its nodes at the keys and where two of them part.

ID = str


@dataclass(frozen=True)
class Choice:
    name: ID
    left: Callable[[], "Node"]
    right: Callable[[], "Node"]


Node = Choice | Answer | None                # None: failure


def draw(m: int, s: ID, then: Callable[[int], Node]) -> Node:
    """`upTo m` at the supply s, looked at by `then`."""
    return then(0) if m == 0 else Choice(s, lambda: then(m), lambda: draw(m - 1, "01" + s, then))


def tree(member: str, k: int, n: int) -> Node:
    under = "01" * n + "0"                  # the supply after n calls

    def down(m: int, s: ID) -> Node:
        return (0,) if m == 0 else Choice(s, lambda: down(m - 1, "01" + s), lambda: Choice(s, lambda: None, lambda: (m,)))

    def far(d: int) -> Node:
        return (0,) if d == k else Choice("0" * n + "1" * d + "0", lambda: (k - d,), lambda: far(d + 1))

    match member:
        case "u":
            return draw(k, "0", lambda x: (x,))
        case "t":
            return draw(k, "000", lambda x: draw(k, "000", lambda bound: draw(bound, "00110", lambda y: (bound, y))))
        case "c":
            return draw(k, "01" + under, lambda x: (x,))
        case "p":
            return draw(k, "00" + under, lambda x: draw(x, "01" + under, lambda y: (y,)))
        case "d":
            return down(k, under)
        case "f":
            return far(0)
    fail(f"no tree for {member}")


@dataclass
class Walk:
    visits: int = 0
    status: str = "exhausted"
    released: list[tuple[int, Answer]] = field(default_factory=list)       # with the number of its visit
    waiting: list[tuple[int, int, int, int]] = field(default_factory=list)  # from, until (not included), bindings, nodes

    def go(self, node: Node, fuel: int, past: dict[ID, bool], since: int) -> None:
        self.visits += 1
        now = self.visits
        names = sorted(past)
        parted = {os.path.commonprefix(pair) for pair in zip(names, names[1:])}
        self.waiting.append((since, now, len(names), len(parted | past.keys())))
        if node is None:
            return
        if isinstance(node, tuple):
            self.released.append((now, node))
        elif node.name in past:
            self.go(node.right() if past[node.name] else node.left(), fuel, past, now)
        elif fuel == 0:
            self.status = "cut"
        else:
            self.go(node.left(), fuel - 1, past | {node.name: False}, now)
            self.go(node.right(), fuel - 1, past | {node.name: True}, now)


walks: dict[tuple[str, int, int, int], Walk] = {}


def walk(member: str, k: int, n: int, fuel: int) -> Walk:
    key = member, k, n, fuel
    if key not in walks:
        found = Walk()
        found.go(tree(member, k, n), fuel, {}, 0)
        if (found.status, [answer for _, answer in found.released]) != answers(member, k, fuel):
            fail(f"the walk over {key} doesn't have the answers of the inequalities")
        walks[key] = found
    return walks[key]


def at_pauses(w: Walk, quota: int) -> list[tuple[int, int, int]]:
    """Items, bindings and nodes at each pause: after `quota` visits, twice as many, and so on, while something is pending."""
    pauses = (w.visits - 1) // quota
    change = [[0, 0, 0] for _ in range(pauses + 2)]
    for since, until, bindings, nodes in w.waiting:
        first, last = max(1, -(-since // quota)), (until - 1) // quota
        if first <= last:
            for place, sign in ((first, 1), (last + 1, -1)):
                for i, amount in enumerate((1, bindings, nodes)):
                    change[place][i] += sign * amount
    found, now = [], (0, 0, 0)
    for row in change[1:pauses + 1]:
        now = (now[0] + row[0], now[1] + row[1], now[2] + row[2])
        found.append(now)
    return found


def show(answer: Answer) -> str:
    return str(answer[0]) if len(answer) == 1 else f"({answer[0]},{answer[1]})"


def expected(request: str) -> str:
    """`request` has its engine as first letter. Only the demand k depends on it."""
    letters, *rest = request.split()
    k, n, fuel, quota = map(int, rest)
    engine, member, demand = letters
    status, found = answers(member, k, fuel)
    match demand:
        case "v" | "c":
            return f.totals(status, found)
        case "1":
            return show(found[0]) + "\n" if found else "none\n"
        case "k":
            pauses = at_pauses(walk(member, k, n, fuel), quota)
            held = 1 if engine == "l" else 2
            return f"{len(pauses) + 1} {max((p[0] for p in pauses), default=0)} {max((p[held] for p in pauses), default=0)}\n"
        case "t":
            w = walk(member, k, n, fuel)
            chunks: list[str] = [""] * ((w.visits - 1) // quota + 1)
            for now, answer in w.released:
                chunks[(now - 1) // quota] += show(answer) + " "
            ends = [f"paused {p[0]}" for p in at_pauses(w, quota)] + [f"{status} 0"]
            return "; ".join(a + b for a, b in zip(chunks, ends, strict=True)) + "\n"
    fail(f"no demand {demand}")


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca13b", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def prints(program: Path, request: str, want: str) -> None:
    sample = f.run(program, request)
    if sample is None:
        fail(f"'{request}' was stopped by a limit")
    if sample.output != want:
        fail(f"'{request}' prints {sample.output[:200]!r}; expected {want[:200]!r}")


# Written by hand from the meaning of the requests, not from a run.
BY_HAND: Final = {
    "ut 0 0 0 1": "0 exhausted 0", "ut 1 0 0 1": "cut 0", "ut 1 0 1 1": "paused 2; 1 paused 1; 0 exhausted 0",
    "ut 1 0 1 2": "1 paused 1; 0 exhausted 0", "ut 1 0 1 9": "1 0 exhausted 0",
    # Two choices, then the left end; then two visits for each side that waited.
    "dt 2 1 2 1": "paused 2; paused 3; 0 paused 2; paused 2; 1 paused 1; paused 1; 2 exhausted 0",
    "dt 2 1 1 3": "paused 1; 2 cut 0",
    "dv 3 0 3 2": "exhausted 4 6", "dc 3 0 3 2": "exhausted 4 6", "d1 3 0 3 1": "0", "d1 3 0 2 1": "2",
    "ut 1 0 1 0": "not a request", "ut 1 0 1": "not a request", "xv 1 0 1 1": "not a request", "ux 1 0 1 1": "not a request"}


def check(program: Path) -> None:
    work = [(engine + request, want + "\n") for request, want in BY_HAND.items() for engine in ENGINES]
    cases = [(m, k, n, fuel, quota) for m in "utcpdf" for k in range(5) for n in ((0,) if m in "ut" else (0, 1, 6))
             for fuel in range(enough(m, k) + 2) for quota in (1, 2, 3, 7, 1000)]
    requests = [f"{engine}{m}{demand} {k} {n} {fuel} {quota}" for m, k, n, fuel, quota in cases for demand in "tvc1k" for engine in ENGINES]
    work += [(request, expected(request)) for request in requests]
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda item: prints(program, *item), work))
    print(f"check: {len(work)} runs printed what was expected: {len(BY_HAND)} requests written by hand and {len(cases)} cases of the "
          f"inequalities and the walk, each with 5 demands, on both machines")
    code = program.parent / "MAlonzo" / "Code"
    own = sorted(p.stem for p in (code / "CA13B").glob("*.hs"))
    if own != ["Machine", "Program", "Workloads"] or (code / "Cubical").exists() or (code / "Translated.hs").exists():
        fail(f"other modules are compiled: {own}")
    print(f"compiled: {len(list(code.rglob('*.hs')))} modules, of this step {', '.join(own)}, and no proof", flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

FAR: Final = 100000
WHOLE: Final = 10 ** 9              # one slice is enough
WORK: Final = ["t {} 128 0 129", f"c {{}} 3 {FAR} 3", f"c {{}} 64 {FAR} 64", f"f {{}} 3 {FAR} 3", f"f {{}} 64 {FAR} 64", f"p {{}} 8 {FAR} 9",
               "u {} 1500 0 1500", "d {} 30 1 30", "d {} 500 1 500"]
# One slice; small slices with everything released at the end; small slices, each with a release.
WAYS: Final = [("v", WHOLE), ("v", 100), ("v", 1), ("c", 100), ("c", 1)]
PLAN: Final = [work.replace(" {}", demand) + f" {quota}" for work in WORK for demand, quota in WAYS] + ["t1 128 0 129 1", "d1 500 1 500 1"]


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.1f} ({min(values):.1f}-{max(values):.1f})"


def measure(program: Path, samples: int, raw: Path) -> None:
    sys.setrecursionlimit(20000)
    for request in ("tt 128 0 129 100", f"ct 64 {FAR} 64 100", f"ft 64 {FAR} 64 100", f"pt 8 {FAR} 9 100", "ut 1500 0 1500 100", "dt 500 1 500 100"):
        for engine in ENGINES:
            prints(program, engine + request, expected(engine + request))
    want = {request: expected("l" + request) for request in PLAN}
    print("validated: every slice of the largest request of each member, on both machines")
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; limits {f.TIME_LIMIT:.0f} s, "
          f"heap {f.MEMORY_LIMIT}; one warm-up, then {samples} rounds; GHC's flags: Agda's own and -rtsopts", flush=True)
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "engine", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):         # the first round is a warm-up
            for request in PLAN if turn % 2 else reversed(PLAN):
                for engine in "lc" if turn % 2 else "cl":
                    sample = f.run(program, engine + request)
                    if sample is None:
                        fail(f"'{engine}{request}' was stopped by a limit")
                    if sample.output != want[request]:
                        fail(f"'{engine}{request}' prints {sample.output[:200]!r}")
                    if turn:
                        table.writerow([turn, engine, request, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print("censored or skipped: none")
    table_of(raw)


def table_of(raw: Path) -> None:
    """The summary, from the raw samples alone."""
    groups: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault((row["request"], row["engine"]), []).append(row)
    print("request | elapsed ms, median (range): list | compressed | compressed / list | allocated MB: list | compressed")
    for request in PLAN:
        times = [[1000 * float(row["elapsed s"]) for row in groups[request, engine]] for engine in ENGINES]
        sizes = [statistics.median(float(row["allocated MB"]) for row in groups[request, engine]) for engine in ENGINES]
        print(f"{request} | {spread(times[0])} | {spread(times[1])} | {statistics.median(times[1]) / statistics.median(times[0]):.2f} | {sizes[0]:.1f} | {sizes[1]:.1f}")


# The kernel's peak of a process begins with that of the one that started it, so a small one stands between.
LAUNCHER: Final = """
import json, os, sys
pid = os.posix_spawn(sys.argv[1], sys.argv[1:-1], os.environ, file_actions=[(os.POSIX_SPAWN_OPEN, 1, sys.argv[-1], os.O_WRONLY | os.O_CREAT, 0o600)])
_, status, usage = os.wait4(pid, 0)
print(json.dumps([status, usage.ru_maxrss]))
"""
# Every collection is a major one, and one follows every 64 KB, so what is live is seen that often.
FINE: Final = (*f.OFTEN, "-F0.1")


def peak(program: Path, request: str, want: str, *options: str) -> tuple[float, dict[str, str]]:
    """Resident MiB, and what the runtime system says."""
    with tempfile.TemporaryDirectory() as name:
        numbers, printed = Path(name) / "rts", Path(name) / "out"
        done = subprocess.run([sys.executable, "-I", "-S", "-c", LAUNCHER, str(program), "+RTS", f"-M{f.MEMORY_LIMIT}", f"-t{numbers}", "--machine-readable", *options, "-RTS", str(printed)],
                              input=request + "\n", capture_output=True, text=True, check=True)
        status, kilobytes = json.loads(done.stdout)
        if status != 0 or printed.read_text() != want:
            fail(f"'{request}' failed")
        return kilobytes / 1024, dict(f.eval_pairs("\n".join(numbers.read_text().splitlines()[1:])))


def memory(program: Path) -> None:
    floor, _ = peak(program, "-", "not a request\n")
    print(f"a request that is refused: {floor:.1f} MiB resident, which bounds from below what can be seen")
    print("request | machine | resident MiB, default flags | collections, major | live MB, sampled | collections in that run")
    for work in [*WORK, "d {} 1000 1 1000"]:
        for demand, quota in (("v", WHOLE), ("v", 1), ("c", 1)):
            request = work.replace(" {}", demand) + f" {quota}"
            for engine, name in ENGINES.items():
                want = expected(engine + request)
                resident, usual = peak(program, engine + request, want)
                _, seen = peak(program, engine + request, want, *FINE)
                print(f"{request} | {name} | {resident:.1f} | {usual['num_GCs']}, {usual['major_gcs'] if 'major_gcs' in usual else '?'} | "
                      f"{float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']}", flush=True)


def counts(program: Path) -> None:
    """The walk counts the smaller ones too, and must agree."""
    sys.setrecursionlimit(20000)
    print("request | slices | most items pending at a pause | bindings in their lists | nodes in their tries | counted by the walk")
    for request in ("tk 128 0 129 1", "tk 32 0 33 1", f"ck 3 {FAR} 3 1", f"ck 64 {FAR} 64 1", f"fk 3 {FAR} 3 1", f"fk 64 {FAR} 64 1", f"pk 8 {FAR} 9 1",
                    "uk 1500 0 1500 1", "uk 200 0 200 1", "dk 30 1 30 1", "dk 500 1 500 1", "dk 100 1 100 1", "dk 500 1 500 100"):
        seen = []
        small = int(request.split()[1]) <= 100 and int(request.split()[2]) <= 1
        for engine in ENGINES:
            sample = f.run(program, engine + request)
            if sample is None:
                fail(f"'{request}' was stopped by a limit")
            if small and sample.output != expected(engine + request):
                fail(f"'{engine}{request}' prints {sample.output!r}; expected {expected(engine + request)!r}")
            seen.append(sample.output.split())
        if seen[0][:2] != seen[1][:2]:
            fail(f"the machines differ on '{request}'")
        print(f"{request} | {seen[0][0]} | {seen[0][1]} | {seen[0][2]} | {seen[1][2]} | {'yes' if small else 'no'}", flush=True)


def fault(root: Path) -> None:
    """A right side waits with the decision of the left one."""
    file = root / "clients" / "CA13B" / "Machine.agda"
    text = file.read_text()
    if text.count("put i true t") != 1:
        fail("the fault was not put in")
    file.write_text(text.replace("put i true t", "put i false t"))
    program = build(root)
    for member in "utcpdf":
        cases = [f"{member}v {k} {n} {fuel} 1" for k in range(5) for n in ((0,) if member in "ut" else (0, 3)) for fuel in range(enough(member, k) + 2)]
        wrong = [case for case in cases if (sample := f.run(program, "c" + case)) is None or sample.output != expected("c" + case)]
        print(f"{member}: {len(wrong)} of {len(cases)} requests are answered wrongly{', the first is ' + repr(wrong[0]) if wrong else ''}", flush=True)
        if (member in "td") != bool(wrong):
            fail("not as the workloads say: only `triangle`, which draws its bound twice, and `down` ask for a choice again")


def main() -> None:
    samples, raw = 0, Path()
    match sys.argv[1:]:
        case ["check" | "memory" | "counts" | "fault"]:
            pass
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `memory`, `counts`, `fault`, `table <raw.csv>`, or `measure <samples, at least 7> <raw.csv>`")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca13b"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
        match sys.argv[1]:
            case "fault":
                fault(root)
            case "memory":
                memory(build(root))
            case "counts":
                counts(build(root))
            case _:
                program = build(root)
                check(program)
                if samples:
                    measure(program, samples, raw)


if __name__ == "__main__":
    main()
