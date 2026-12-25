#!/usr/bin/env python3
"""Step CA17C: the search that changes once from keeping to restarting, compiled, compared with an account that shares no
code with it, and measured (doc/reports/REPORT-CA17C.md). Run by hand; the study's check covers agda/clients/CA17C and
agda/test/refused/CA17C only. Each takes about two minutes.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca17c/run.py check'                 answers, rounds, transitions, what is held, where it changes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca17c/run.py measure 7 <raw.csv>'   the check, then a warm-up and 7 rounds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca17c/run.py memory'                live bytes before and after the change, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca17c/run.py fault'                 faulty searches; Agda must refuse the proofs of each
    python3 agda/ca17c/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
trees, the answers that are expected and the recursive walk are step CA14G's.
"""
import csv
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
g: Final = landed("ca14g")
f: Final = g.f
NEVER: Final = 10 ** 9


def fail(message: str) -> NoReturn:
    sys.exit(f"ca17c: {message}")


@dataclass(frozen=True)
class Request:
    engine: str       # s, w; k, r and b are CA14G's
    member: str
    p: int
    h: int
    n: int
    threshold: int
    k: int
    q: int

    def text(self, demand: str) -> str:
        return f"{self.engine}{self.member}{demand} {self.p} {self.h} {self.n} {self.threshold} {self.k} {self.q}"

    def kept(self) -> object:
        """The same request to the search that keeps. The answers of every round must be the same."""
        return g.Request("k", "c", self.member, self.p, self.h, self.n, 0, self.k, self.q)


# ---------------------------------------------------------------------------------------------------------------------
# The account of the work: a recursive walk without a frontier. The round after limit m is a kept one until more than
# `threshold` choices wait.

@dataclass(frozen=True)
class Account:
    rounds: int
    done: int                      # transitions
    most: int                      # subtrees pending or waiting
    waiting: tuple[int, ...]       # after each kept round that is over
    changed: bool

    def steps(self) -> str:
        return f"{self.rounds} {self.done} {self.most}\n"


def account(r: Request) -> Account:
    root, end = g.tree(r.member, r.p, r.h), g.need(r.member, r.p, r.h)
    prices = [cost for _, cost in g.priced(r.member, r.p, r.h)]
    keeping, changed = True, False
    done = most = count = 0
    waiting: list[int] = []
    left: list[tuple[object, dict[str, bool]]] = []
    limit = r.n
    while True:
        first = limit == r.n
        if keeping and not first:
            parts = [side for node, past in left for side in ((node.left, past | {node.name: False}), (node.right, past | {node.name: True}))]
            visits = (v for j, (side, past) in enumerate(parts) for v in g.walk(side(), 0, past, len(parts) - j - 1))
        else:
            visits = g.walk(root, limit, {}, 0)
        left = []
        met = [cost for cost in prices if cost <= limit and (not keeping or first or cost == limit)]
        place = 0
        for v in visits:
            done += 1
            if v.waits:
                left.append(v.waits)
            most = max(most, v.beyond + (len(left) if keeping else 0))
            if v.answer:
                count += first or met[place] == limit
                place += 1
                if r.k and count >= r.k and (first or met[place - 1] == limit):
                    return Account(limit - r.n + 1, done, most, tuple(waiting), changed)
        if keeping:
            waiting.append(len(left))
        if limit >= end:
            return Account(limit - r.n + 1, done, most, tuple(waiting), changed)
        if keeping and len(left) > r.threshold:
            keeping, changed = False, True
        limit += 1


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, main: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / main}", "--ghc-flag=-rtsopts", f"{main}.agda"]
    done = subprocess.run(command, cwd=root / "ca17c", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{main} is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / main / main


def small() -> list[Request]:
    sizes = [("u", p, 0) for p in range(5)] + [("t", p, 0) for p in range(4)] + [("i", p, 0) for p in range(3)] + \
            [("c", p, h) for p in (0, 3) for h in (0, 5)] + [("h", p, h) for p in range(5) for h in range(4)] + [("f", p, 0) for p in range(5)]
    return [Request(e, member, p, h, n, threshold, k, 1) for member, p, h in sizes for n in (0, 1, 3) for threshold in (0, 1, 2, 3, 4, 8, NEVER)
            for k in (0, 1, 3) for e in "sw"]


# Written by hand. A chain of two: 1, 2 and 2 transitions when it keeps, and 1, 3 and 5 when it goes to the root.
BY_HAND: Final = {"whs 2 0 0 0 0 1": "3 9 2", "whs 2 0 0 1 0 1": "3 5 1", "wur 2 0 0 0 0 1": "; 2 ; 1 0 exhausted", "xur 2 0 0 0 0 1": "not a request",
                  "wur 2 0 0 0 0 0": "not a request", "wxr 2 0 0 0 0 1": "not a request"}


def check(program: Path) -> None:
    work = [(request, want + "\n") for request, want in BY_HAND.items()]
    changes = 0
    for r in small():
        work += [(r.text("r"), g.rendered(r.kept())), (r.text("v"), g.totals(r.kept()))]
        if r.member != "i":
            seen = account(r)
            changes += seen.changed
            work.append((r.text("s"), seen.steps()))
    work += [(r.text("v"), g.totals(r.kept())) for q in (2, 3, 7, 1000) for r in (Request("w", "t", 3, 0, 0, 2, 0, q), Request("s", "t", 3, 0, 0, 2, 0, q))]

    def differs(item: tuple[str, str]) -> str | None:
        sample = f.run(program, item[0])
        return None if sample and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"

    with ThreadPoolExecutor(4) as pool:
        found = [bad for bad in pool.map(differs, work) if bad]
    print(f"compared: {len(work)} requests, {changes} of the runs change over; {len(found)} differ", flush=True)
    if found:
        fail("\n".join(found[:5]))
    code = program.parent / "MAlonzo" / "Code"
    own = sorted(p.stem for p in (code / "CA17C").glob("*.hs"))
    if own != ["Program", "Switch"] or (code / "Cubical").exists() or (code / "Translated.hs").exists():
        fail(f"other modules are compiled: {own}")
    print(f"compiled: of this step {', '.join(own)}, and no proof", flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Looking inside: each call of `resume` once, where it changes, and live bytes there

@dataclass(frozen=True)
class Inside:
    resumed: int
    waiting: tuple[int, ...]       # after each kept round
    changed_at: int | None         # the limit of the last kept round
    kept_marks: int                # most live bytes at the end of a kept round
    root_marks: int                # the same, once the new round is there, from the change on
    kept_most: int                 # most live bytes at any collection up to the change
    root_most: int                 # and after it


def inside(marked: Path, r: Request, demand: str, want: str) -> Inside:
    done = subprocess.run([str(marked), "+RTS", "-T", "-S", "-G1", "-A256k", "-F0.1", "-RTS"], input=r.text(demand) + "\n", capture_output=True, text=True, timeout=120)
    if done.returncode != 0 or done.stdout != want:
        fail(f"'{r.text(demand)}' prints {done.stdout[:200]!r}; expected {want[:200]!r}")
    waiting: list[int] = []
    changed: int | None = None
    kept = [0]
    root = [0]
    kept_marks = [0]
    root_marks = [0]
    resumed = -1
    for line in done.stderr.splitlines():
        if m := re.fullmatch(r"\s*\d+\s+\d+\s+(\d+)\s.*\(Gen:\s+\d+\)", line):
            (kept if changed is None else root).append(int(m[1]))
        elif m := re.fullmatch(r"mark (\d+) over \d+ (\d+) (keeps|root)", line):
            if m[3] == "keeps":
                waiting.append(int(m[2]))
                kept_marks.append(int(m[1]))
        elif m := re.fullmatch(r"mark (\d+) next (\d+) (keeps|root)", line):
            if m[3] == "root":
                changed = int(m[2]) - 1 if changed is None else changed
                root_marks.append(int(m[1]))
        elif m := re.fullmatch(r"resumed (\d+)", line):
            resumed = int(m[1])
        elif line.startswith("mark"):
            fail(f"not understood: {line}")
    return Inside(resumed, tuple(waiting), changed, max(kept_marks), max(root_marks), max(kept), max(root))


def check_inside(marked: Path) -> None:
    todo = [r for r in small() if r.member != "i" and r.k == 0 and r.n == 0]

    def one(r: Request) -> str | None:
        want = account(r)
        seen = inside(marked, r, "s", want.steps())
        # The last round has no next one, so its waiting choices, none, aren't noted.
        noted = want.waiting if want.changed else want.waiting[:-1]
        good = seen.resumed == want.done and seen.waiting == noted and (seen.changed_at is not None) == want.changed and \
            (not want.changed or seen.changed_at == r.n + len(want.waiting) - 1)
        return None if good else f"{r.text('s')}: {seen}, expected {want}"

    with ThreadPoolExecutor(4) as pool:
        found = [bad for bad in pool.map(one, todo) if bad]
    print(f"looked inside: {len(todo)} runs, each change at the limit that the walk gives, and each slice run once; {len(found)} differ", flush=True)
    if found:
        fail("\n".join(found[:5]))


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request
PLAN: Final = [
    # an answer of price 16, beside trees of 2^40 leaves that only fail: 2^m choices wait after limit m
    *(R(e, "h", 16, 40, 0, 0, 1, 100) for e in "krb"), *(R("w", "h", 16, 40, 0, t, 1, 100) for t in (0, 64, 1024, 16384, NEVER)),
    *(R("s", "h", 16, 40, 0, t, 1, 100) for t in (1024, NEVER)),
    # a chain of 200 choices with its answer at the end: one choice waits
    R("k", "h", 200, 0, 0, 0, 1, 100), R("b", "h", 200, 0, 0, 0, 1, 100), *(R("w", "h", 200, 0, 0, t, 1, 100) for t in (0, 1, NEVER)),
    # generated: every answer of the shared triangle
    *(R(e, "t", 48, 0, 0, 0, 0, 100) for e in "kb"), *(R("w", "t", 48, 0, 0, t, 0, 100) for t in (8, 64, NEVER)),
    # generated: a number up to 8, after 100 000 calls
    *(R(e, "c", 8, 100000, 0, 0, 0, 100) for e in "krb"), *(R(e, "c", 8, 100000, 0, 0, 0, 100) for e in "sw"), R("w", "c", 8, 100000, 0, NEVER, 0, 100)]
MEMORY: Final = [*(R(e, "h", p, 40, 0, t, 1, 100) for p in (16, 18) for e, t in (("w", NEVER), ("s", 1024), ("w", 1024), ("w", 16384))),
                 *(R("w", "h", 200, 0, 0, t, 1, 100) for t in (NEVER, 0)), *(R(e, "t", 48, 0, 0, t, 0, 100) for e, t in (("w", NEVER), ("s", 8), ("w", 8))),
                 *(R(e, "c", 8, 100000, 0, t, 0, 100) for e, t in (("w", NEVER), ("s", 0), ("w", 0)))]


def machine() -> str:
    return next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")


def measure(program: Path, samples: int, raw: Path) -> None:
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for r in PLAN if turn % 2 else reversed(PLAN):
                sample = f.run(program, r.text("v"))
                if sample is None or sample.output != g.totals(r.kept()):
                    fail(f"'{r.text('v')}' prints {sample.output[:200] if sample else 'nothing'!r}")
                if turn:
                    table.writerow([turn, r.text("v"), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print(f"measured on {machine()}: {len(PLAN)} requests, one warm-up and {samples} rounds, every output compared; none stopped or skipped")
    table_of(raw)


def table_of(raw: Path) -> None:
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    print("request | elapsed ms, median (range) | allocated MB")
    for request, rows in ((r.text("v"), groups[r.text("v")]) for r in PLAN):
        print(f"{request} | {g.b.spread([1000 * float(row['elapsed s']) for row in rows])} | {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


def memory(marked: Path) -> None:
    print("live bytes in MB. `any` is the most that any collection found, a lower bound; the others are exact at the boundary")
    print("request | changes after limit | choices waiting then, or most | kept rounds: at their end, any | rounds from the root: at their beginning, any")
    for r in MEMORY:
        seen = inside(marked, r, "v", g.totals(r.kept()))
        mb = lambda n: f"{n / 1e6:.2f}"
        print(f"{r.text('v')} | {'never' if seen.changed_at is None else seen.changed_at} | {max(seen.waiting)} | {mb(seen.kept_marks)}, {mb(seen.kept_most)} | " +
              ("" if seen.changed_at is None else f"{mb(seen.root_marks)}, {mb(seen.root_most)}"), flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Faults: one change each in Switch.agda, and the module whose proof must fail

FAULTS: Final = [
    ("it changes at the threshold, not above it", "exceeds zero    (_ ∷ _)  = true", "exceeds zero    (_ ∷ _)  = true\nexceeds (suc zero) (_ ∷ _) = true", "Agreement"),
    ("the round from the root isn't silent", "item′ (Again.before n 0) δ", "item′ (Again.within (n + 1)) δ", "Agreement"),
    ("the restart takes the new limit for a completed one", "item′ (Again.before n 0) δ", "item′ (Again.before (n + 1) 0) δ", "Agreement"),
    ("the limit isn't recorded while it keeps", "turn false n x vs ws = state (n + 1) x", "turn false n x vs ws = state n x", "Agreement"),
    ("a full buffer is lost at the change", "(repeating (Again.state vs exhausted (item′", "(repeating (Again.state [] exhausted (item′", "Pauses"),
    ("it gives up at the change", "(repeating (Again.state vs exhausted (item′ (Again.before n 0) δ (build x) ∷ [])))", "(repeating (Again.state vs exhausted []))", "Agreement"),
    ("a kept round raises the limit by two", "Keep.raise 0 (Keep.state vs [] ws)", "Keep.raise 1 (Keep.state vs [] ws)", "Held")]


def fault(root: Path) -> None:
    file = root / "clients" / "CA17C" / "Switch.agda"
    text = file.read_text()
    shutil.copy(HERE / "cleap-agda.agda-lib", root)

    def agda(module: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(["agda", f"clients/CA17C/{module}.agda"], cwd=root, capture_output=True, text=True)

    for module in ("Agreement", "Pauses", "Held"):
        if agda(module).returncode != 0:
            fail(f"{module} isn't accepted without a fault")
    for name, old, new, module in FAULTS:
        if text.count(old) != 1:
            fail(f"the fault was not put in: {name}")
        file.write_text(text.replace(old, new))
        done = agda(module)
        found = re.search(rf"CA17C/(\w+)\.agda:(\d+)\.\S+ error: \[(\w+)\]", done.stdout)
        if done.returncode == 0 or not found or found[1] == "Switch":
            fail(f"not noticed: {name}\n{done.stdout[-500:]}")
        print(f"{name}: {found[3]} in {found[1]}, line {found[2]}", flush=True)


def main() -> None:
    samples, raw = 0, Path()
    match sys.argv[1:]:
        case ["check" | "memory" | "fault" as mode]:
            pass
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure" as mode, number, file] if number.isdigit() and int(number) >= 7:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `memory`, `fault`, `table <raw.csv>`, or `measure <samples, at least 7> <raw.csv>`")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca17c"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
        match mode:
            case "fault":
                fault(root)
            case "memory":
                memory(build(root, "Marked"))
            case _:
                program = build(root, "Main")
                check(program)
                if samples:
                    measure(program, samples, raw)
                else:
                    check_inside(build(root, "Marked"))


if __name__ == "__main__":
    main()
