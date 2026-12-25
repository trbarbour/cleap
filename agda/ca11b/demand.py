#!/usr/bin/env python3
"""Step CA11B: what a demand costs with the join that finishes both sides and with the one that waits
(doc/reports/REPORT-CA11B.md). Run by hand; the study's check covers agda/clients/CA11B and agda/test/refused/CA11B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11b/demand.py check'            the emitted code, the answers and the
                                                                forced work, against an account that shares no code; 2 minutes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11b/demand.py work'             the table of forced work
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11b/demand.py trial'            the runtime's own `join` made to wait, on
                                                                a copy: the reference must stay strict; 4 minutes and more
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11b/demand.py memory'           live memory as the tree grows, with the
                                                                status asked first, last and never; a minute
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11b/demand.py measure <samples> <raw.csv>'   the check, then the clock,
                                                                for about 15 minutes with 7 samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. How a
program is run and limited is step CA10F's own (agda/ca10f/run.py).
"""
import csv
import importlib.util
import platform
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)

Way = Literal["strict", "waiting"]
ENGINES: Final[dict[str, str]] = {"ls": "list, strict", "lw": "list, waiting", "ts": "trie, strict", "tw": "trie, waiting"}
CURRENT: Final = ("lr", "tr")           # the runtime's join of the copy that is tested, whatever it is
DEMANDS: Final[dict[str, str]] = {
    "s": "status", "f": "first", "v": "values, then status", "p": "status, then rendering", "a": "rendering, then status"}
SHAPES: Final[dict[str, str]] = {
    "F": "full", "E": "no answer", "e": "early", "l": "late", "L": "cut left", "R": "cut right", "t": "triangle", "u": "upTo"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11b: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. A tree is written here from its description and walked from left to right. The walk is a list of the
# nodes in the order in which any of the searches comes to them. All that a demand can do is to go a part of that way:
# the status goes to the first cut or to the end, and an answer to where that answer is.

Name = tuple[object, ...]


@dataclass(frozen=True)
class Choice:
    name: Name
    left: Callable[[], "Node"]
    right: Callable[[], "Node"]


@dataclass(frozen=True)
class Answer:
    numbers: tuple[int, ...]


Node = Choice | Answer | None           # None: a failure


def bushy(d: int, a: int, s: Name) -> Node:
    return Answer((a,)) if d == 0 else Choice(s, lambda: bushy(d - 1, 2 * a, (*s, 0)), lambda: bushy(d - 1, 2 * a + 1, (*s, 1)))


def barren(d: int, s: Name) -> Node:
    return None if d == 0 else Choice(s, lambda: barren(d - 1, (*s, 0)), lambda: barren(d - 1, (*s, 1)))


def overrun(k: int, s: Name) -> Node:
    return Answer((0,)) if k == 0 else Choice(s, lambda: overrun(k - 1, (*s, 0)), lambda: None)


def draw(m: int, whose: str, then: Callable[[int], Node], at: int = 0) -> Node:
    """`upTo m`: m, or a number up to m - 1. A draw that is made twice asks the same choices again."""
    return then(0) if m == 0 else Choice((whose, at), lambda: then(m), lambda: draw(m - 1, whose, then, at + 1))


def tree(shape: str, n: int) -> Node:
    match shape:
        case "F":
            return bushy(n + 1, 0, ())
        case "E":
            return barren(n + 1, ())
        case "e":
            return Choice((), lambda: Answer((0,)), lambda: bushy(n, 1, (1,)))
        case "l":
            return Choice((), lambda: barren(n, (0,)), lambda: Answer((1,)))
        case "L":
            return Choice((), lambda: overrun(n + 1, (0,)), lambda: bushy(n, 1, (1,)))
        case "R":
            return Choice((), lambda: bushy(n, 1, (0,)), lambda: overrun(n + 1, (1,)))
        case "u":
            return draw(n, "x", lambda x: Answer((x,)))
        case "t":
            return draw(n, "x", lambda x: draw(n, "x", lambda bound: draw(bound, "y", lambda y: Answer((x, y)))))
    fail(f"no such tree: {shape}")


@dataclass(frozen=True)
class Step:
    path: str
    numbers: tuple[int, ...] | None     # of an answer
    cut: bool


@cache
def walk(shape: str, n: int, fuel: int, whole_path: bool) -> tuple[Step, ...]:
    found: list[Step] = []
    todo: list[tuple[Node | Callable[[], Node], int, dict[Name, bool], str]] = [(tree(shape, n), fuel, {}, "")]
    while todo:
        node, left, past, path = todo.pop()
        if callable(node):
            node = node()
        if not isinstance(node, Choice):
            found.append(Step(path, node.numbers if node else None, False))
            continue
        decided = past.get(node.name)
        found.append(Step(path, None, decided is None and left == 0))
        side = (path + "L", path + "R") if whole_path or not path else (path, path)
        if decided is not None:
            todo.append((node.right, left, past, side[1]) if decided else (node.left, left, past, side[0]))
        elif left:
            todo.append((node.right, left - 1, {**past, node.name: True}, side[1]))
            todo.append((node.left, left - 1, {**past, node.name: False}, side[0]))
    return tuple(found)


def value(numbers: tuple[int, ...]) -> str:
    return str(numbers[0]) if len(numbers) == 1 else f"({numbers[0]},{numbers[1]})"


@dataclass(frozen=True)
class Request:
    demand: str
    k: int
    shape: str
    n: int
    fuel: int

    def text(self) -> str:
        return f"{self.demand} {self.k} {self.shape} {self.n} {self.fuel}"

    def label(self) -> str:
        what = DEMANDS[self.demand] + (f" {self.k}" if self.demand == "f" else "")
        return f"{SHAPES[self.shape]} {self.n}, fuel {self.fuel} | {what}"


@cache
def printed(q: Request) -> str:
    steps = walk(q.shape, q.n, q.fuel, False)
    answers = [s.numbers for s in steps if s.numbers is not None]
    status = "cut" if any(s.cut for s in steps) else "exhausted"
    shown = "".join(f"{value(a)} " for a in (answers[:q.k] if q.demand == "f" else answers))
    match q.demand:
        case "s":
            return status + "\n"
        case "f":
            return shown + ".\n"
        case "p":
            return f"{status} {shown}.\n"
        case "a":
            return f"{shown}{status}\n"
        case "v":
            h = 0
            for number in (x for a in answers for x in a):
                h = (h * 31 + number + 1) % 1000003
            return f"{h} {status}\n"
    fail(f"no such demand: {q.demand}")


def forced(q: Request, way: Way, whole_path: bool) -> tuple[list[str], list[str]]:
    """What is entered (`/`) and which answers are computed (`=`), up to the first piece of output and after it."""
    steps = walk(q.shape, q.n, q.fuel, whole_path)
    seen: list[str] = []
    gone = 0                            # so many nodes have been entered
    computed: set[int] = set()

    def go(to: int) -> None:
        nonlocal gone
        to = len(steps) if way == "strict" else to
        seen.extend("/" + s.path for s in steps[gone:to])
        gone = max(gone, to)

    def status() -> None:
        go(next((at + 1 for at, s in enumerate(steps) if s.cut), len(steps)))

    def answers(limit: int | None) -> Iterator[None]:
        """Stops after each answer, which has then been printed."""
        given = 0
        if limit != 0:
            for at, s in enumerate(steps):
                go(at + 1)
                if s.numbers is not None:
                    seen.append("=" + s.path)
                    computed.add(at)
                    given += 1
                    yield
                    if given == limit:
                        return

    def rest(work: Iterator[None]) -> None:
        for _ in work:
            pass

    pieces: list[Callable[[], object]]
    work = answers(q.k if q.demand == "f" else None)
    match q.demand:
        case "s":
            pieces = [status]
        case "v":
            pieces = [lambda: rest(work), status]
        case "p":
            pieces = [status, lambda: rest(work)]
        case "f":
            pieces = [lambda: next(work, None), lambda: rest(work)]
        case _:                         # without an answer, the first piece is the status
            pieces = [lambda: next(work, "none") == "none" and status(), lambda: rest(work), status]
    pieces[0]()
    first, seen = seen, []
    for piece in pieces[1:]:
        piece()
    return first, seen


@cache
def notes(q: Request, way: Way, whole_path: bool) -> tuple[list[str], list[str]]:
    """The two lines that agda/ca11b/Marked.agda writes. Each path is entered once, so with paths they show the order too."""
    before, after = forced(q, way, whole_path)
    return [f"{label}:{n}" for label, n in Counter(before).items()], [f"{label}:{n}" for label, n in Counter(after).items()]


# ---------------------------------------------------------------------------------------------------------------------
# Building, and what the compilers made of the joins

def copy(root: Path) -> None:
    for part in ("src", "clients", "ca11b"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    shutil.copy(HERE / "cleap-agda.agda-lib", root)


def build(root: Path, main: str, out: str, *flags: str) -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / out}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), f"{main}.agda"]
    done = subprocess.run(command, cwd=root / "ca11b", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{main} is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / out / main


SIGNATURES: Final = ("-ddump-dmd-signatures", "-ddump-to-file")      # what GHC finds out about demand; the code is the same


def join_of(code: Path, module: str, name: str) -> Way:
    """How a join was compiled: by Agda, which takes the outcomes apart or leaves that for later, and by GHC, which says
    of each argument that it is always used (1) or perhaps not (L). The two must agree."""
    text = (code / f"{module}.hs").read_text()
    body = re.search(rf"^du_{name}_\d+ v0 v1\n((?:  .*\n)+)", text, re.M)
    if body is None:
        fail(f"no {name} in the code of {module}")
    cases = re.findall(r"case coe (v[01]) of", body[1])
    agda = {("v0", "v1"): "strict", (): "waiting"}.get(tuple(cases))
    signature = re.search(rf"\.du_{name}_\d+: <(.)[^>]*><(.)[^>]*>$", (code / f"{module}.dump-dmd-signatures").read_text(), re.M)
    if signature is None:
        fail(f"GHC says nothing about {name} in {module}")
    ghc = {("1", "1"): "strict", ("L", "L"): "waiting"}.get(signature.groups())
    if agda is None or agda != ghc:
        fail(f"{module}.{name}: Agda's cases are {cases}, and GHC's signature is {signature[0]}")
    print(f"emitted: {module.replace('/', '.')}.{name} is {agda}; {signature[0].rsplit('.', 1)[1]}")
    return "strict" if agda == "strict" else "waiting"


def emitted(program: Path) -> Way:
    """Returns how the runtime's own join was compiled."""
    code = program.parent / "MAlonzo" / "Code"
    if join_of(code, "CA11B/Strict", "strictly") != "strict":
        fail("the reference isn't strict")
    if join_of(code, "CA10C/Postponed", "postpone") != "waiting":
        fail("the control that should wait doesn't")
    if "join" in (code / "CA11B/Strict.hs").read_text():
        fail("the reference uses the runtime's join")
    proofs = [m for m in ("CA11B/Agreement", "CA11B/Reference", "CA11B/Controls", "CA10J/Agreement", "Translated", "Cubical")
              if (code / m).exists() or (code / f"{m}.hs").exists()]
    if proofs:
        fail(f"proofs are compiled into the program: {proofs}")
    return join_of(code, "Kics/Runtime", "join")


# ---------------------------------------------------------------------------------------------------------------------
# Checking

def way(engine: str, runtime: Way) -> Way:
    return {"s": "strict", "w": "waiting", "r": runtime}[engine[1]]     # type: ignore[return-value]


def watched(program: Path, naming: str, engine: str, q: Request) -> tuple[str, list[list[str]]]:
    done = subprocess.run([str(program)], input=f"{naming}{engine} {q.text()}\n", capture_output=True, text=True)
    lines = done.stderr.splitlines()
    if done.returncode != 0 or len(lines) != 2:
        fail(f"'{engine} {q.text()}' fails: {done.stderr[-500:]}")
    return done.stdout, [line.split() for line in lines]


def compare(program: Path, engine: str, q: Request, runtime: Way, by_path: bool) -> None:
    output, lines = watched(program, "P" if by_path else "S", engine, q)
    if output != printed(q):
        fail(f"'{engine} {q.text()}' prints {output[:200]!r}; expected {printed(q)[:200]!r}")
    for part, got, expected in zip(("before", "after"), lines, notes(q, way(engine, runtime), by_path), strict=True):
        if got != expected:
            fail(f"'{engine} {q.text()}' forces {got[:40]} {part} its first output ends; expected {expected[:40]}")


def small() -> list[Request]:
    cases = [(shape, n, fuel) for shape in "FEelLR" for n in range(4) for fuel in range(n + 4)]
    cases += [(shape, n, fuel) for shape in "tu" for n in range(4) for fuel in range(n + 3)]
    asked = [("s", 0), ("f", 0), ("f", 1), ("f", 2), ("f", 5), ("v", 0), ("p", 0), ("a", 0)]
    return [Request(demand, k, *case) for case in cases for demand, k in asked]


def check_work(program: Path, runtime: Way, large: list[Request]) -> None:
    work = [(engine, q, True) for q in small() for engine in (*ENGINES, *CURRENT)]
    work += [(engine, q, False) for q in large for engine in (*ENGINES, *CURRENT) if not (q.shape == "u" and engine[0] == "l" and q.n > 600)]
    for engine, q, by_path in work:         # the account first, since threads would only wait for one another there
        notes(q, way(engine, runtime), by_path)
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda item: compare(program, item[0], item[1], runtime, item[2]), work))
    print(f"work: {len(work)} runs printed what was expected and forced it in the order that was expected; "
          f"the runtime's own join was taken to be {runtime}")


def check_model(program: Path) -> None:
    """The model that CA11B.Work's theorems speak of, against the same account."""
    done = 0
    for shape in SHAPES:
        for n in (0, 1, 3, 7):
            for fuel in (0, n, n + 1, n + 3):
                for k in (0, 1, 3):
                    counts = [sum(x[0] == "/" for part in forced(Request(d, k, shape, n, fuel), "waiting", False) for x in part) for d in "sfv"]
                    given = subprocess.run([str(program)], input=f"ls m {k} {shape} {n} {fuel}\n", capture_output=True, text=True, check=True)
                    if given.stdout.split() != [str(c) for c in counts]:
                        fail(f"the model gives {given.stdout.strip()} for {shape} {n} {fuel}, k = {k}; expected {counts}")
                    done += 1
    print(f"model: {done} requests cost in CA11B.Work what they cost in the account")


# ---------------------------------------------------------------------------------------------------------------------
# The table of work, and the clock

def asked() -> list[Request]:
    d = 17                              # 131,072 leaves on the expensive side
    want = {"L": "sfvp", "R": "sfvp", "e": "sfvp", "l": "sfv", "E": "sfv", "F": "sfvp"}
    some = [Request(demand, 1 if demand == "f" else 0, shape, d, d + 1) for shape, demands in want.items() for demand in demands]
    some += [Request("f", 1000, "e", d, d + 1), Request("f", 65536, "F", d - 1, d)]
    for shape, n, fuel in (("t", 128, 129), ("t", 128, 64), ("u", 1500, 1500), ("u", 1500, 750)):
        some += [Request(demand, 1 if demand == "f" else 0, shape, n, fuel) for demand in "sfvp"]
    return some


def table(requests: list[Request]) -> None:
    print("tree | demand | nodes entered, strict | before the first output, waiting | in all, waiting")
    for q in requests:
        nodes = [[sum(x[0] == "/" for x in part) for part in forced(q, w, False)] for w in ("strict", "waiting")]
        print(f"{q.label()} | {sum(nodes[0])} | {nodes[1][0]} | {sum(nodes[1])}")


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.1f} ({min(values):.1f}-{max(values):.1f})"


def measure(program: Path, samples: int, raw: Path) -> None:
    requests = asked()
    calibrated = [q for q in requests if q.demand == "v"]       # the runtime's own join too, beside the reference
    runs = [(q, engine) for q in requests for engine in ENGINES] + [(q, engine) for q in calibrated for engine in CURRENT]
    want = {q: printed(q) for q in requests}
    taken: dict[tuple[Request, str], list[f.Sample]] = {key: [] for key in runs}
    stopped: set[tuple[Request, str]] = set()
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}")
    print(f"limits: {f.TIME_LIMIT:.0f} s, heap {f.MEMORY_LIMIT}; one warm-up, then {samples} rounds, each in the other direction than the one before")
    with raw.open("w", newline="") as file:
        rows = csv.writer(file, lineterminator="\n")
        rows.writerow(["round", "engine", "demand", "k", "tree", "n", "fuel", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):
            # Engines of one request run one after another, and which comes first changes from round to round.
            order = [(q, e) for q in requests for e in [*list(ENGINES)[turn % 4:], *list(ENGINES)[:turn % 4], *CURRENT] if (q, e) in taken]
            for q, engine in order if turn % 2 else reversed(order):
                if (q, engine) in stopped:
                    continue
                sample = f.run(program, f"{engine} {q.text()}")
                if sample is None:
                    stopped.add((q, engine))
                    rows.writerow([turn, engine, *vars(q).values(), "censored", "", "", ""])
                    continue
                if sample.output != want[q]:
                    fail(f"'{engine} {q.text()}' prints {sample.output[:200]!r}")
                if turn:
                    taken[q, engine].append(sample)
                    rows.writerow([turn, engine, *vars(q).values(), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
            print(f"round {turn} of {samples} done", file=sys.stderr, flush=True)
    print("tree | demand | search | elapsed ms: median (range) | cpu ms: median (range) | allocated MB | held MB | peak live MB, an untimed run")
    for q, engine in runs:
        name = ENGINES.get(engine, "list, the runtime's" if engine == "lr" else "trie, the runtime's")
        if (q, engine) in stopped:
            print(f"{q.label()} | {name} | censored")
            continue
        some = taken[q, engine]
        seen = f.run(program, f"{engine} {q.text()}", f.OFTEN) if engine in ENGINES else None
        print(f"{q.label()} | {name} | {spread([1000 * s.elapsed for s in some])} | {spread([1000 * s.cpu for s in some])} | "
              f"{statistics.median(s.allocated for s in some):.2f} | {max(s.held for s in some):.1f} | {f'{seen.live:.2f}' if seen else '-'}", flush=True)


def memory(program: Path) -> None:
    """Peak live memory on `full`, whose number of choices doubles from row to row."""
    asked_for = {"status, then rendering": "p", "values, then status": "v", "all answers, never the status": "f"}
    print("full | search | " + " | ".join(asked_for) + "   (peak live MB)")
    for d in range(13, 18):
        for engine, name in ENGINES.items():
            seen: list[str] = []
            for demand in asked_for.values():
                q = Request(demand, 2 ** (d + 1) + 1 if demand == "f" else 0, "F", d, d + 1)     # more than there are
                sample = f.run(program, f"{engine} {q.text()}", f.OFTEN)
                if sample is None or sample.output != printed(q):
                    fail(f"'{engine} {q.text()}' was stopped, or prints something else")
                seen.append(f"{sample.live:.2f}")
            print(f"{d} | {name} | " + " | ".join(seen), flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# The trial of the change

CORE: Final = "{-# OPTIONS --safe --cubical-compatible #-}"


def patched(root: Path, patch: str) -> None:
    done = subprocess.run(["patch", "-p1", "--fuzz=0", "-i", str(HERE / "ca11b" / patch)], cwd=root, capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{patch} can't be applied: {done.stdout}{done.stderr}")


def everything(root: Path) -> int:
    """All modules in the core's mode, accepted together."""
    modules = [str(file.relative_to(root / part).with_suffix("")).replace("/", ".") for part in ("src", "clients")
               for file in sorted((root / part).rglob("*.agda")) if file.read_text().splitlines()[0] == CORE and file.stem != "Everything"]
    (root / "clients" / "Everything.agda").write_text(f"{CORE}\nmodule Everything where\n" + "".join(f"import {m}\n" for m in modules))
    accepted, said = f.agda(root, "clients/Everything.agda")
    if not accepted:
        fail(f"a module isn't accepted: {said[-3000:]}")
    return len(modules)


def trial(root: Path) -> None:
    for part in ("ca10b", "ca10j", "test"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    before = emitted(build(root, "Marked", "before", *SIGNATURES))
    if before != "strict":
        fail("the runtime's join waits already; there is nothing to try")
    for patch, expected in (("1-freeze.patch", "strict"), ("2-join.patch", "waiting")):
        patched(root, patch)
        print(f"{patch}: {everything(root)} modules in the core's mode are accepted", flush=True)
        program = build(root, "Marked", "after", *SIGNATURES)
        now = emitted(program)
        if now != expected:
            fail(f"after {patch} the runtime's join is {now}")
        check_work(program, now, [])
    print("trial: the runtime's join waits now, and the reference is as strict as before")


def main() -> None:
    match sys.argv[1:]:
        case ["check"] | ["work"] | ["trial"] | ["memory"]:
            samples, raw = 0, Path()
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            samples, raw = int(number), Path(file).resolve()
        case _:
            fail("give `check`, `work`, `trial`, `memory`, or `measure` with <samples, at least 5> <raw.csv>")
    if sys.argv[1] == "work":
        table(asked())
        return
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        copy(root)
        if sys.argv[1] == "trial":
            trial(root)
            return
        if sys.argv[1] == "memory":
            memory(build(root, "Main", "out"))
            return
        program = build(root, "Marked", "marked", *SIGNATURES)
        runtime = emitted(program)
        check_work(program, runtime, asked())
        timed = build(root, "Main", "out")
        check_model(timed)
        if samples:
            measure(timed, samples, raw)


if __name__ == "__main__":
    main()
