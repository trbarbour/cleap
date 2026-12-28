#!/usr/bin/env python3
"""Step CA31N: summaries that are kept from call to call, compiled, checked against an account that shares no code with it, counted and
measured (doc/reports/REPORT-CA31N.md). Run by hand; the study's check covers agda/clients/CA31N and agda/test/refused/CA31N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31n/run.py check'                 replies, notes and the shelf after each call
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31n/run.py count'                 visits and compared keys (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31n/run.py fault'                 wrong programs; the check must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31n/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31n/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca31n/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The pairs and
records of one call are told by CA29M's account and what happens to them by CA30N's. The shelf is told here.
"""
import csv
import importlib.util
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from functools import cache
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]


def landed(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
alone: Final = landed("ca30n")                             # one call, with its notes
places: Final = alone.places                               # the ways, the pairs and the records of each scope
BIG: Final = places.BIG


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31n: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

@dataclass(frozen=True)
class Call:
    query: str
    p: int
    n: int
    prepare: str = "a"         # k: keep nothing, a: find the keys at once, f: find them for later
    demand: str = "o"
    before: str = "n"
    room: int = BIG            # places and work of the call itself
    work: int = BIG
    keys: int = BIG            # work for keys that the shelf may get

    def text(self) -> str:
        return f"{self.prepare}{self.query}{self.before}{self.demand} {self.p} {self.n} {self.room} {self.work} {self.keys}"


@dataclass(frozen=True)
class Sequence:
    most: int
    room: int
    calls: tuple[Call, ...]

    def text(self) -> str:
        return "\n".join([f"{self.most} {self.room}", *(c.text() for c in self.calls)])


def past_of(c: Call) -> tuple[tuple[object, bool], ...]:
    first = places.both(c.query, c.p)[0]
    return () if c.before == "n" or not first[0][0] else ((first[0][0][0][0], c.before == "1"),)


@cache
def key_number(query: str, p: int, n: int, past: tuple[tuple[object, bool], ...]) -> int:
    """How many keys the part of the second tree has that the fuel can reach"""
    second = places.both(query, p)[1]
    reached = places.visits.nodes(second, dict(past), n)
    return len({steps[k][0] for steps, _ in second for k in range(len(steps)) if steps[:k] in reached})


def run(s: Sequence) -> tuple[list[str], list[tuple[bool, int, int]]]:
    """What is printed, and for each call: from the shelf or not, the visits for keys, and the call's own visits before its first pair"""
    shelf: list[tuple[object, int]] = []                    # what for, and how many keys; the last one used comes first
    lines, seen = [], []
    for c in s.calls:
        a = places.account(c.query, c.p, c.n, c.before)
        label = (c.query, c.p, c.n, past_of(c))
        hit = next((x for x in shelf if x[0] == label), None)
        prepared, found = 0, hit is not None
        if hit:
            shelf = [hit, *(x for x in shelf if x is not hit)]
        elif c.prepare != "k":
            prepared, found = min(a.keys, c.keys), a.keys <= c.keys
            if found:
                kept: list[tuple[object, int]] = []
                for x in [(label, key_number(*label)), *shelf]:
                    if len(kept) < s.most and sum(k for _, k in kept) + x[1] <= s.room:
                        kept.append(x)
                shelf = kept
        carried = bool(hit) or (c.prepare == "a" and found)
        request = places.Request("r" if carried else "n", c.query, c.p, c.n, c.room, c.work, c.before, c.demand)
        reply = alone.expected(request)
        if c.demand == "t":                                 # CA30N's program adds a decision of its own to each call
            reply = " ".join(part[:-len(tail)] if ":" in part and (tail := "1" + "".join(str(int(b)) for _, b in past_of(c))) else part for part in reply.split(" "))
            reply = " ".join(part + "".join(str(int(b)) for _, b in past_of(c)) if ":" in part else part for part in reply.split(" "))
        about = f"{'hit' if hit else 'miss'} {prepared} {len(shelf)} {sum(k for _, k in shelf)} | " if c.demand in "oht" else ""
        lines.append(about + reply)
        seen.append((bool(hit), prepared, alone.sums(a, c.room, c.work, carried)[2]))
    return lines, seen


def expected(s: Sequence) -> str:
    return "".join(run(s)[0])


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    if not (root / "src").exists():
        for part in ("src", "clients", "ca31n"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca31n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


# Written by hand from the meaning of the requests, not from a run. In `n` with p = 1 the second tree has 31 nodes and
# sixteen answers, so four keys, one for each level.
BY_HAND: Final = {
    "2 99\nanno 1 9 99 99 31\nanno 1 9 99 99 0\n": "miss 31 1 4 | +16/31 +8/16 -8 +8/16 -8 -16 end\nhit 0 1 4 | +16/31 +8/16 -8 +8/16 -8 -16 end\n",
    "2 99\nfnno 1 9 99 99 31\nknno 1 9 99 0 0\n": "miss 31 1 4 | =31 +8/16 -8 +8/16 -8 +16/31 -16 end\nhit 0 1 4 | end\n",
    "0 99\nanno 1 9 99 99 31\nknno 1 9 99 0 0\n": "miss 31 0 0 | +16/31 +8/16 -8 +8/16 -8 -16 end\nmiss 0 0 0 | =!0 end\n",
    "2 3\nanno 1 9 99 99 31": "miss 31 0 0 | +16/31 +8/16 -8 +8/16 -8 -16 end\n",
    "2 99\nanno 1 9 99 99 30": "miss 30 0 0 | =31 +8/16 -8 +8/16 -8 +16/31 -16 end\n",
    "2 99": "", "2": "not a request\n", "2 99\nxnno 1 9 99 99 1": "not a request\n", "2 99\nanno 1 9 99 99": "not a request\n", "2 99\nanxo 1 9 99 99 1": "not a request\n",
    "2 99\nannz 1 9 99 99 1": "not a request\n", "2 99\naxno 1 9 99 99 1": "not a request\n", "2 99\nanno 1 9 99 99 31\nfoo": "not a request\n"}


@cache
def sequences() -> tuple[Sequence, ...]:
    """Short sequences over few names, so that labels come again. The decisions and the fuel change under a name."""
    draw = random.Random(31)
    found = []
    for _ in range(1500):
        names = [(draw.choice("lcterdnyoz"), draw.randrange(3)) for _ in range(draw.choice((1, 2, 2, 3)))]
        calls = []
        for _ in range(draw.randrange(2, 9)):
            q, p = draw.choice(names)
            n, before = draw.choice((2, 4, 9, 9, 9)), draw.choice("nnn01")
            a = places.account(q, p, n, before)
            calls.append(Call(q, p, n, draw.choice("kaaff"), draw.choice("ooohts1"), before, draw.choice((0, 2, BIG, BIG)), draw.choice((0, a.keys, a.keys + 5, BIG, BIG)),
                              draw.choice((0, max(0, a.keys - 1), a.keys, BIG, BIG, BIG))))
        found.append(Sequence(draw.choice((0, 1, 2, 3, 9)), draw.choice((0, 2, 4, 7, BIG, BIG)), tuple(calls)))
    return tuple(found)


def wrong(program: Path) -> list[str]:
    work = {s.text(): expected(s) for s in sequences()} | BY_HAND

    def differs(item: tuple[str, str]) -> str | None:
        sample = places.f.run(program, item[0])
        return None if sample is not None and sample.output == item[1] else f"{item[0]!r} prints {sample.output[:300] if sample else 'nothing'!r}; expected {item[1][:300]!r}"
    with ThreadPoolExecutor(4) as pool:
        return [d for d in pool.map(differs, work.items()) if d]


def check(program: Path) -> None:
    if found := wrong(program):
        fail(f"{len(found)} differ, first {found[0]}")
    calls = [(c, x) for s in sequences() for c, x in zip(s.calls, run(s)[1], strict=True)]
    print(f"compared: {len(sequences())} sequences with {len(calls)} calls, {sum(hit for _, (hit, _, _) in calls)} served from the shelf; "
          f"{sum(c.before != 'n' for c, _ in calls)} after a decision; {len(BY_HAND)} with results written by hand; none differs", flush=True)
    changed = Counter()
    for s in sequences():
        for one, two in zip(s.calls, s.calls[1:]):
            if (one.query, one.p) == (two.query, two.p):
                changed["the same label" if (one.n, past_of(one)) == (two.n, past_of(two)) else "another decision" if one.n == two.n else "other fuel"] += 1
    print("neighbours with the same name: " + ", ".join(f"{k} {v}" for k, v in sorted(changed.items())))


FAULTS: Final = (
    ("a summary is found by its name and fuel, whatever was decided", "Shelf", (("| yes _    | no f     = no λ e → f (cong Label.made e)", "| yes _    | no f     = yes (claimed _ _)"),
     ("module Shelves", "postulate claimed : {A : Set} (x y : A) → x ≡ y\n\nmodule Shelves"))),
    ("a summary that is used isn't taken from its old place", "Shelf", (("is-it         (yes refl) k S = just k , S", "is-it {x} (yes refl) k S = just k , summary x k ∷ S"),)),
    ("a summary that doesn't fit stays", "Shelf", (("keeping nothing     most room s S = trim (suc most) room S", "keeping nothing     most room s S = s ∷ trim most room S"),)),
    ("the number of summaries has no limit", "Shelf", (("  trim zero       room S       = []\n", "  trim zero       room []      = []\n  trim zero       room (s ∷ S) = keeping (less-or-not (its-size s) room) zero room s S\n"),
     ("keeping nothing     most room s S = trim (suc most) room S", "keeping nothing     most room s S = trim most room S"))),
    ("the first one that was kept goes first, and not the last one used", "Shelf", (("reply true 0 (serve-with c (just k)) , summary (Call.about c) k ∷ S′", "reply true 0 (serve-with c (just k)) , S"),)),
    ("keys for later cost nothing", "Shelf", (("reply false (snd b) (serve-with c nothing)", "reply false 0 (serve-with c nothing)"),)),
    ("visits that found no keys cost nothing", "Shelf", (("paid-for w nothing           = nothing , w", "paid-for w nothing           = nothing , 0"),)),
)


def faults(directory: Path) -> None:
    right = directory / "right"
    if found := wrong(build(right)):
        fail(f"nothing is changed, and {len(found)} sequences differ, first {found[0]}")
    print("nothing is changed: 0 sequences differ", flush=True)

    def one(k: int) -> tuple[bool, str]:
        name, module, changes = FAULTS[k]
        root = shutil.copytree(right, directory / str(k))
        source = root / "clients" / "CA31N" / f"{module}.agda"
        text = source.read_text()
        for part, instead in changes:
            if text.count(part) != 1:
                fail(f"the part to change isn't there once: {part}")
            text = text.replace(part, instead)
        source.write_text(text.replace("--safe ", "") if "postulate" in text else text)
        if "postulate" in text:                             # a module that isn't safe can't be imported by a safe one
            program = root / "clients" / "CA31N" / "Program.agda"
            program.write_text(program.read_text().replace("--safe ", ""))
        found = wrong(build(root))
        return bool(found), f"{name}: {len(found)} sequences differ" + (f", first {found[0]}" if found else ", NOT SEEN")
    with ThreadPoolExecutor(3) as pool:
        seen = []
        for noticed, line in pool.map(one, range(len(FAULTS))):
            print(line, flush=True)
            seen.append(noticed)
    if not all(seen):
        fail(f"{seen.count(False)} wrong programs aren't noticed")


# ---------------------------------------------------------------------------------------------------------------------
# What is paid before the first pair, and the keys that are compared

SHAPES: Final = {"nested 40": ("n", 40, 200), "loose 40": ("l", 40, 200), "captured 40": ("c", 40, 200), "triangle 60": ("t", 60, 200), "common-last 5": ("r", 5, 99), "woven 6": ("o", 6, 99)}
TIMES: Final = 20
WAYS: Final = {"keeps nothing": ("k", 9), "at once, shelf": ("a", 9), "at once, no shelf": ("a", 0), "for later, shelf": ("f", 9)}


def repeated(shape: str, way: str, demand: str, times: int = TIMES) -> Sequence:
    (query, p, n), (prepare, most) = SHAPES[shape], WAYS[way]
    return Sequence(most, BIG, (Call(query, p, n, prepare, demand),) * times)


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    mix = (root / "ca31n" / ".hpc" / "MAlonzo.Code.CA13I.Keys.mix").read_text()
    boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
    known = next(k for k, box in enumerate(boxes) if re.fullmatch(r'TopLevelBox \["d_known_\d+"\]', box))

    def compared(s: Sequence) -> int:
        with tempfile.TemporaryDirectory(dir=root) as name:
            done = subprocess.run([str(program)], input=s.text(), cwd=name, capture_output=True, text=True, check=True)
            if done.stdout != expected(s):
                fail(f"{s.text()!r} differs")
            found = re.search(r'TixModule "MAlonzo\.Code\.CA13I\.Keys" \d+ \d+ \[([^\]]*)\]', (Path(name) / "Main.tix").read_text())
            return int(found[1].split(",")[known]) if found else 0

    def line(shape: str) -> str:
        query, p, n = SHAPES[shape]
        a = places.account(query, p, n, "n")
        record = run(repeated(shape, "at once, shelf", "1", 2))[1][1][2]
        cells = [f"{compared(repeated(shape, way, '1'))}" for way in WAYS]
        return f"{shape} | {key_number(query, p, n, ())} | {a.keys} | {record} | " + " | ".join(cells)
    print(f"visits before the first pair, and calls of `known` in {TIMES} calls that ask for the first pair only")
    print("trees | keys | visits for them | visits for the record, with carried keys | " + " | ".join(WAYS))
    with ThreadPoolExecutor(4) as pool:
        for text in pool.map(line, SHAPES):
            print(text, flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

def alternating(shape: str, other: str, room: int, demand: str) -> Sequence:
    """Two names in turn, with room for both or for one"""
    one, two = (repeated(x, "at once, shelf", demand, 1).calls[0] for x in (shape, other))
    return Sequence(room, BIG, (one, two) * (TIMES // 2))


def decided(demand: str, change: bool) -> Sequence:
    call = Call(*SHAPES["captured 40"], "a", demand)
    return Sequence(1, BIG, (replace(call, before="0"), replace(call, before="1" if change else "0")) * (TIMES // 2))


PLAN: Final[dict[tuple[str, str, str], Sequence]] = {
    ("startup", "", ""): Sequence(0, 0, ()),
    **{(shape, way, demand): repeated(shape, way, demand) for shape in SHAPES for way in WAYS for demand in "1s"},
    **{("captured 40 and loose 40 in turn", f"room for {room}", demand): alternating("captured 40", "loose 40", room, demand) for room in (2, 1) for demand in "1s"},
    **{("captured 40 after a decision, one place", "the same" if not change else "the opposite in turn", demand): decided(demand, change) for change in (False, True) for demand in "1s"}}


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {name: expected(s) for name, s in PLAN.items()}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "trees", "way", "demand", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for name in PLAN if turn % 2 else reversed(PLAN):
                sample = places.f.run(program, PLAN[name].text())
                if sample is None or sample.output != wanted[name]:
                    fail(f"{name}: {sample.output[:200] if sample else 'stopped by a limit'!r}; expected {wanted[name][:200]!r}")
                if turn:
                    table.writerow([turn, *name, f"{sample.elapsed:.5f}", f"{sample.cpu:.5f}", f"{sample.allocated:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(PLAN)} sequences, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, ...], list[tuple[float, float]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["trees"], row["way"], row["demand"]), []).append((1000 * float(row["elapsed s"]), float(row["allocated MB"])))
    start = statistics.median(t for t, _ in timed.pop(("startup", "", "")))
    print(f"startup {start:.1f} ms, taken off. ms for a call in a sequence of {TIMES}: median (range); allocated MB for a call")
    print("trees | way | first pair | all pairs")
    for trees, way in dict.fromkeys((trees, way) for trees, way, _ in timed):
        cells = []
        for demand in "1s":
            rows = timed[trees, way, demand]
            times = [(t - start) / TIMES for t, _ in rows]
            cells.append(f"{statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}); {statistics.median(a for _, a in rows) / TIMES:.2f}")
        print(f"{trees} | {way} | " + " | ".join(cells))


def memory(program: Path) -> None:
    print(f"live MB, sampled at small collections (-G1 -A256k -F0.1), in {TIMES} calls\ntrees | way | first pair | all pairs")
    names = dict.fromkeys((trees, way) for trees, way, _ in PLAN if way)
    for trees, way in names:
        cells = [f"{float(places.b.peak(program, PLAN[trees, way, demand].text(), expected(PLAN[trees, way, demand]), '-G1', '-A256k', '-F0.1')[1]['max_bytes_used']) / 1e6:.2f}" for demand in "1s"]
        print(f"{trees} | {way} | " + " | ".join(cells), flush=True)


def main() -> None:
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["check" | "count" | "fault" | "memory" as command]:
            with tempfile.TemporaryDirectory() as name:
                match command:
                    case "check":
                        check(build(Path(name)))
                    case "count":
                        count(Path(name))
                    case "fault":
                        faults(Path(name))
                    case "memory":
                        memory(build(Path(name)))
        case ["measure", samples, file]:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name)), int(samples), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
