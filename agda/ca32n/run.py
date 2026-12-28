#!/usr/bin/env python3
"""Step CA32N: CA31N's shelf with a limit for nodes, compiled, checked against an account that shares no code with it, counted and
measured (doc/reports/REPORT-CA32N.md). Run by hand; the study's check covers agda/clients/CA32N and agda/test/refused/CA32N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32n/run.py check'                 replies, notes and the shelf after each step
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32n/run.py count'                 nodes that are visited for the shelf (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32n/run.py fault'                 wrong programs; the check must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32n/run.py memory'                bytes of kept summaries, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32n/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca32n/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The replies
are told by the accounts of CA29M and CA30N, and the keys of a tree by CA31N's. The shelf and its three limits are told here.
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
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]


def landed(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
earlier: Final = landed("ca31n")                           # its calls, its names and the keys of each tree
alone, places, Call = earlier.alone, earlier.places, earlier.Call
BIG: Final = places.BIG


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32n: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

SETTLE: Final = "!"
type Step = object                                          # a `Call` of CA31N, or SETTLE


@dataclass(frozen=True)
class Sequence:
    most: int
    keys: int
    nodes: int
    steps: tuple[Step, ...]

    def text(self) -> str:
        return "\n".join([f"{self.most} {self.keys} {self.nodes}", *(s if s == SETTLE else s.text() for s in self.steps)])


@dataclass(frozen=True)
class Entry:
    label: tuple[object, ...]
    keys: int
    nodes: int
    promise: bool = False


def label_of(c: Call) -> tuple[object, ...]:
    return c.query, c.p, c.n, earlier.past_of(c)


@cache
def size(label: tuple[object, ...]) -> tuple[int, int]:
    """The keys and the nodes that the fuel can reach, from the tree and not from what a search visits"""
    query, p, n, past = label
    return earlier.key_number(*label), len(places.visits.nodes(places.both(query, p)[1], dict(past), n))


def trimmed(s: Sequence, shelf: list[Entry]) -> list[Entry]:
    kept: list[Entry] = []
    for e in shelf:
        if len(kept) < s.most and sum(k.keys for k in kept) + e.keys <= s.keys and sum(k.nodes for k in kept) + e.nodes <= s.nodes:
            kept.append(e)
    return kept


def expected(s: Sequence) -> str:
    shelf: list[Entry] = []                                 # the last one used comes first
    lines = []
    for step in s.steps:
        if step == SETTLE:
            cost = sum(min(e.nodes, size(e.label)[1]) for e in shelf if e.promise)
            shelf = [Entry(e.label, *size(e.label)) for e in shelf if not e.promise or size(e.label)[1] <= e.nodes]
            lines.append(f"settled {cost} {totals(shelf)}\n")
            continue
        c, label = step, label_of(step)
        keys, nodes = size(label)
        hit = next((e for e in shelf if e.label == label and not e.promise), None)
        others = [e for e in shelf if e.label != label]
        prepared, found = 0, hit is not None
        if hit:
            shelf = [hit, *others]
        elif c.prepare == "a":
            prepared, found = min(nodes, c.keys), nodes <= c.keys
            if found:
                shelf = trimmed(s, [Entry(label, keys, nodes), *others])
        elif c.prepare == "f":
            shelf = trimmed(s, [Entry(label, c.keys, c.keys, True), *others])
        lines.append((f"{'hit' if hit else 'miss'} {prepared} {totals(shelf)} | " if c.demand in "oht" else "") + reply(c, found))
    return "".join(lines)


def totals(shelf: list[Entry]) -> str:
    return f"{len(shelf)} {sum(e.keys for e in shelf)} {sum(e.nodes for e in shelf)}"


@cache
def reply(c: Call, carried: bool) -> str:
    """What CA31N's account says that the call prints, after its own notes about the shelf"""
    if carried:                                             # a call that finds a summary, however it came there
        pair = earlier.Sequence(9, BIG, (replace(c, prepare="a", keys=BIG, demand="1"), c))
    else:
        pair = earlier.Sequence(0, 0, (replace(c, prepare="k", demand="1"), replace(c, prepare="k")))
    return earlier.run(pair)[0][1].split(" | ", 1)[-1]


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path, *flags: str) -> Path:
    if not (root / "src").exists():
        for part in ("src", "clients", "ca32n"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca32n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


# Written by hand from the meaning of the requests, not from a run. In `n` with p = 1 the second tree has 31 nodes and four keys.
CARRIED: Final = "+16/31 +8/16 -8 +8/16 -8 -16 end\n"
BY_HAND: Final = {
    "2 99 99\nanno 1 9 99 99 31\nanno 1 9 99 99 0\n": f"miss 31 1 4 31 | {CARRIED}hit 0 1 4 31 | {CARRIED}",
    "2 99 30\nanno 1 9 99 99 31\nknno 1 9 99 0 0\n": f"miss 31 0 0 0 | {CARRIED}miss 0 0 0 0 | =!0 end\n",
    "2 99 99\nfnno 1 9 99 99 40\n!\nknno 1 9 99 99 0\n": f"miss 0 1 40 40 | =31 +8/16 -8 +8/16 -8 +16/31 -16 end\nsettled 31 1 4 31\nhit 0 1 4 31 | {CARRIED}",
    "2 99 99\nfnno 1 9 99 0 30\n!": "miss 0 1 30 30 | =!0 end\nsettled 30 0 0 0\n", "2 99 99\nfnno 1 9 99 0 100\n!": "miss 0 0 0 0 | =!0 end\nsettled 0 0 0 0\n",
    "2 99 99": "", "2 99 99\n!": "settled 0 0 0 0\n", "2 99": "not a request\n", "2 99 99\n!!": "not a request\n", "2 99 99\nxnno 1 9 99 99 1": "not a request\n",
    "2 99 99\nanno 1 9 99 99": "not a request\n", "2 99 99\nanno 1 9 99 99 31\nfoo": "not a request\n"}


@cache
def sequences() -> tuple[Sequence, ...]:
    """Short sequences over few names, so that labels come again. The decisions and the fuel change under a name."""
    draw = random.Random(32)
    found = []
    for _ in range(1500):
        names = [(draw.choice("lcterdnyoz"), draw.randrange(3)) for _ in range(draw.choice((1, 2, 2, 3)))]
        steps: list[Step] = []
        for _ in range(draw.randrange(2, 9)):
            if draw.randrange(4) == 0:
                steps.append(SETTLE)
            q, p = draw.choice(names)
            n, before = draw.choice((2, 4, 9, 9, 9)), draw.choice("nnn01")
            nodes = places.account(q, p, n, before).keys
            steps.append(Call(q, p, n, draw.choice("kaafff"), draw.choice("ooohts1"), before, draw.choice((0, 2, BIG, BIG)), draw.choice((0, nodes, nodes + 5, BIG, BIG)),
                              draw.choice((0, max(0, nodes - 1), nodes, nodes + 3, nodes + 3, BIG))))
        found.append(Sequence(draw.choice((0, 1, 2, 3, 9)), draw.choice((2, 4, 40, BIG, BIG)), draw.choice((0, 7, 31, 40, 70, BIG)), tuple(steps)))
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
    lines = Counter(line.split(" ")[0] for s in sequences() for line in expected(replace(s, steps=tuple(x if x == SETTLE else replace(x, demand="h") for x in s.steps))).splitlines())
    print(f"compared: {len(sequences())} sequences with {lines['hit'] + lines['miss']} calls, {lines['hit']} served from the shelf, and {lines['settled']} settlings; "
          f"{len(BY_HAND)} with results written by hand; none differs", flush=True)


FAULTS: Final = (
    ("the nodes have no limit", (("(less-if-fits (nodes-of e) n) most k n e S\n", "(just n) most k n e S\n"),)),
    ("the keys have no limit", (("(less-if-fits (keys-of e) k)", "(just k)"),)),
    ("what doesn't fit ends the shelf", (("keeping _         _         most k n e S = trim (suc most) k n S", "keeping _         _         most k n e S = []"),)),
    ("a promise is charged nothing", (("nodes-of (promised _ w) = w", "nodes-of (promised _ w) = 0"),)),
    ("a promise stays beside the summary that takes its place", (("this-promise         (yes _) w S = nothing , S", "this-promise {y = y} (yes _) w S = nothing , promised y w ∷ S"),)),
    ("a broken promise costs nothing", (("instead (nothing , v) (S′ , c) = S′ , v + c", "instead (nothing , v) (S′ , c) = S′ , c"),)),
    ("a promise is written and the label forgotten", (("put m (promised (Call.about c) w) S′", "S′"),)),
    ("a summary that is used isn't taken from its old place", (("this-one         (yes refl) f S = just f , S", "this-one {x} (yes refl) f S = just f , kept x f ∷ S"),)),
)


def faults(directory: Path) -> None:
    right = directory / "right"
    if found := wrong(build(right)):
        fail(f"nothing is changed, and {len(found)} sequences differ, first {found[0]}")
    print("nothing is changed: 0 sequences differ", flush=True)

    def one(k: int) -> tuple[bool, str]:
        name, changes = FAULTS[k]
        root = shutil.copytree(right, directory / str(k))
        source = root / "clients" / "CA32N" / "Shelf.agda"
        text = source.read_text()
        for part, instead in changes:
            if text.count(part) != 1:
                fail(f"the part to change isn't there once: {part}")
            text = text.replace(part, instead)
        source.write_text(text)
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
# Which nodes are visited for the shelf. GHC counts how often `survey` begins at a node.

SHAPES: Final[dict[str, tuple[str, int, int]]] = earlier.SHAPES
TIMES: Final = 20


def asks(shape: str, prepare: str, demand: str, work: int = BIG, **other: object) -> Call:
    return Call(*SHAPES[shape], prepare, demand, keys=work, **other)


def nodes_of(shape: str) -> int:
    return size(label_of(asks(shape, "k", "1")))[1]


def ways(shape: str, demand: str) -> dict[str, tuple[Step, ...]]:
    """One label again and again"""
    call = lambda prepare: asks(shape, prepare, demand, nodes_of(shape))
    return {"keeps nothing": (call("k"),) * TIMES,
            "at once": (call("a"),) * TIMES,
            "promised, never settled": (call("f"),) * TIMES,
            "promised, settled after the first": (call("f"), SETTLE, *(call("k"),) * (TIMES - 1))}


def limited(shape: str, demand: str, room: Literal["enough", "one node short"]) -> Sequence:
    return Sequence(9, BIG, nodes_of(shape) - (room == "one node short"), ways(shape, demand)["at once"])


def count(root: Path) -> None:
    program = build(root, "-fhpc")
    mix = (root / "ca32n" / ".hpc" / "MAlonzo.Code.CA28M.Work.mix").read_text()
    boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
    begins = next(k for k, box in enumerate(boxes) if re.fullmatch(r'TopLevelBox \["du_survey_\d+"\]', box))

    def surveyed(s: Sequence) -> int:
        with tempfile.TemporaryDirectory(dir=root) as name:
            done = subprocess.run([str(program)], input=s.text(), cwd=name, capture_output=True, text=True, check=True)
            if done.stdout != expected(s):
                fail(f"{s.text()!r} differs")
            found = re.search(r'TixModule "MAlonzo\.Code\.CA28M\.Work" \d+ \d+ \[([^\]]*)\]', (Path(name) / "Main.tix").read_text())
            return int(found[1].split(",")[begins]) if found else 0

    def line(shape: str) -> str:
        n = nodes_of(shape)
        first = lambda prepare, room=BIG: surveyed(Sequence(9, BIG, room, (asks(shape, prepare, "1"),)))
        cells = [first("a"), first("a", n - 1), first("f"), first("f", n - 1), *(surveyed(Sequence(9, BIG, BIG, w)) for w in ways(shape, "1").values())]
        return f"{shape} | {size(label_of(asks(shape, 'k', '1')))[0]} | {n} | " + " | ".join(map(str, cells))
    print(f"nodes visited to find keys: for one call that asks for the first pair, and for {TIMES} of them")
    print("trees | keys | nodes | at once | at once, too large | promised | promised, too large | " + " | ".join(f"{TIMES}: {w}" for w in ways("woven 6", "1")))
    with ThreadPoolExecutor(4) as pool:
        for text in pool.map(line, SHAPES):
            print(text, flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Bytes and times

def memory(program: Path) -> None:
    """Live bytes at the end of a sequence that keeps k summaries, less those of the same sequence without room. The fuel tells the labels apart."""
    print("live MB, sampled at small collections (-G1 -A256k -F0.1); k labels that differ in their fuel, each with all nodes")
    print("trees | k | nodes charged | no room | all kept | bytes for a node")
    for shape in SHAPES:
        query, p, n = SHAPES[shape]
        for k in (1, 8):
            calls = tuple(Call(query, p, n + j, "a", "1") for j in range(k))
            total = sum(size(label_of(c))[1] for c in calls)
            # A last call without keys looks through the whole shelf, and its reply is long enough to be sampled.
            end = Call(query, p, n + k, "k", "s")
            live = [float(places.b.peak(program, s.text(), expected(s), "-G1", "-A256k", "-F0.1")[1]["max_bytes_used"])
                    for s in (Sequence(most, BIG, BIG, (*calls, end, *calls[:1])) for most in (0, k))]
            print(f"{shape} | {k} | {total} | {live[0] / 1e6:.2f} | {live[1] / 1e6:.2f} | {(live[1] - live[0]) / total:.0f}", flush=True)


PLAN: Final[dict[tuple[str, str, str], Sequence]] = {
    ("startup", "", ""): Sequence(0, 0, 0, ()),
    **{(shape, way, demand): Sequence(9, BIG, BIG, steps) for shape in SHAPES for demand in "1s" for way, steps in ways(shape, demand).items()},
    **{(shape, "at once, one node short", demand): limited(shape, demand, "one node short") for shape in SHAPES for demand in "1s"}}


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
    earlier.table_of(raw)


def main() -> None:
    match sys.argv[1:]:
        case ["table", file]:
            earlier.table_of(Path(file))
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
