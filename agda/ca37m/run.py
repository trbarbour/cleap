#!/usr/bin/env python3
"""Step CA37M: which ends fit what was seen of a search, compiled (doc/reports/REPORT-CA37M.md). Run by hand; the study's check covers the
Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37m/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37m/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

The model here searches real trees, with the decisions of each path. It decides what a subtree is only when the search comes to it, so all
trees whose search is over after at most so many transitions are tried. It has no rule for ends or credits, and no notion of places.

1. For five first limits, all replies of up to 7 transitions, also those that no search gives: the client allows just the ends that some
   tree has, up to 11 transitions in all.
2. Some of these trees, and larger ones that are drawn, go through the compiled search itself. It gives the replies and the end that the model
   says, and the client allows each of these ends after each beginning.
3. The credit for pages is the most that any of these trees needs, with a stated end and without, and there is none just if there is no tree.
4. No proof is compiled in, and GHC counts how often places are left: once for each that the model reaches, and no more.
5. Time, allocation and live data for longer and longer beginnings. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from collections.abc import Iterator
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


y: Final = loaded("ca35m")                  # where pages stop along a whole trace, by its own count
b, m = y.x.w.b, y.x.w.m
Trace = tuple[bool, ...]
Pages = tuple[tuple[int, int], ...]         # answers and transitions, at most


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37m: {message}")


def word(begin: Trace) -> str:
    return "t" + "".join("01"[answer] for answer in begin)


# A search --------------------------------------------------------------------------------------------------------------------------
# A subtree is named by the way to it, a word of l and r. `shape` says what is there: "r" an answer, "f" a failure, or the name of a choice.

@dataclass(frozen=True)
class Subtree:
    limit: int
    way: str
    decided: tuple[tuple[int, str], ...]     # names of choices on this way, and the side


@dataclass(frozen=True)
class Search:
    now: tuple[Subtree, ...]
    waiting: tuple[tuple[int, Subtree], ...]          # the first one is the oldest

    def over(self) -> bool:
        return not self.now and not self.waiting


def goes(s: Search, shape: str) -> Search:
    """One transition. `shape` is what the subtree at the front turns out to be, and isn't looked at for a new round."""
    if not s.now:
        return Search(tuple(Subtree(0, t.way + side, (*t.decided, (name, side))) for name, t in s.waiting for side in "lr"), ())
    front, rest = s.now[0], s.now[1:]
    if shape in "rf":
        return Search(rest, s.waiting)
    name = int(shape)
    if sides := [side for decided, side in front.decided if decided == name]:
        return Search((Subtree(front.limit, front.way + sides[-1], front.decided), *rest), s.waiting)
    if not front.limit:
        return Search(rest, (*s.waiting, (name, front)))
    return Search((*(Subtree(front.limit - 1, front.way + side, (*front.decided, (name, side))) for side in "lr"), *rest), s.waiting)


Tree = dict[str, str]


def written(tree: Tree, way: str = "") -> str:
    """As the client reads it. Where the search doesn't come, there is a failure."""
    shape = tree.get(way, "f")
    return shape if shape in "rf" else shape + written(tree, way + "l") + written(tree, way + "r")


def every(first: int, most: int) -> Iterator[tuple[Trace, Tree]]:
    """The replies of all searches that are over after at most so many transitions, each with a tree for it."""
    def on(s: Search, trace: Trace, tree: Tree) -> Iterator[tuple[Trace, Tree]]:
        if s.over():
            yield trace, tree
        elif len(trace) + len(s.now) + 2 * len(s.waiting) <= most:
            if not s.now:
                yield from on(goes(s, ""), (*trace, False), tree)
                return
            front = s.now[0]
            old = [str(front.decided[0][0])] if front.decided else []
            for shape in ("r", "f", *old, str(len(front.decided))):
                yield from on(goes(s, shape), (*trace, shape == "r"), {**tree, front.way: shape})
    yield from on(Search((Subtree(first, "", ()),), ()), (), {})


def drawn(rng: random.Random, first: int, size: int) -> tuple[Trace, Tree]:
    s, trace, tree = Search((Subtree(first, "", ()),), ()), list[bool](), Tree()
    while not s.over():
        shape = ""
        if s.now:
            front = s.now[0]
            kinds = ["r", "f"] + ([str(rng.choice(front.decided)[0])] if front.decided else [])
            if len(tree) < size and len(front.decided) < 9:
                kinds += [str(len(front.decided))] * 6
            shape = tree[front.way] = rng.choice(kinds)
        s = goes(s, shape)
        trace.append(shape == "r")
    return tuple(trace), tree


def answers(program: Path, lines: list[str]) -> list[str]:
    out = subprocess.run([program], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True).stdout.splitlines()
    if len(out) != len(lines):
        fail(f"{len(out)} lines for {len(lines)} requests")
    return out


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------------

FIRSTS: Final = (0, 1, 2, 3, 7)
MOST: Final = 11


def ends(program: Path) -> dict[int, dict[Trace, Tree]]:
    known, work, seen = dict[int, dict[Trace, Tree]](), dict[str, str](), Counter[str]()
    searches = 0
    for first in FIRSTS:
        full = dict[Trace, Tree]()
        for trace, tree in every(first, MOST):
            searches += 1
            full.setdefault(trace, tree)
        known[first] = full
        fits = Counter((trace[:n], len(trace) - n) for trace in full for n in range(min(7, len(trace)) + 1))
        for n in range(8):
            for begin in product((False, True), repeat=n):
                can = "".join("1" if fits[begin, r] else "0" for r in range(MOST - n + 1))
                work[f"e {first} {word(begin)} {MOST - n}"] = can
                seen["replies of no search"] += "1" not in can
                seen["over, and nothing else"] += can[0] == "1" and "1" not in can[1:]
                seen["not over"] += can[0] == "0" and "1" in can
                seen["a gap behind an end"] += can.startswith("10") and "1" in can[1:]
                seen["the next one is possible"] += can[1] == "1"
                if n and re.search("10", can[1:]):
                    fail(f"{first} {begin}: {can} has a gap behind the first later end")
    for line, got in zip(work, answers(program, list(work)), strict=True):
        if got.split()[0] != work[line]:
            fail(f"{line}: prints {got!r}; expected {work[line]}")
    if min(seen.values()) < 5:
        fail(f"some case is rare: {dict(seen)}")
    print(f"ends: {searches} searches with {sum(map(len, known.values()))} different replies, and {len(work)} beginnings. The client allows just their ends; {dict(sorted(seen.items()))}")
    return known


def trees(program: Path, known: dict[int, dict[Trace, Tree]]) -> None:
    rng, work = random.Random(109), dict[str, str]()
    runs = [(first, trace, tree) for first, full in known.items() for trace, tree in rng.sample(sorted(full.items(), key=lambda x: x[0]), 60)]
    large = [(first, *drawn(rng, first, rng.randrange(5, 40))) for first in (*FIRSTS, 20) for _ in range(60)]
    for first, trace, tree in runs + large:
        digits = "".join("01"[answer] for answer in trace)
        work[f"t {first} {len(trace)} {written(tree)}"] = f"{digits} exhausted"
        if len(trace) > 1:
            work[f"t {first} {len(trace) - 1} {written(tree)}"] = f"{digits[:-1]} cut"
    asked = 0
    for first, trace, _ in large:
        for n in range(min(len(trace), 14) + 1):
            r = len(trace) - n
            work[f"e {first} {word(trace[:n])} {r}"] = "1"
            asked += 1
    for line, got in zip(work, answers(program, list(work)), strict=True):
        if (got.split()[0][-1] if line[0] == "e" else got) != work[line]:
            fail(f"{line}: prints {got!r}; expected {work[line]}")
    print(f"trees: {len(runs)} of these and {len(large)} larger ones, of up to {max(len(trace) for _, trace, _ in large)} transitions, give the same replies in the compiled search. "
          f"Their ends are allowed after {asked} beginnings")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def credits(program: Path, known: dict[int, dict[Trace, Tree]]) -> None:
    rng, work, seen = random.Random(113), dict[str, str](), Counter[str]()
    for first in FIRSTS[:4]:
        traces = list(known[first])
        for n in range(5):
            for begin in product((False, True), repeat=n):
                fit = [trace for trace in traces if trace[:n] == begin]
                for _ in range(4):
                    T = rng.randrange(n + 1)
                    # The pages end where all these searches can be seen to their end.
                    quotas = [rng.randrange(1, 4) for _ in range(rng.randrange(1, 4))]
                    while sum(quotas[:-1]) + n > MOST - 3:
                        quotas.pop()
                    pages = tuple((rng.choice((1, 1, 2)), quota) for quota in quotas)

                    def most(some: list[Trace], T: int = T, pages: Pages = pages) -> str:
                        return str(2 * T + max(sum(y.stops(trace[T:], pages)[:-1]) for trace in some)) if some else "no such search"
                    ask = "".join(f" {k} {q}" for k, q in pages)
                    works = {"": fit, **{f" e {r}": [trace for trace in fit if len(trace) == n + r] for r in range(4)}}
                    for end, some in works.items():
                        want = most(some)
                        work[f"{'s' if end else 'c'} {first} {word(begin[:T])} {word(begin[T:])}{end}{ask}"] = want
                        seen["none" + (" for that end" if end else "")] += not some
                        seen["a credit" + (" for that end" if end else "")] += bool(some)
                        if end and some:
                            seen["less with the end"] += int(want) < int(most(fit))
    for line, got in zip(work, answers(program, list(work)), strict=True):
        if got != work[line]:
            fail(f"{line}: prints {got!r}; expected {work[line]}")
    if min(seen.values()) < 50:
        fail(f"some case is rare: {dict(seen)}")
    print(f"credits: {len(work)} are the most that any of these searches needs; {dict(sorted(seen.items()))}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def left_behind(first: int, begin: Trace) -> tuple[int, int]:
    """How many different places the searches are in, before each transition but the first, and after the last."""
    def looks(s: Search) -> tuple[tuple[int, ...], int]:
        return tuple(t.limit for t in s.now), len(s.waiting)
    now, total = {looks(s): s for s in [Search((Subtree(first, "", ()),), ())]}, 0
    for n, answer in enumerate(begin):
        after = dict[tuple[tuple[int, ...], int], Search]()
        for s in now.values():
            if s.over():
                continue
            shapes = [""] if not s.now else ["r"] if answer else ["f", *([str(s.now[0].decided[0][0])] if s.now[0].decided else []), str(len(s.now[0].decided))]
            if not s.now and answer:
                continue
            for shape in shapes:
                after.setdefault(looks(goes(s, shape)), goes(s, shape))
        now = after
        if n + 1 < len(begin):
            total += len(now)
    return total, len(now)


def counts(program: Path) -> None:
    print("first limit, replies | places left, as GHC counts | places at the end")
    for first, begin in ((0, "0" * 12), (1, "0" * 12), (3, "0" * 12), (20, "0" * 12), (2, "0001011"), (3, "010010001000"), (3, "011")):
        trace = tuple(c == "1" for c in begin)
        with tempfile.TemporaryDirectory() as scratch:
            out = subprocess.run([program, "+RTS", "-p", f"-po{scratch}/t", "-RTS"], input=f"p {first} t{begin}\n", capture_output=True, text=True, check=True).stdout
            table = Path(scratch, "t.prof").read_text().split("COST CENTRE")[-1]
        got = sum(int(found[1]) for line in table.splitlines() if (found := re.match(r"\s*d_moves_\d+\s+MAlonzo\.Code\.CA37M\.Places\s.*?\s\d+\s+(\d+)(?:\s+[\d.]+){4}\s*$", line)))
        want, last = left_behind(first, trace)
        if (got, int(out.split()[-1])) != (want, last):
            fail(f"{first} {begin}: {got} and {out!r}; expected {want} and {last}")
        print(f"{first}, {begin} | {got} | {last}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    asked = {(first, kind, n): f"p {first} t{(part * n)[:n]}" for first in (0, 3, 20) for kind, part in (("no answer", "0"), ("every fourth", "0001")) for n in (10, 14, 18)}
    asked |= {(0, "no answer", n): f"p 0 t{'0' * n}" for n in (40, 80)}
    times: dict[tuple[int, str, int], list[float]] = {key: [] for key in asked}
    allocated, outputs, rows = dict[tuple[int, str, int], float](), dict[tuple[int, str, int], str](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            if outputs.setdefault(key, sample.output) != sample.output:
                fail(f"{key}: prints {sample.output!r}")
            allocated[key] = sample.allocated
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    shown = [f"the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "first limit | answers | transitions seen | over here, first later end | places at the end | median ms (least to most) | allocated MB | most live MB"]
    for key, t in times.items():
        here, later, places = outputs[key].split()
        live = m.sampled(program, asked[key], b.FREQUENT).live
        shown.append(f"{key[0]} | {key[1]} | {key[2]} | {here}, {later} | {places} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("first limit", "answers", "transitions seen", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(shown) + "\n")
    print("\n".join(shown))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA37M/Runs", "CA37M/Searches", "CA37M/Fits", "CA37M/Desk", "CA37M/Controls", "CA36M/Worst", "CA36M/Same", "CA36M/Real", *y.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca37m"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = b.build(root, "ca37m", "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        known = ends(program)
        trees(program, known)
        credits(program, known)
        counts(b.build(root, "ca37m", "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
