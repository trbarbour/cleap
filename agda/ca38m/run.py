#!/usr/bin/env python3
"""Step CA38M: how far the next end can be, compiled (doc/reports/REPORT-CA38M.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38m/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38m/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

The model is that of ca37m/run.py: it searches real trees, with the decisions of each path. It has no rule for ends, and doesn't know that three is
the most.

1. For five first limits, all beginnings of 1 to 8 transitions, also those that no search gives: the client's kind is that of all searches with at
   most 11 transitions.
2. For the first limits 0 to 5 and up to 14 transitions, one beginning for each set of states that searches can be in: the client's kind is right,
   and the table has the largest distances.
3. For the first limits 2 to 9 the beginning that CA38M.Tight names has trees that end there and three transitions later, and none in between. The
   compiled search gives these replies for them.
4. No proof is compiled in, and GHC counts how often places are left: once for each that the model reaches, and no more.
5. Time, allocation and live data. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Any, Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


z: Final = loaded("ca37m")
b, m = z.b, z.m
Trace = tuple[bool, ...]
Look = tuple[tuple[int, ...], int, bool]        # limits, how many wait, and whether the one at the front has a decision


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38m: {message}")


def read(digits: str) -> Trace:
    return tuple(c == "1" for c in digits)


def kind(here: bool, later: int | None) -> str:
    if later is None:
        return "over" if here else "impossible"
    return f"{'both' if here else 'later'} {later}"


def compare(program: Path, work: dict[str, str]) -> None:
    for line, got in zip(work, z.answers(program, list(work)), strict=True):
        if got != work[line]:
            fail(f"{line}: prints {got!r}; expected {work[line]}")


# 1 ------------------------------------------------------------------------------------------------------------------------------

MOST: Final = 11


def small(program: Path) -> None:
    work, seen, searches = dict[str, str](), Counter[str](), 0
    for first in (0, 1, 2, 3, 7):
        full = set[Trace]()
        for trace, _ in z.every(first, MOST):
            searches += 1
            full.add(trace)
        ends: dict[Trace, set[int]] = {}
        for trace in full:
            for n in range(1, min(MOST - 3, len(trace)) + 1):
                ends.setdefault(trace[:n], set()).add(len(trace) - n)
        for n in range(1, MOST - 2):
            for begin in product((False, True), repeat=n):
                fit = ends.get(begin, set())
                want = kind(0 in fit, min(fit - {0}, default=None))
                work[f"k {first} {z.word(begin)}"] = want
                seen[want] += 1
    compare(program, work)
    if min(seen[x] for x in ("impossible", "over", "both 1", "both 2", "both 3", "later 1", "later 2")) < 2 or len(seen) != 7:
        fail(f"some kind is rare or new: {dict(seen)}")
    print(f"small searches: {searches}, and {len(work)} beginnings. The client gives each the right kind; {dict(sorted(seen.items()))}")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def look(s: Any) -> Look:
    return tuple(t.limit for t in s.now), len(s.waiting), bool(s.now and s.now[0].decided)


def next_ones(s: Any, answer: bool) -> list[Any]:
    """All searches after one more transition with this reply."""
    if s.over() or (answer and not s.now):
        return []
    if not s.now:
        return [z.goes(s, "")]
    decided = s.now[0].decided
    return [z.goes(s, shape) for shape in (["r"] if answer else ["f", *([str(decided[0][0])] if decided else []), str(len(decided))])]


def after(states: dict[Look, Any], answer: bool) -> dict[Look, Any]:
    return {look(t): t for s in states.values() for t in next_ones(s, answer)}


CAN: Final = dict[tuple[Look, int], bool]()


def can_end(s: Any, r: int) -> bool:
    """Can this search be over after exactly r more transitions? Tried, without a formula."""
    if s.over():
        return r == 0
    key = (look(s), r)
    if key not in CAN:
        CAN[key] = r > 0 and any(can_end(t, r - 1) for answer in (False, True) for t in next_ones(s, answer))
    return CAN[key]


FAR: Final = 5


def kind_of(states: dict[Look, Any]) -> tuple[bool, int | None]:
    # An end further away than FAR would be an error here, and not be taken for none.
    here = any(s.over() for s in states.values())
    later = next((r for r in range(1, FAR + 1) if any(can_end(s, r) for s in states.values())), None)
    if later is None and any(not s.over() for s in states.values()):
        fail(f"an end is more than {FAR} away")
    return here, later


def table(program: Path) -> None:
    work, shown = dict[str, str](), []
    for first in range(6):
        begin = z.Search((z.Subtree(first, "", ()),), ())
        level: dict[frozenset[Look], tuple[str, dict[Look, Any]]] = {frozenset([look(begin)]): ("", {look(begin): begin})}
        most = list[str]()
        for _ in range(14):
            deeper: dict[frozenset[Look], tuple[str, dict[Look, Any]]] = {}
            for digits, states in level.values():
                for answer in (False, True):
                    if new := after(states, answer):
                        deeper.setdefault(frozenset(new), (digits + "01"[answer], new))
            level, far = deeper, {True: 0, False: 0}
            for digits, states in level.values():
                here, later = kind_of(states)
                far[here] = max(far[here], later or 0)
                work[f"k {first} t{digits}"] = kind(here, later)
            most.append(f"{far[True]}/{far[False]}")
        shown.append(f"{first} | {' | '.join(most)}")
    compare(program, work)
    print(f"longer beginnings: {len(work)}, one for each set of states. The client gives each the right kind")
    print("the largest distance if the search can be over there / if it can't, by first limit and transitions seen, 1 to 14")
    print("\n".join(shown))


# 3 ------------------------------------------------------------------------------------------------------------------------------

def three_away(first: int) -> Trace:
    return read("0" * (first + 1) + "10" + "1" * first)


def tree_for(first: int, seen: Trace, r: int) -> dict[str, str] | None:
    """A tree with these replies whose search is over r transitions later, by trying all."""
    dead = set[tuple[Look, int]]()

    def on(s: Any, n: int, tree: dict[str, str]) -> dict[str, str] | None:
        if s.over():
            return tree if n == len(seen) + r else None
        if n == len(seen) + r or (look(s), n) in dead:
            return None
        shapes = [""]
        if s.now:
            decided = s.now[0].decided
            shapes = ["r", "f", *([str(decided[0][0])] if decided else []), str(len(decided))]
        for shape in shapes:
            if n >= len(seen) or seen[n] == (shape == "r"):
                if found := on(z.goes(s, shape), n + 1, {**tree, s.now[0].way: shape} if s.now else tree):
                    return found
        dead.add((look(s), n))
        return None
    return on(z.Search((z.Subtree(first, "", ()),), ()), 0, {})


def tight(program: Path) -> None:
    work = dict[str, str]()
    for first in range(2, 10):
        seen = three_away(first)
        found = [tree_for(first, seen, r) for r in range(5)]
        if [t is not None for t in found] != [True, False, False, True, True]:
            fail(f"{first}: trees for {[r for r, t in enumerate(found) if t]}")
        work[f"k {first} {z.word(seen)}"] = "both 3"
        for r, tree in enumerate(found):
            if tree:
                shown = z.written(tree)
                work[f"t {first} {len(seen)} {shown}"] = z.word(seen)[1:] + (" exhausted" if not r else " cut")
                lines = z.answers(program, [f"t {first} {len(seen) + r} {shown}"])
                if not (lines[0].startswith(z.word(seen)[1:]) and lines[0].endswith(" exhausted") and len(lines[0]) == len(seen) + r + len(" exhausted")):
                    fail(f"{first}, {r}: the compiled search prints {lines[0]!r}")
    compare(program, work)
    print("three away: for the first limits 2 to 9 there are trees for the ends 0, 3 and 4, and none for 1 and 2. The compiled search agrees")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path) -> None:
    print("first limit, replies | places left, as GHC counts | the kind")
    for first, digits in ((0, "0" * 12), (3, "0" * 12), (2, "0001011"), (3, "000010111"), (6, "000000010111111")):
        with tempfile.TemporaryDirectory() as scratch:
            out = subprocess.run([program, "+RTS", "-p", f"-po{scratch}/t", "-RTS"], input=f"k {first} t{digits}\n", capture_output=True, text=True, check=True).stdout
            lines = Path(scratch, "t.prof").read_text().split("COST CENTRE")[-1].splitlines()
        got = sum(int(found[1]) for line in lines if (found := re.match(r"\s*d_moves_\d+\s+MAlonzo\.Code\.CA37M\.Places\s.*?\s\d+\s+(\d+)(?:\s+[\d.]+){4}\s*$", line)))
        want, _ = z.left_behind(first, read(digits))
        if got != want:
            fail(f"{first} {digits}: {got} places left; expected {want}")
        print(f"{first}, {digits} | {got} | {out.strip()}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    begins = {(first, "three away"): z.word(three_away(first)) for first in (2, 4, 6, 8, 10)} | {(first, f"{n} silent"): "t" + "0" * n for first, n in ((0, 20), (0, 80), (3, 20))}
    asked = {(*key, what): f"{letter} {key[0]} {seen}" for key, seen in begins.items() for what, letter in (("kind", "k"), ("CA37M", "p"))}
    times: dict[tuple[int, str, str], list[float]] = {key: [] for key in asked}
    allocated, outputs, rows = dict[tuple[int, str, str], float](), dict[tuple[int, str, str], str](), []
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
             "first limit | beginning | transitions | request | reply | median ms (least to most) | allocated MB | most live MB"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], b.FREQUENT).live
        shown.append(f"{key[0]} | {key[1]} | {len(begins[key[:2]]) - 1} | {key[2]} | {outputs[key].strip()} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("first limit", "beginning", "request", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(shown) + "\n")
    print("\n".join(shown))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = (*(f"CA38M/{x}" for x in ("Shorter", "Zeros", "Gap", "Kinds", "Tight", "Controls")), *z.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca38m"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = b.build(root, "ca38m", "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        small(program)
        table(program)
        tight(program)
        counts(b.build(root, "ca38m", "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
