#!/usr/bin/env python3
"""Step CA12B: its numbers and its diagnosis against an independent account (doc/reports/REPORT-CA12B.md).
Run by hand; the study's check covers agda/clients/CA12B and agda/test/refused/CA12B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca12b/thresholds.py'

Small trees are drawn at random from a fixed seed, with keys that are met again, failures and decisions made before the
search. For each, this file lists all paths from the root to a leaf and keeps those that decide no key in two ways. It
doesn't follow Agda's recursion, which never enters the other side of a decided key. Agda must compute the same greatest
success, greatest failure and `need`, and at every fuel up to need + 1 the same result of Kics.Runtime's search and the
same diagnosis with its path. Then accounts that are wrong in one respect must be refused.
Works on a copy without the Cubical library. Needs `agda` of the study's pin on the PATH.
"""
import random
import shutil
import subprocess
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parents[1]
SEED: Final = 12
TREES: Final = 120
KEYS: Final = {"a": "[]", "b": "(false ∷ [])", "c": "(true ∷ [])", "d": "(false ∷ true ∷ [])"}


def ensure(holds: bool, message: str) -> None:
    if not holds:
        raise SystemExit(f"ca12b: {message}")


@dataclass(frozen=True)
class Ret:
    value: int


@dataclass(frozen=True)
class Fail:
    pass


@dataclass(frozen=True)
class Choice:
    key: str
    left: "Tree"
    right: "Tree"


Tree = Ret | Fail | Choice
Steps = tuple[tuple[str, bool], ...]         # keys with the side taken, the first one first


@dataclass(frozen=True)
class Path_:
    asked: Steps                             # what is new on it, each key once
    end: Ret | Fail


@dataclass(frozen=True)
class Account:
    paths: tuple[Path_, ...]                 # from the left

    def costs(self, kind: type) -> list[int]:
        return [len(path.asked) for path in self.paths if isinstance(path.end, kind)]

    @property
    def need(self) -> int:
        return max(len(path.asked) for path in self.paths)

    def last_deepest(self, among: list[Path_]) -> Path_:
        return max(enumerate(among), key=lambda item: (len(item[1].asked), item[0]))[1]

    def result(self, fuel: int) -> str:
        values = [str(path.end.value) for path in self.paths if isinstance(path.end, Ret) and len(path.asked) <= fuel]
        return f"outcome {agda_list(values)} {'exhausted' if self.need <= fuel else 'cut'}"

    def diagnosis(self, fuel: int) -> str:
        if self.need <= fuel:
            return "all-done"
        successes = [path for path in self.paths if isinstance(path.end, Ret)]
        if successes:
            path = self.last_deepest(successes)
            if len(path.asked) > fuel and isinstance(path.end, Ret):
                return f"answer-lost {path.end.value} {decisions(reversed(path.asked))}"
        return f"failure-left {decisions(reversed(self.last_deepest(list(self.paths)).asked))}"


def leaves(tree: Tree, steps: Steps = ()) -> Iterator[tuple[Steps, Ret | Fail]]:
    match tree:
        case Choice(key, left, right):
            yield from leaves(left, (*steps, (key, False)))
            yield from leaves(right, (*steps, (key, True)))
        case leaf:
            yield steps, leaf


def account(tree: Tree, start: Steps) -> Account:
    def consistent(steps: Steps) -> bool:
        return len({key for key, _ in (*steps, *start)}) == len({*steps, *start})
    return Account(tuple(Path_(tuple(step for step in dict.fromkeys(steps) if step not in start), leaf)
                         for steps, leaf in leaves(tree) if consistent(steps)))


# As Agda text

def agda_list(items: list[str]) -> str:
    return f"({' ∷ '.join([*items, '[]'])})"


def decisions(steps: Iterator[tuple[str, bool]] | Steps) -> str:
    return agda_list([f"({KEYS[key]} , {str(side).lower()})" for key, side in steps])


def text(tree: Tree) -> str:
    match tree:
        case Ret(value):
            return f"(ret {value})"
        case Fail():
            return "fail"
        case Choice(key, left, right):
            return f"(choice {KEYS[key]} {text(left)} {text(right)})"


def greatest(costs: list[int]) -> str:
    return f"just {max(costs)}" if costs else "nothing"


def equations(tree: Tree, start: Steps, given: Account) -> list[str]:
    at = f"{decisions(start)} {text(tree)}"
    pairs = [(f"numbers {at}", f"({greatest(given.costs(Ret))} , {greatest(given.costs(Fail))} , {given.need})")]
    for fuel in range(given.need + 2):
        pairs += [(f"search {{A = Nat}} {fuel} {at}", given.result(fuel)), (f"shown (diagnose {{A = Nat}} {fuel} {at})", given.diagnosis(fuel))]
    return [f"_ : {left} ≡ {right}\n_ = refl\n" for left, right in pairs]


HEAD: Final = """{-# OPTIONS --safe --cubical-compatible #-}

-- Written by agda/ca12b/thresholds.py.
module %s where

open import Kics.Base
open import Kics.Runtime
open import CA12B.Diagnosis
open import CA12B.Controls using (numbers)

"""


# The samples

def grown(random_: random.Random, depth: int) -> Tree:
    if depth == 0 or random_.random() < 0.2:
        return Fail() if random_.random() < 0.6 else Ret(random_.randrange(3))
    return Choice(random_.choice("abcd"), grown(random_, depth - 1), grown(random_, depth - 1))


def sampled() -> list[tuple[Tree, Steps]]:
    random_ = random.Random(SEED)
    return [(grown(random_, 4), tuple((key, random_.random() < 0.5) for key in random_.sample("abcd", random_.choice((0, 0, 1, 2)))))
            for _ in range(TREES)]


def shapes(samples: list[tuple[Tree, Steps]]) -> str:
    """The samples must contain what the brief names, or comparing them shows little."""
    accounts = [(tree, start, account(tree, start)) for tree, start in samples]
    counts = {
        "with a side that can't be reached": sum(len(given.paths) < len(list(leaves(tree))) for tree, _, given in accounts),
        "with only failures and a choice": sum(not given.costs(Ret) and given.need > 0 for _, _, given in accounts),
        "failing at once": sum(not given.costs(Ret) and given.need == 0 for _, _, given in accounts),
        "with a failure deeper than each success": sum(bool(given.costs(Ret)) and max(given.costs(Ret)) < given.need for _, _, given in accounts),
        "where prices are enough": sum(max(given.costs(Ret), default=0) == given.need for _, _, given in accounts),
    }
    for name, count in counts.items():
        ensure(count > 0, f"no sample {name}")
    return "; ".join(f"{count} {name}" for name, count in counts.items())


def agda(root: Path, name: str, body: str) -> str:
    """What Agda says against the module, and nothing when it accepts it."""
    (root / "made" / f"{name}.agda").write_text(HEAD % name + body)
    done = subprocess.run(["agda", f"made/{name}.agda"], cwd=root, capture_output=True, text=True)
    return "" if done.returncode == 0 else done.stdout + done.stderr


def wrong() -> dict[str, tuple[Tree, Account]]:
    again = Choice("a", Choice("a", Ret(1), Fail()), Ret(2))
    beside = Choice("a", Ret(7), Choice("b", Fail(), Fail()))
    right = account(beside, ())
    return {
        "a key met again is counted twice": (again, Account(tuple(Path_(steps, leaf) for steps, leaf in leaves(again) if len({*steps}) == 1))),
        "the other side of a decided key is a path": (again, Account(tuple(Path_(tuple(dict(steps).items()), leaf) for steps, leaf in leaves(again)))),
        "failing paths are left out": (beside, replace(right, paths=tuple(path for path in right.paths if isinstance(path.end, Ret)))),
    }


def main() -> None:
    samples = sampled()
    print(f"samples: {len(samples)} trees; {shapes(samples)}", flush=True)
    made = [line for tree, start in samples for line in equations(tree, start, account(tree, start))]
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        shutil.copytree(HERE / "src" / "Kics", root / "src" / "Kics")
        for step in ("CA10B", "CA10E", "CA11E", "CA12B"):
            shutil.copytree(HERE / "clients" / step, root / "clients" / step)
        for extra in ("Link", "Meaning", "Search"):
            if (HERE / "src" / extra).exists():
                shutil.copytree(HERE / "src" / extra, root / "src" / extra)
        (root / "made").mkdir()
        (root / "ca12b.agda-lib").write_text("name: ca12b\ninclude: src clients made\nflags: --safe -W error\n")
        said = agda(root, "Compared", "".join(made))
        ensure(not said, f"the two accounts differ: {said[-3000:]}")
        print(f"computed: {len(made)} equations accepted", flush=True)

        def refused(item: tuple[int, str]) -> bool:
            said = agda(root, f"Wrong{item[0]}", item[1])
            ensure(not said or "[UnequalTerms]" in said, f"refused for another reason: {said}")
            return bool(said)
        with ThreadPoolExecutor(4) as pool:
            for number, (what, (tree, given)) in enumerate(wrong().items()):
                lines = equations(tree, (), given)
                count = sum(pool.map(refused, [(100 * number + k, line) for k, line in enumerate(lines)]))
                ensure(count > 0, f"not noticed: {what}")
                print(f"noticed, by {count} of {len(lines)} equations: {what}", flush=True)
    print("ca12b: passed")


if __name__ == "__main__":
    main()
