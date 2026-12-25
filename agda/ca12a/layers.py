#!/usr/bin/env python3
"""Step CA12A: its modules from no interface files, and its search by layers against an independent account
(doc/reports/REPORT-CA12A.md). Run by hand; the study's check covers agda/clients/CA12A and agda/test/refused/CA12A only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca12a/layers.py'            everything
    nix-shell agda/toolchain.nix --run 'python3 agda/ca12a/layers.py compare'    the comparison, its faults and the counts
    nix-shell agda/toolchain.nix --run 'python3 agda/ca12a/layers.py roots'      the modules, what they reach, and the refusals
    nix-shell agda/toolchain.nix --run 'python3 agda/ca12a/layers.py record'     as `roots`, but write agda/ca12a/closure.txt

The account knows no layers. It lists every path of a tree at once, gives it CA11E's price, and SORTS, which the Agda
program never does. The random trees, their paths and their prices are those of agda/ca11e/prices.py. Works on copies
without the Cubical library. Needs `agda` of the study's pin on the PATH.
"""
import shutil
import sys
import tempfile
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE / "ca11e"))
from prices import (OPTIONS, Choice, Fail, Path_, Ret, Start, Tree, account, accept, agda, agda_list, begun, consistent,  # noqa: E402
                    ensure, equation, fail, fresh, pairs, sampled, shapes, text, value)

ROOTS: Final = ("Layers", "Account", "Order", "Ranked", "Work", "Controls")
TRIANGLES: Final = (0, 1, 2, 3, 4, 6, 8)
COMPLETE: Final = (1, 2, 3, 4, 5)       # complete trees of this height


# ---------------------------------------------------------------------------------------------------------------------
# The independent account

@dataclass(frozen=True)
class Node:
    path: Path_
    tree: Tree
    layer: int            # the keys on the way that weren't decided at the start
    fresh_choice: bool    # it is a choice, and its key is open there


def nodes(tree: Tree, start: Start, path: Path_ = ()) -> Iterator[Node]:
    """All that can be reached, each node before those below it, from the left."""
    if not consistent(path, start):
        return
    is_open = isinstance(tree, Choice) and tree.key not in {key for key, _ in (*path, *start)}
    yield Node(path, tree, fresh(path, start), is_open)
    if isinstance(tree, Choice):
        yield from nodes(tree.left, start, (*path, (tree.key, False)))
        yield from nodes(tree.right, start, (*path, (tree.key, True)))


def look(order: list[Node]) -> str:
    """Whether there is an answer, and the nodes up to it, or all of them."""
    for count, node in enumerate(order, 1):
        if isinstance(node.tree, Ret):
            return f"(true , {count})"
    return f"(false , {len(order)})"


def decisions(path: Path_, start: Start) -> Start:
    """Latest first, and only the choices that were open when the path met them."""
    held: list[tuple[str, bool]] = list(start)
    for key, side in path:
        if key not in {k for k, _ in held}:
            held.insert(0, (key, side))
    return tuple(held)


@dataclass(frozen=True)
class Counts:
    by_layers: str
    depth_first: str
    widest: int
    work: int


def counts(all_nodes: list[Node], fuel: int) -> Counts:
    seen = [node for node in all_nodes if node.layer <= fuel]
    # A layer has two subtrees for each open choice of the layer before.
    widths = [1, *(2 * sum(node.fresh_choice and node.layer == layer for node in seen) for layer in range(fuel + 1))]
    return Counts(look(sorted(seen, key=lambda node: node.layer)), look(seen), max(widths), len(seen))


def waiting(all_nodes: list[Node], start: Start, fuel: int) -> str:
    items: list[str] = []
    for node in all_nodes:
        if node.fresh_choice and node.layer == fuel and isinstance(node.tree, Choice):
            for side, below in ((False, node.tree.left), (True, node.tree.right)):
                items.append(f"item {begun(decisions((*node.path, (node.tree.key, side)), start))} {text(below)}")
    return agda_list(items)


def ranked(occurrences: list[tuple[int | tuple[int, int], int]], need: int, fuel: int) -> str:
    inside = sorted((o for o in occurrences if o[1] <= fuel), key=lambda o: o[1])      # stable, so ties stay from the left
    return f"outcome {agda_list([value(v) for v, _ in inside])} {'exhausted' if need <= fuel else 'cut'}"


# ---------------------------------------------------------------------------------------------------------------------
# As Agda text

HEAD: Final = OPTIONS + """

-- Written by agda/ca12a/layers.py.
module Compared where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA12A.Work

numbers : Tree Nat → Tree Nat       -- says which type a tree that only fails has
numbers t = t

complete : Nat → ID → Tree Nat      -- every key differs, and each leaf is an answer
complete zero    i = ret 0
complete (suc n) i = choice i (complete n (left i)) (complete n (right i))
"""


# The triangle's import takes longer than all the samples, so it has a module of its own.
TRIANGLE_HEAD: Final = HEAD.replace("module Compared", "module Larger").replace("open import CA12A.Layers", "open import CA10F.Workload using (tree; full)\nopen import CA12A.Layers")


def counted(start: str, tree: str, given: Counts, fuel: int) -> list[str]:
    layer = f"(start {start} {tree})"
    return [equation(f"firstˡ {fuel} {layer}", given.by_layers), equation(f"firstᴰ {fuel} {start} {tree}", given.depth_first),
            equation(f"widest {fuel} {layer}", str(given.widest)), equation(f"workˡ {fuel} {layer}", str(given.work)),
            equation(f"workᴰ {fuel} {start} {tree}", str(given.work))]


def compared(tree: Tree, start: Start) -> list[str]:
    given, all_nodes = account(tree, start), list(nodes(tree, start))
    s, t = begun(start), f"(numbers {text(tree)})"
    lines: list[str] = []
    for fuel in range(given.need + 2):
        lines.append(equation(f"ranked {fuel} {s} {t}", ranked(list(given.occurrences), given.need, fuel)))
        lines.append(equation(f"waiting (layers {fuel} (start {s} {t}))", waiting(all_nodes, start, fuel)))
        lines += counted(s, t, counts(all_nodes, fuel), fuel)
        if fuel > 0:
            lines.append(equation(f"resume 0 (layers {fuel - 1} (start {s} {t}))", f"layers {fuel} (start {s} {t})"))
    return lines


def shape(n: int) -> Tree:
    """CA10F's triangle, with only the shape of its answers. The first field is read twice, once as an answer and once as
    the bound of the second, so the keys of its draw are met again. The second draw has keys of its own."""
    def draw(m: int, key: str, body: Callable[[int, str], Tree]) -> Tree:
        return body(0, key) if m == 0 else Choice(key, body(m, key + "l"), draw(m - 1, key + "r", body))
    return draw(n, "x", lambda _, _key: draw(n, "x", lambda x, key: draw(x, key + "y", lambda y, _last: Ret(y))))


def full(height: int, key: str = "k") -> Tree:
    return Ret(0) if height == 0 else Choice(key, full(height - 1, key + "l"), full(height - 1, key + "r"))


def larger() -> tuple[list[str], list[str]]:
    """The generated triangle and complete trees: equations, and a table of the counts."""
    lines: list[str] = []
    table = ["tree | need | widest | first by layers | first depth first | nodes"]
    for n in TRIANGLES:
        found = pairs(n)
        need = max(cost for _, cost in found)
        all_nodes = list(nodes(shape(n), ()))
        for fuel in range(need + 2):
            lines.append(equation(f"ranked {fuel} [] (tree full {n})", ranked(list(found), need, fuel)))
            lines += counted("[]", f"(tree full {n})", counts(all_nodes, fuel), fuel)
        table.append(row(f"triangle {n}", need, counts(all_nodes, need)))
    for height in COMPLETE:
        given = counts(list(nodes(full(height), ())), height)
        lines += counted("[]", f"(complete {height} [])", given, height)
        table.append(row(f"complete {height}", height, given))
    return lines, table


def row(name: str, need: int, given: Counts) -> str:
    return f"{name} | {need} | {given.widest} | {given.by_layers} | {given.depth_first} | {given.work}"


def copy(root: Path) -> None:
    shutil.copytree(HERE / "src", root / "src", ignore=shutil.ignore_patterns("_build"))
    shutil.rmtree(root / "src" / "Univalence")
    (root / "src" / "Smoke.agda").unlink()
    for step in ("CA10B", "CA10E", "CA10F", "CA11E", "CA12A"):
        shutil.copytree(HERE / "clients" / step, root / "clients" / step, ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(HERE / "test" / "refused" / "CA12A", root / "refused" / "CA12A")
    (root / "made").mkdir()
    (root / "ca12a.agda-lib").write_text("name: ca12a\ninclude: src clients refused made\nflags: --safe -W error\n")


def grown(root: Path) -> list[str]:
    lines, table = larger()
    (root / "made" / "Larger.agda").write_text(TRIANGLE_HEAD + "".join(lines))
    accept(root, "made/Larger.agda")
    return [f"computed: {len(lines)} equations for the triangle and complete trees", *table]


def compare(root: Path) -> list[str]:
    samples = sampled()
    said = [f"samples: {len(samples)} trees; {shapes(samples)}"]
    made = [line for tree, start in samples for line in compared(tree, start)]
    (root / "made" / "Compared.agda").write_text(HEAD + "".join(made))
    accept(root, "made/Compared.agda")
    said.append(f"computed: {len(made)} equations for the samples")
    unlike = sum(sorted(costs) != costs for tree, start in samples for costs in [[cost for _, cost in account(tree, start).occurrences]])
    said.append(f"in {unlike} of the {len(samples)} samples the order differs from the depth-first one")
    ensure(unlike > 0, "no sample distinguishes the two orders")

    # An account that is wrong in one respect must be refused.
    again: Tree = Choice("a", Choice("a", Ret(0), Ret(1)), Choice("a", Ret(2), Ret(3)))
    tied: Tree = Choice("a", Ret(7), Choice("b", Ret(8), Ret(7)))
    rest: Tree = Choice("a", Ret(7), Choice("b", Fail(), Fail()))
    wrong = {"ties from the right": ("ranked 2", tied, "outcome (7 ∷ 7 ∷ 8 ∷ []) exhausted"),
             "both sides with the left decision": ("ranked 1", again, "outcome (0 ∷ 2 ∷ []) exhausted"),
             "a key met again is paid twice": ("ranked 1", again, "outcome [] cut"),
             "exhausted once every success is there": ("ranked 1", rest, "outcome (7 ∷ []) exhausted")}
    for name, (call, tree, result) in wrong.items():
        (root / "made" / "Compared.agda").write_text(HEAD + equation(f"{call} [] {text(tree)}", result))
        accepted, out = agda(root, "made/Compared.agda")
        ensure(not accepted and "[UnequalTerms]" in out, f"not noticed, or refused for another reason: {name}: {out}")
        said.append(f"noticed: {name}")
    return said


def roots(root: Path, record: bool) -> list[str]:
    said: list[str] = []
    closure: list[str] = []
    for name in ROOTS:
        accept(root, "--dependency-graph=graph.dot", f"clients/CA12A/{name}.agda")
        reached = sorted({line.split('"')[1] for line in (root / "graph.dot").read_text().splitlines() if '[label="' in line})
        ensure(f"CA12A.{name}" in reached, f"the graph of {name} doesn't show {name}")
        ours = [module for module in reached if not module.startswith("Agda.")]
        for module in ours:
            files = [file for part in ("src", "clients") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
            ensure(len(files) == 1, f"{name} reaches {module}, which is in {len(files)} files")
            options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
            ensure(options == [OPTIONS], f"{name} reaches {module}, whose options are {options}")
        ensure("Agda.Builtin.Strict" not in reached, f"{name} reaches Agda.Builtin.Strict")
        closure += [f"{name} {module}" for module in reached]
        said.append(f"{name}: accepted, reaches {len(ours)} modules of ours, all --safe --cubical-compatible, "
                    f"and {len(reached) - len(ours)} builtin ones")
    recorded = HERE / "ca12a" / "closure.txt"
    if record:
        recorded.write_text("\n".join(closure) + "\n")
    ensure(recorded.read_text().splitlines() == closure, "a root reaches other modules than closure.txt records")

    files = sorted((root / "refused" / "CA12A").glob("*.agda"))
    ensure(len(files) > 0, "nothing to refuse")
    for file in files:
        lines = file.read_text().splitlines()
        want, why = (next((line.removeprefix(mark) for line in lines if line.startswith(mark)), "") for mark in ("-- expect: ", "-- because: "))
        ensure(bool(want and why), f"{file.name} doesn't say how it is refused")
        accepted, out = agda(root, str(file.relative_to(root)))
        # The accepted twin stands before the refused declaration, so the error must be in the last line.
        ensure(not accepted and f"[{want}]" in out and why in out and f"{file.name}:{len(lines)}." in out,
               f"{file.name} is not refused as it says: {out}")
    said.append(f"refused as expected: {len(files)}")
    return said


def main() -> None:
    arguments = sys.argv[1:] or ["all"]
    if len(arguments) != 1 or arguments[0] not in ("all", "compare", "roots", "record"):
        fail("give nothing, `compare`, `roots` or `record`")
    asked = arguments[0]

    def isolated(job: Callable[[Path], list[str]]) -> list[str]:
        with tempfile.TemporaryDirectory() as name:
            copy(Path(name))
            return job(Path(name))

    jobs: list[Callable[[Path], list[str]]] = []
    if asked in ("all", "compare"):
        jobs += [compare, grown]
    if asked != "compare":
        jobs.append(lambda root: roots(root, asked == "record"))
    with ThreadPoolExecutor() as pool:
        for lines in pool.map(isolated, jobs):
            print("\n".join(lines), flush=True)
    print("ca12a: passed")


if __name__ == "__main__":
    main()
