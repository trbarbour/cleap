#!/usr/bin/env python3
"""Step CA37E: what CA36R's program names, and what is really in five blocks (doc/reports/REPORT-CA37E.md). Run by hand; the study's check covers
agda/clients/CA37E and agda/test/refused/CA37E.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37e/run.py check'     against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37e/run.py record'    the same, but write agda/ca37e/recorded.txt

This step has no program of its own. It builds CA36R's, asks it about CA36R's families, and looks at the replies with an account that has only the rows
that each block shows, as bits of a number. A family's number is its place in CA36R's order, from 1. The oldest block is 0 here.
"""
import random
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from functools import reduce
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import comb
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37e" / "recorded.txt"
HELD_OUT: Final = 3000
type Members = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37e: {message}")


class Block(Protocol):
    def tuples(self) -> frozenset[tuple[int, ...]]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...


class Of(Protocol):
    @property
    def family(self) -> Family: ...


class Reply(Protocol):
    @property
    def low(self) -> int: ...
    @property
    def high(self) -> int: ...
    @property
    def stand(self) -> str: ...
    @property
    def named(self) -> Members: ...
    @property
    def known(self) -> bool: ...


class Program(Protocol):
    path: Path


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
_count: Final = landed("ca36r")
held_out: Final[Callable[[random.Random, int], Iterator[Of]]] = _count.held_out
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _count.families_of_five
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _count.family_of
images: Final[Callable[[], dict[int, Block]]] = _count.images
request: Final[Callable[[str, Family, object], str]] = _count.request
as_asked: Final[Callable[..., object]] = _count.as_asked
read: Final[Callable[[str], Reply]] = _count.reply
asked_all: Final[Callable[[Program, Sequence[str]], list[str]]] = _count.asked_all
build: Final[Callable[..., Program]] = _count.build


# ---------------------------------------------------------------------------------------------------------------------
# The account

@dataclass(frozen=True)
class Seen:
    """What the rows say of a family"""
    masks: tuple[int, ...]
    union: int
    sum: int                        # singles - pairs + triples - fours
    most: int                       # the most blocks that one row is in
    true: tuple[Members, ...]       # five that share a row
    misleading: tuple[Members, ...] # five of which each four share a row, and all five don't

    def shared(self, members: Members) -> int:
        return reduce(lambda a, b: a & b, (self.masks[m] for m in members))


def seen(family: Family) -> Seen:
    rows = list(product((0, 1), repeat=family.positions))
    shown = [b.tuples() for b in family.blocks]
    masks = tuple(sum(1 << i for i, row in enumerate(rows) if row in some) for some in shown)
    times = [sum(m >> i & 1 for m in masks) for i in range(len(rows))]

    def shared(members: Members) -> int:
        return reduce(lambda a, b: a & b, (masks[m] for m in members))
    everyone = range(len(masks))
    total = sum((-1) ** (k + 1) * shared(m).bit_count() for k in range(1, 5) for m in combinations(everyone, k))
    fives = [f for f in combinations(everyone, 5) if all(shared(g) for g in combinations(f, 4))]
    of = Seen(masks, sum(t > 0 for t in times), total, max(times), tuple(f for f in fives if shared(f)), tuple(f for f in fives if not shared(f)))
    # The theorem `excess`, and what follows from it
    if of.union - total != sum(comb(t - 1, 4) for t in times if t):
        fail(f"{masks}: the sum is {total}, and the union has {of.union}")
    if (total != of.union) != (of.most >= 5) or bool(of.true) != (of.most >= 5) or any(total + shared(f).bit_count() > of.union for f in of.true):
        fail(f"{masks}: a corollary is wrong")
    if len(masks) == 5 and total + shared(tuple(everyone)).bit_count() != of.union:
        fail(f"{masks}: one more solve doesn't give the number")
    return of


ENDS: Final = ("number known", "named, and they share a row", "named without a common row, but five others have one", "named, and no row is in five blocks")


def ending(of: Seen, got: Reply) -> str:
    if got.known:
        if got.low != of.union:
            fail(f"{of.masks}: {got}, and the number is {of.union}")
        return ENDS[0]
    group = named(of, got)
    if got.stand != "five" or group not in of.true + of.misleading or not got.low <= of.union <= got.high:
        fail(f"{of.masks}: {got}, and {of}")
    return ENDS[1] if of.shared(group) else ENDS[2] if of.true else ENDS[3]


def named(of: Seen, got: Reply) -> Members:
    return tuple(sorted(len(of.masks) - 1 - m for m in got.named))


def row(mask: int) -> int:
    """The first row, as its place in the order of rows"""
    return (mask & -mask).bit_length() - 1


def report(program: Program) -> str:
    shown = images()
    of_three = list(shown)
    standing = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), many) for chosen, many in families_of_five(of_three)]
    # CA36R counts from the families that CA35S's client leaves open with all its probes.
    clients = [read(line) for line in asked_all(program, [request("o", f, as_asked((), 10_000)) for f, _ in standing])]
    left = [(f, many) for (f, many), r in zip(standing, clients, strict=True) if not r.known]
    held = [(of.family, 1) for of in held_out(random.Random(3600), HELD_OUT)]
    lines = [f"the sum: singles - pairs + triples - fours. For all {len(left) + len(held)} families here it falls short of the union by C(m-1, 4) for each row in m blocks, so exactly if some row is in five. A direct count of the rows says so"]
    for title, families in ((f"{sum(m for _, m in left)} families of five blocks on three bits that the client leaves open, {len(left)} up to symmetry", left), (f"{len(held)} held-out families", held)):
        accounts = [seen(f) for f, _ in families]
        ways = {w: [read(line) for line in asked_all(program, [request(w, f, as_asked()) for f, _ in families])] for w in "oAF"}
        weights = [many for _, many in families]

        def many(holds: Callable[[int], bool]) -> int:
            return sum(w for i, w in enumerate(weights) if holds(i))
        lines += ["", title, "most blocks that a row is in: " + ", ".join(f"{k}: {many(lambda i: accounts[i].most == k)}" for k in sorted({a.most for a in accounts})),
                  f"the sum isn't the union: {many(lambda i: accounts[i].sum != accounts[i].union)}",
                  f"some five of which each four share a row: {many(lambda i: bool(accounts[i].true or accounts[i].misleading))}; some of them share none: {many(lambda i: bool(accounts[i].misleading))}; all of them share none: {many(lambda i: bool(accounts[i].misleading) and not accounts[i].true)}",
                  " | ".join(["CA36R's step", *ENDS, "the sum isn't the union, but the number is known"])]
        for w, name in (("A", "alone"), ("F", "after the client")):
            table = Counter[str]()
            for of, got, weight in zip(accounts, ways[w], weights, strict=True):
                table[ending(of, got)] += weight
            lines.append(" | ".join([name, *(str(table[e]) for e in ENDS), str(many(lambda i: ways[w][i].known and accounts[i].sum != accounts[i].union))]))
        lines.append(f"known to the client before: {many(lambda i: ways['o'][i].known)}")
        lines.append("those without a common row in the named five, alone (A) or after the client (F). A row is given by its place in the order of all rows")
        for i, of in enumerate(accounts):
            for w in "AF":
                got = ways[w][i]
                if not got.known and not of.shared(five := named(of, got)):
                    fours = ", ".join(f"row {row(of.shared(g))} is not in {next(m for m in five if m not in g)}" for g in combinations(five, 4))
                    other = f"row {row(of.shared(of.true[0]))} is in {of.true[0]}" if of.true else f"no row is in five; the sum is {of.sum} and the union {of.union}"
                    lines.append(f"{w} | family {i + 1}, {weights[i]} times | named {five} | {fours} | {other} | limits {got.low} to {got.high}")
        if families is held:
            of = accounts[310]
            lines += [f"family 311: masks {', '.join(map(str, of.masks))}; most {of.most}; misleading {of.misleading}; the client says {ways['o'][310].low} to {ways['o'][310].high}, alone {ways['A'][310].stand}, after the client {ways['F'][310].stand}"]
    return "\n".join(lines) + "\n"


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                got = report(build(Path(name), "--ghc-flag=-fhpc"))
            if command == "record":
                RECORDED.write_text(got)
            elif got != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {got}")
            print("ca37e: ok")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
