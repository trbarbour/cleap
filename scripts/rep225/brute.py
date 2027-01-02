#!/usr/bin/env python3
"""Step REP225: every pair of small pieces in every small program `prog₃ M t q`, by comparing what the tests show.

    python3 scripts/rep225/brute.py 2 2 2 4        at most 2 marks, 2 parts, 2 rests; pieces with at most 4 ends

It shares no code with pairs.py and uses no solver. It reads the program as its text says: `x1` asks for the part, for the piece, and for
the rest if the part waits; `x2` asks for the piece, for the part, and for the rest if the part waits and the end has no mark. Both fields
always show `false`, and what the pieces give is left out, as in pairs.py. So two pieces that agree here may still differ in a test.
For each program it says how many classes of pieces nine tests make, how many of them `y` or `2y` splits, and the same without `yy`.
"""
import argparse
import itertools
import time
from collections import defaultdict
from functools import lru_cache
from typing import Hashable, Iterator, NamedTuple, Optional, Union

Tree = Union[Hashable, "Node"]


class Node(NamedTuple):
    left: object
    right: object


class Piece(NamedTuple):
    """The fields read first, in this order, and then a toss, or an end."""
    reads: str
    sides: Optional[tuple["Piece", "Piece"]]


class Known(NamedTuple):
    """The bits a run knows: the mark of the piece's end, whether the part waits, and whether the rest is known."""
    mark: Optional[bool]
    waits: Optional[bool]
    rest: bool


def trees(size: int, ends: tuple[object, ...]) -> Iterator[object]:
    if size == 1:
        yield from ends
    for k in range(1, size):
        for left, right in itertools.product(list(trees(k, ends)), list(trees(size - k, ends))):
            yield Node(left, right)


def bind(tree: object, f) -> object:  # type: ignore[no-untyped-def]
    return Node(bind(tree.left, f), bind(tree.right, f)) if isinstance(tree, Node) else f(tree)


class Program:
    """The three shared bits, and the two fields that ask for them."""

    def __init__(self, piece: object, part: object, rest: object) -> None:
        self.bits = (piece, part, rest)
        self.field = lru_cache(None)(self._field)
        self.run = lru_cache(None)(self._run)
        self.test = lru_cache(None)(self._test)

    def mark(self, k: Known) -> object:
        return k if k.mark is not None else bind(self.bits[0], lambda b: k._replace(mark=b))

    def part(self, k: Known) -> object:
        return k if k.waits is not None else bind(self.bits[1], lambda b: k._replace(waits=b))

    def rest(self, k: Known) -> object:
        return k if k.rest else bind(self.bits[2], lambda _: k._replace(rest=True))

    def _field(self, name: str, k: Known) -> object:
        if name == "1":
            return bind(self.part(k), lambda k: bind(self.mark(k), lambda k: self.rest(k) if k.waits else k))
        return bind(self.mark(k), lambda k: bind(self.part(k), lambda k: self.rest(k) if k.waits and not k.mark else k))

    def _run(self, piece: Piece, k: Known) -> object:
        if piece.reads:
            return bind(self.field(piece.reads[0], k), lambda k: self.run(piece._replace(reads=piece.reads[1:]), k))
        return Node(self.run(piece.sides[0], k), self.run(piece.sides[1], k)) if piece.sides else k

    def _test(self, piece: Piece, word: str, k: Known) -> object:
        if not word:
            return None
        here = self.run(piece, k) if word[0] == "y" else self.field(word[0], k)
        return bind(here, lambda k: self.test(piece, word[1:], k))


NOTHING = Known(None, None, False)
# As `nine` in Cleap/Bridge/REP80Nine.lean, without the three tests that have no result.
NINE = ("21y", "1y", "1y2", "2y1", "y12", "yy")
TENTH = ("y", "2y")


def pieces(size: int, left: str = "12") -> Iterator[Piece]:
    """All pieces with so many ends. A field that has been read isn't read again, since that changes nothing."""
    for reads in ("".join(r) for n in range(len(left) + 1) for r in itertools.permutations(left, n)):
        after = "".join(x for x in left if x not in reads)
        if size == 1:
            yield Piece(reads, None)
        for k in range(1, size):
            for sides in itertools.product(list(pieces(k, after)), list(pieces(size - k, after))):
                yield Piece(reads, sides)


def text(piece: Piece) -> str:
    return piece.reads + (f"({text(piece.sides[0])},{text(piece.sides[1])})" if piece.sides else ".")


def split(program: Program, all_: list[Piece], tests: tuple[str, ...]) -> tuple[int, list[tuple[Piece, Piece]]]:
    """The number of classes, and for each class that `y` or `2y` splits two pieces."""
    classes: dict[object, dict[object, Piece]] = defaultdict(dict)
    for piece in all_:
        classes[tuple(program.test(piece, w, NOTHING) for w in tests)].setdefault(
            tuple(program.test(piece, w, NOTHING) for w in TENTH), piece)
    return len(classes), [tuple(itertools.islice(c.values(), 2)) for c in classes.values() if len(c) > 1]  # type: ignore[misc]


def main() -> None:
    parser = argparse.ArgumentParser()
    for name in ("marks", "parts", "rests", "ends"):
        parser.add_argument(name, type=int)
    options = parser.parse_args()
    began = time.process_time()
    all_ = [p for n in range(1, options.ends + 1) for p in pieces(n)]
    count, split_, control = 0, 0, 0
    for a, b, c in itertools.product(*(range(1, n + 1) for n in (options.marks, options.parts, options.rests))):
        for bits in itertools.product(trees(a, (False, True)), trees(b, (False, True)), trees(c, (None,))):
            program = Program(*bits)
            count += 1
            _, nine = split(program, all_, NINE)
            _, eight = split(program, all_, NINE[:-1])
            split_ += bool(nine)
            control += bool(eight)
            for p, q in nine[:1]:
                print(f"PAIR {text(p)} {text(q)}: {bits}", flush=True)
    print(f"{count} programs, {len(all_)} pieces with at most {options.ends} ends: {split_} programs have a pair that nine tests confuse; "
          f"without yy {control} have one; {time.process_time() - began:.0f} s")


if __name__ == "__main__":
    main()
