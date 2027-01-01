#!/usr/bin/env python3
"""Step M218's queries that were drawn by a fixed seed, for Lean (`Drawn.lean`) and for the judge.

    python3 scripts/m218/queries.py > scripts/m218/Drawn.lean
"""

from __future__ import annotations

import random
from dataclasses import dataclass

SEED = 218


@dataclass(frozen=True)
class Guard:
    a: int
    b: int
    least: bool
    """Whether the sum is at least `k`, or at most."""
    more: int
    """A constant beside `k`."""

    def text(self, times: str = "*", le: str = "<=") -> str:
        s, k = f"{self.a} {times} a + {self.b} {times} b", f"k + {self.more}"
        return f"{k} {le} {s}" if self.least else f"{s} {le} {k}"


@dataclass(frozen=True)
class Drawn:
    name: str
    guards: tuple[Guard, ...]
    plus: int

    @property
    def result(self) -> str:
        return f"a + b + {self.plus}"


def drawn() -> list[Drawn]:
    """Six with one guard, and four with two."""
    rng = random.Random(SEED)
    out: list[Drawn] = []
    for i in range(10):
        gs = tuple(Guard(rng.randint(1, 4), rng.randint(1, 4), rng.random() < 0.6, rng.randint(0, 3)) for _ in range(1 if i < 6 else 2))
        out.append(Drawn(f"drawn{i}", gs, rng.randint(0, 1)))
    return out


def lean() -> str:
    out = ["import Cleap.Bridge.AddRefRec", "import Cleap.Bridge.GraphGenPair", "import Cleap.Bridge.NegTableGen", "", "/-! Step M218's drawn queries, written by `queries.py`. -/", "", "open Cleap.Std", "open Cleap.Bridge.NegTable", "", "namespace Cleap.Bridge.M218Drawn", ""]
    for d in drawn():
        body = "add a b" if d.plus == 0 else "N.succ (add a b)"
        out += [
            f"@[logic] def {d.name} : N :=",
            "  let k : N := free; let a : N := free; let b : N := free",
            "  " + " &> ".join(f"atom!({g.text(le='≤')})" for g in d.guards) + f" &> {body}",
            f"#logic_graph {d.name} public k",
            f"#logic_neg_table {d.name} rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]",
            "",
        ]
    return "\n".join([*out, "end Cleap.Bridge.M218Drawn", ""])


if __name__ == "__main__":
    print(lean(), end="")
