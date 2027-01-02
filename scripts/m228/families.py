"""Step M228: the requests. PROTOCOL.md says why these. Every draw is kept."""

from __future__ import annotations

import importlib.util
import random
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def load(name: str, path: Path) -> Any:
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    sys.path.pop(0)
    return module


M212 = load("m212_measure", HERE.parent / "m212" / "measure.py")
M197 = M212.M197
M186 = M197.Q.M186
SEED = 228
UNKNOWNS = 8
EASY = "atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0"


SPARE = {"tight": (0, 2), "loose": (50, 150)}


def guards(kind: str, rows: int, draw: int) -> str:
    """Rows `cs * x + k ≤ 0` with small coefficients that hold at a drawn point, with so much to spare."""
    g = random.Random(f"{SEED}/{rows}/{draw}")
    point = [g.randint(1, 6) for _ in range(UNKNOWNS)]
    out = []
    for _ in range(rows):
        cs = tuple(g.randint(-9, 9) for _ in point)
        out.append((cs, -sum(c * x for c, x in zip(cs, point)) - g.randint(*SPARE[kind])))
    return " &> ".join([*(f"atom!({M186.side(cs, k)} ≤ {M186.side(tuple(-c for c in cs), -k)})" for cs, k in out), "x0"])


@dataclass(frozen=True)
class Query:
    kind: str
    rows: int
    draw: int
    all: int
    before: int

    @property
    def name(self) -> str:
        return f"{self.kind}{self.rows}_{self.draw}_{self.all}_{self.before}"

    def request(self) -> Any:
        ways = [EASY] * self.before + [guards(self.kind, self.rows, self.draw)] + [EASY] * (self.all - 1 - self.before)
        body = f"({ways[-1]})"
        for w in reversed(ways[:-1]):
            body = f"(({w}) <|> {body})"
        free = "; ".join(f"let {x} : N := free" for x in ("need", *(f"x{i}" for i in reversed(range(UNKNOWNS)))))
        q = self.name
        declared = f"@[logic] def {q} : N :=\n  {free}\n  {body}\n#logic_graph {q} public need\n#logic_neg_table {q} rules [{M186.TABLE}]\n"
        asked = f"({q}.replyAny (Request.any ({q}.input 1)) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))"
        return M197.Q.Request(q, "parts" if self.all != 8 else self.kind, q, declared, asked, "yes")


def queries() -> list[Query]:
    grid = [Query("loose", k, d, 8, p) for k in (6, 12, 20) for d in (0, 1) for p in range(4)]
    grid += [Query("loose", k, 0, n, p) for k in (12, 20) for n in (4, 6) for p in (0, 1)]
    return grid + [Query("tight", k, d, 8, 0) for k in (6, 12, 20) for d in (0, 1)]


def nearest() -> Any:
    return next(r for r in M212.Q.requests() if r.key == "competing_held0_held5")
