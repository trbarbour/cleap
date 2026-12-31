"""Step M212: requests where the check of a found result may fail and the table may answer. PROTOCOL.md has the groups."""

from __future__ import annotations

import importlib.util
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


M197 = load("m197_measure", HERE.parent / "m197" / "measure.py")
M186 = M197.Q.M186
NONE = "none"
NEED = 1


@dataclass(frozen=True)
class Query:
    group: str
    name: str
    ways: tuple[str, ...]
    """`none` or a name of guards, with `n` in front if it is the value of a name."""
    more: int = 0
    """Unknowns that nothing asks for."""

    def declared(self) -> str:
        bare = [w if w in M186.GUARDS else w[1:] for w in self.ways if w not in (NONE, "n" + NONE)]
        n = max(len(cs) for w in bare for cs, _ in M186.rows(w)) + self.more
        free = "; ".join(f"let {x} : N := free" for x in ("need", *(f"x{i}" for i in reversed(range(n)))))

        def text(w: str) -> str:
            if w == NONE:
                return "atom!(6 ≤ x0) &> atom!(x0 ≤ 5) &> x0"
            if w in M186.GUARDS:
                return str(M186.alternative(w))
            return f"let y : N := ({text(w[1:])}); y"

        body = f"({text(self.ways[-1])})"
        for w in reversed(self.ways[:-1]):
            body = f"(({text(w)}) <|> {body})"
        return f"@[logic] def {self.name} : N :=\n  {free}\n  {body}\n#logic_graph {self.name} public need\n#logic_neg_table {self.name} rules [{M186.TABLE}]\n"

    def request(self) -> Any:
        q = self.name
        asked = f"({q}.replyAny (Request.any ({q}.input {NEED})) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))"
        return M197.Q.Request(q, self.group, q, self.declared(), asked, "yes")


def requests() -> list[Any]:
    out = [Query("after", f"after_{y}_{n}_{p}", (NONE,) * p + (y,) + (NONE,) * (n - 1 - p)) for y in ("held0", "held1", "held2", "held3", "held4") for n, p in ((2, 0), (4, 0), (8, 0), (8, 7))]
    pairs = (("held0", "held3"), ("held3", "held0"), ("held0", "held5"), ("held0", "held4"), ("held2", "held3"), ("held3", "held2"))
    out += [Query("competing", f"competing_{a}_{b}", (a, b) + (NONE,) * 6) for a, b in pairs]
    named = "n" + NONE
    out += [Query("second", f"second_{y}_{kind}", ("n" + y,) + (pad,) * 7) for y in ("held0", "held3") for kind, pad in (("easy", NONE), ("named", named))]
    # `held0` is open for the search beside more unknowns, and the table may have it.
    out += [Query("second", f"second_held0_{y}", ("held0", "n" + y) + (named,) * 6) for y in ("held3", "held5")]
    out += [Query("alone", f"alone_held0_{more}", ("held0",) + (NONE,) * 7, more) for more in (1, 2)]
    old = {r.key: r for r in M197.Q.requests()}
    return [q.request() for q in out] + [old[k] for k in ("held12_4_0(6)", "held12_8_2(6)", "yes_4_0(4)")]


def group(r: Any) -> str:
    return "slow" if r.key == "yes_4_0(4)" else "alone" if r.key.startswith("held12") else str(r.group)
