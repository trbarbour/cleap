#!/usr/bin/env python3
"""Step M146: writes the Lean files of the comparison, as PROTOCOL.md describes them.

    ask.py DIR        # reads the requests of scripts/m135/asked.py in DIR, writes DIR/commands/*.lean and DIR/edges/*.lean
"""
import re
import sys
from collections.abc import Iterator
from itertools import batched
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / d) for d in ("m135b", "lu4")]
import measure as lu4  # type: ignore[import-not-found,unused-ignore]  # noqa: E402
import queries  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

ORDERS = ("now", "record", "settle")
USUAL = 200_000
REPEATS = 3
"""For the requests of `places` and `hard`. The others are asked once."""
HEAD = """import Names
open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable
set_option maxRecDepth 100000
"""
EDGES = {"digits:9": 400_000, "twos:10^5": USUAL, "twos:10^308": USUAL, "strip:5": USUAL, "digits:0": USUAL, "digits:14": USUAL, "purse:0": USUAL, "circle:0": USUAL}
"""Sample requests whose least limits are looked for, and where the search for them begins."""


class Query(NamedTuple):
    name: str
    declared: str
    term: str


def query(text: str) -> Query:
    name, n, guards = text.split("\t")
    q = "q_" + "".join(c if c.isalnum() else "_" for c in name)
    free = "; ".join(f"let x{i} : N := free" for i in range(int(n)))
    body = " &> ".join([*map(queries.guard, guards.split(";")), "x0"])
    return Query(name, f"@[logic] def {q} : N :=\n  {free}\n  {body}\n#logic_graph {q}\n#logic_neg_table {q} rules [{queries.TABLE}]\n",
                 f"({q}.replyAny (Request.any {q}.input) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))")


def asked(key: str, term: str, turn: int, repeats: int, within: str = "") -> str:
    key = key.replace("\\", "\\\\").replace('"', '\\"')
    text = f'{within}m146_trace "{key}" {term}\n'
    for r in range(repeats):
        k = (turn + r) % 3
        text += "".join(f'{within}m146_time "{key}" "{order}" {USUAL} {term}\n' for order in ORDERS[k:] + ORDERS[:k])
    return text


def earlier() -> Iterator[tuple[str, str]]:
    """The files of step LU4 with its commands replaced by ours."""
    turn = 0
    for f in (lu4.places, lu4.hard, lu4.weeks):
        for i, text in enumerate(f()):
            lines: list[str] = []
            seen: set[str] = set()
            for x in text.replace("import Clock", "import Names", 1).split("\n"):
                m = re.fullmatch(r'(open .* in )?lu4_time "([^|]*)\|(show|find)\|(.*?)" #logic_neg_(?:show|find) (.*)', x)
                if m is None:
                    assert "lu4_time" not in x, x
                    lines.append(x)
                elif m[3] == "show" and (key := f"{m[2]}|{m[4]}") not in seen:
                    seen.add(key)
                    turn += 1
                    lines.append(asked(key.replace('\\"', '"').replace("\\\\", "\\"), m[5], turn, 1 if f is lu4.weeks else REPEATS, m[1] or ""))
            yield f"{f.__name__}{i}", "\n".join(lines)


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    out = Path(sys.argv[1])
    (out / "commands").mkdir()
    every = [query(t) for t in queries.chosen(out)]
    for i, some in enumerate(batched(enumerate(every), 8)):
        (out / "commands" / f"ask{i:02}.lean").write_text(HEAD + "".join(q.declared + asked(f"sample|{q.name}", q.term, turn, 1) for turn, q in some))
    for name, text in earlier():
        (out / "commands" / f"{name}.lean").write_text(text)
    by = {q.name: q for q in every}
    (out / "edges").mkdir()
    for i, (name, high) in enumerate(EDGES.items()):
        (out / "edges" / f"{i}.lean").write_text(HEAD + by[name].declared + f'm146_edge "sample|{name}" {high} {by[name].term}\n')


if __name__ == "__main__":
    main()
