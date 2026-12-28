#!/usr/bin/env python3
"""Step M155: writes the Lean files of the comparison, as PROTOCOL.md describes them.

    ask.py DIR        # reads DIR/{sample/*,fresh}.in and DIR/fresh.finder, writes DIR/held.in and DIR/commands/*.lean
    ask.py DIR rest   # added after the run: the whole commands for every fresh request that `all` or `again` answers and `last` doesn't, in DIR/rest/*.lean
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

WAYS = ("now", "last", "all", "again")
REPEATS = 3
"""Of the fast way. The whole command runs once."""
DEAREST = 8
GAINS = 24
HEAD = """import Again
open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable
set_option maxRecDepth 100000
"""


class Told(NamedTuple):
    """A line of the program `finder`: for each setting the reply, steps, microseconds and thousands of heartbeats."""

    clear: bool
    ways: dict[str, tuple[str, int, int, int]]


def finder(lines: list[str]) -> dict[str, Told]:
    out: dict[str, Told] = {}
    for line in lines:
        name, clear, *c = line.split("\t")
        out[name] = Told(clear == "c", {w: (c[4 * i], int(c[4 * i + 1]), int(c[4 * i + 2]), int(c[4 * i + 3])) for i, w in enumerate(WAYS)})
    return out


def query(text: str, innermost: bool) -> tuple[str, str, str]:
    """The name, the declarations, and the term that asks. The search's rows have the innermost unknown first. The sample of step M135 was written with the first one outermost, and is kept so."""
    name, n, guards = text.split("\t")
    q = "q_" + "".join(c if c.isalnum() else "_" for c in name)
    free = "; ".join(f"let x{i} : N := free" for i in (reversed(range(int(n))) if innermost else range(int(n))))
    body = " &> ".join([*map(queries.guard, guards.split(";")), "x0"])
    return name, f"@[logic] def {q} : N :=\n  {free}\n  {body}\n#logic_graph {q}\n#logic_neg_table {q} rules [{queries.TABLE}]\n", \
        f"({q}.replyAny (Request.any {q}.input) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))"


def asked(key: str, term: str, turn: int, within: str = "", repeats: int = REPEATS) -> str:
    key = key.replace("\\", "\\\\").replace('"', '\\"')
    k = turn % 4
    text = "".join(f'{within}m155_time "{key}" "{w}" {term}\n' for w in WAYS[k:] + WAYS[:k])
    for r in range(repeats):
        k = (turn + r) % 4
        text += "".join(f'{within}m155_fast "{key}" "{w}" {term}\n' for w in WAYS[k:] + WAYS[:k])
    return text


def earlier() -> Iterator[tuple[str, str]]:
    """The files of step LU4 with its commands replaced by ours."""
    turn = 0
    for f in (lu4.places, lu4.hard, lu4.weeks):
        for i, text in enumerate(f()):
            lines: list[str] = []
            seen: set[str] = set()
            for x in text.replace("import Clock", "import Again", 1).split("\n"):
                m = re.fullmatch(r'(open .* in )?lu4_time "([^|]*)\|(show|find)\|(.*?)" #logic_neg_(?:show|find) (.*)', x)
                if m is None:
                    assert "lu4_time" not in x, x
                    lines.append(x)
                elif m[3] == "find" and (key := f"{m[2]}|{m[4]}") not in seen:
                    seen.add(key)
                    turn += 1
                    lines.append(asked(key.replace('\\"', '"').replace("\\\\", "\\"), m[5], turn, m[1] or ""))
            yield f"{f.__name__}{i}", "\n".join(lines)


def held(texts: dict[str, str], told: dict[str, Told]) -> Iterator[str]:
    """Every loss, the misses of today after which `again` works the most, and the first gains."""
    losses = [k for k, t in told.items() if t.ways["now"][0] != "-" and t.ways["all"][0] == "-"]
    twice = sorted((k for k, t in told.items() if t.ways["again"][0] == "-" and not t.clear), key=lambda k: (-told[k].ways["again"][3], k))
    gains = [k for k, t in told.items() if t.ways["now"][0] == "-" and t.ways["again"][0] != "-"]
    for group, names in (("lost", losses), ("missed", twice[:DEAREST]), ("gained", gains[:GAINS])):
        yield from (f"{group} {texts[k]}" for k in names)


def rest(out: Path, texts: dict[str, str], told: dict[str, Told]) -> None:
    (out / "rest").mkdir(exist_ok=True)
    names = [k for k, t in told.items() if t.ways["last"][0] == "-" and (t.ways["all"][0], t.ways["again"][0]) != ("-", "-")]
    for i, some in enumerate(batched(enumerate(names), 8)):
        text = HEAD
        for turn, k in some:
            name, declared, term = query(texts[k], True)
            text += declared + asked(f"rest|{name}", term, turn, repeats=0)
        (out / "rest" / f"rest{i:02}.lean").write_text(text)


def main() -> None:
    if len(sys.argv) not in (2, 3) or sys.argv[2:] not in ([], ["rest"]):
        sys.exit(__doc__)
    out = Path(sys.argv[1])
    texts = {line.split("\t")[0]: line for line in (out / "fresh.in").read_text().splitlines()}
    told = finder((out / "fresh.finder").read_text().splitlines())
    if sys.argv[2:]:
        return rest(out, texts, told)
    chosen = list(held(texts, told))
    (out / "held.in").write_text("\n".join(chosen) + "\n")
    (out / "commands").mkdir(exist_ok=True)
    every = [("sample", t) for t in queries.chosen(out / "sample")] + [("held", t) for t in chosen]
    for i, some in enumerate(batched(enumerate(every), 8)):
        text = HEAD
        for turn, (group, t) in some:
            name, declared, term = query(t, group == "held")
            text += declared + asked(f"{group}|{name}", term, turn)
        (out / "commands" / f"ask{i:02}.lean").write_text(text)
    for name, text in earlier():
        (out / "commands" / f"{name}.lean").write_text(text)


if __name__ == "__main__":
    main()
