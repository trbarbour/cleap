#!/usr/bin/env python3
"""Step M145: writes the Lean files of the comparison, as PROTOCOL.md describes them.

    ask.py held DIR          # DIR/fresh.in, from the random requests in DIR/seed
    ask.py commands DIR      # from DIR/fresh.staged and the earlier steps' requests, the files DIR/commands/*.lean and DIR/memory/*.lean
"""
import re
import sys
from collections.abc import Iterator, Sequence
from itertools import batched
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / d) for d in ("m135b", "lu4")]
import measure as lu4  # type: ignore[import-not-found,unused-ignore]  # noqa: E402
import queries  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

ROUNDS = 5
USUAL, SMALL = 200_000, (20_000, 10_000)
SIDES = {"now": "#logic_neg_find", "equal": "#m145_find"}
DEAREST = 8
HEAD = """import Equal
open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable
set_option maxRecDepth 100000
"""


class Query(NamedTuple):
    """A request as a query of its own: its declarations, and the term that asks it."""

    group: str
    name: str
    declared: str
    term: str


class Staged(NamedTuple):
    """One side of a line of the program `m145`."""

    reply: str
    clear: bool
    steps: int
    divisors: int
    rounds: int
    why: str
    micros: int
    beats: int


def side(c: Sequence[str]) -> Staged:
    return Staged(c[0], c[1] == "c", int(c[2]), int(c[3]), int(c[4]), c[5], int(c[6]), int(c[7]))


def staged(path: Path) -> dict[str, tuple[Staged, Staged]]:
    rows = [line.split("\t") for line in path.read_text().splitlines()]
    return {c[0]: (side(c[1:9]), side(c[9:17])) for c in rows}


def query(group: str, text: str) -> Query:
    name, n, guards = text.split("\t")
    q = "q_" + "".join(c if c.isalnum() else "_" for c in name)
    free = "; ".join(f"let x{i} : N := free" for i in range(int(n)))
    body = " &> ".join([*map(queries.guard, guards.split(";")), "x0"])
    return Query(group, name, f"@[logic] def {q} : N :=\n  {free}\n  {body}\n#logic_graph {q}\n#logic_neg_table {q} rules [{queries.TABLE}]\n",
                 f"({q}.replyAny (Request.any {q}.input) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))")


def timed(group: str, name: str, term: str, limit: int, turn: int, within: str = "") -> str:
    key = name.replace("\\", "\\\\").replace('"', '\\"')
    order = list(SIDES.items())[:: 1 if turn % 2 else -1]
    return "".join(f'{within}m145_time "{group}|{word}|{key}" {limit} {command} {term}\n' for word, command in order)


def parts(group: str, name: str, term: str, within: str = "") -> str:
    key = name.replace("\\", "\\\\").replace('"', '\\"')
    return "".join(f'{within}m145_fast "{group}|{key}" "{word}" {term}\n' for word in SIDES) + f'{within}m145_parts "{group}|{key}" {term}\n'


def held(texts: dict[str, str], found: dict[str, tuple[Staged, Staged]]) -> Iterator[Query]:
    """The dearest misses of today's limits, and the dearest answers that the theorem doesn't keep. Only today's side is looked at."""
    for kind in ("purse", "thick", "digits"):
        misses = [k for k, (now, _) in found.items() if k.startswith(kind + ":") and now.reply == "-"]
        yield from (query("held misses", texts[k]) for k in sorted(misses, key=lambda k: (-found[k][0].beats, k))[:DEAREST])
    risky = [k for k, (now, _) in found.items() if now.reply != "-" and not now.clear]
    yield from (query("held answers", texts[k]) for k in sorted(risky, key=lambda k: (-found[k][0].beats, k))[:DEAREST])


def earlier() -> Iterator[tuple[str, str, int]]:
    """The files of step LU4 with its commands replaced by ours, one file for each part and round. Its repeats are left out, and ours are the rounds."""
    for f in (lu4.weeks, lu4.places, lu4.hard):
        for i, text in enumerate(f()):
            for r in range(ROUNDS):
                lines: list[str] = []
                seen: set[str] = set()
                for x in text.replace("import Clock", "import Equal", 1).split("\n"):
                    m = re.fullmatch(r'(open .* in )?lu4_time "([^|]*)\|(show|find)\|(.*?)" #logic_neg_(?:show|find) (.*)', x)
                    if m is None:
                        assert "lu4_time" not in x, x
                        lines.append(x)
                    elif m[3] == "find" and f"{m[2]}|{m[4]}" not in seen:
                        seen.add(f"{m[2]}|{m[4]}")
                        lines.append(timed(m[2], m[4].replace('\\"', '"').replace("\\\\", "\\"), m[5], USUAL, len(seen) + r, m[1] or ""))
                        if r == 0:
                            lines.append(parts(m[2], m[4].replace('\\"', '"').replace("\\\\", "\\"), m[5], m[1] or ""))
                yield f"{f.__name__}{i}-{r}", "\n".join(lines), r


def commands(out: Path) -> None:
    texts = {line.split("\t")[0]: line for line in (out / "fresh.in").read_text().splitlines()}
    every = [query("sample", t) for t in queries.chosen(out)] + list(held(texts, staged(out / "fresh.staged")))
    (out / "commands").mkdir()
    (out / "memory").mkdir()
    for r in range(ROUNDS):
        for i, some in enumerate(batched(enumerate(every), 8)):
            text = HEAD
            for turn, q in some:
                text += q.declared + timed(q.group, q.name, q.term, USUAL, turn + r)
                if r == 0:
                    text += parts(q.group, q.name, q.term) + "".join(timed(q.group, q.name, q.term, limit, turn) for limit in SMALL)
            (out / "commands" / f"{r}-ask{i:02}.lean").write_text(text)
    for name, text, r in earlier():
        (out / "commands" / f"{r}-{name}.lean").write_text(text)
    for i, q in enumerate(every):
        for word, command in SIDES.items():
            (out / "memory" / f"{i:03}-{word}.lean").write_text(HEAD + q.declared + f'm145_time "{q.group}|{word}|{q.name}" {USUAL} {command} {q.term}\n')


def main() -> None:
    match sys.argv[1:]:
        case ["held", out]:
            fresh = [line for kind in ("purse", "crowd", "circle", "thick", "digits") for line in Path(out, "seed", f"{kind}.in").read_text().splitlines(keepends=True)]
            Path(out, "fresh.in").write_text("".join(line.replace(":", ":n", 1) for line in fresh))  # `purse:n7`, so that no name is one of the sample's
        case ["commands", out]:
            commands(Path(out))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
