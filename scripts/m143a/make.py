#!/usr/bin/env python3
"""Step M143A: writes the Lean files of the comparison, as PROTOCOL.md describes them.

    make.py sweep DIR          # every request once, each side on a thread of its own: DIR/sweep/*.lean
    make.py quiet DIR KEYS     # five rounds of the requests named in the file KEYS: DIR/quiet/*.lean
    make.py pair DIR           # `digits:9` for `#logic_neg_show`, eight times with the names last and first in turn
    make.py files DIR          # `#logic_neg_show` with several commands in a file: DIR/files/*.lean
"""
from __future__ import annotations

import re
import subprocess
import sys
from collections.abc import Callable, Iterable
from itertools import batched
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / d) for d in ("m143", "lu4", "m135b", "lu3")]
import importlib.util  # noqa: E402
from types import ModuleType  # noqa: E402

FIND = ("before", "totals", "reasons", "limits", "four", "now")
QUIET = ("before", "again", "now")
SHOW = ("last", "first")
ROUNDS = 5
HEAD = """import Trial
import Cleap.Bridge.AddRefRec
open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable
set_option maxRecDepth 100000
"""


def load(name: str) -> ModuleType:
    """The steps' own programs. Two are called `measure.py`."""
    spec = importlib.util.spec_from_file_location(name, HERE.parent / name / "measure.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def quoted(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


Ask = Callable[[str, str, str], str]
"""The commands for a key, a term, and what stands before them."""


def asking(sides: tuple[str, ...], rounds: int, how: str, wanted: Callable[[str], bool]) -> Ask:
    turn = 0

    def ask(key: str, term: str, within: str = "") -> str:
        nonlocal turn
        if not wanted(key):
            return ""
        turn += 1
        return "".join(f'{within}trial {quoted(key)} {turn + r} {how} "{",".join(sides)}" {term}\n' for r in range(rounds))

    return ask


def sums(ask: Ask) -> Iterable[tuple[str, str]]:
    """Step M143's requests for sums."""
    rs = load("m143").everything()
    for k in range(4):
        part = rs[k::4]
        yield f"sums{k}", "import Trial\n" + "".join(f"import {m}\n" for m in sorted({r.module for r in part})) + "".join(r.at_place([ask(f"{r.group}|{r.key}", r.term, "")]) for r in part)


def clients(ask: Ask) -> Iterable[tuple[str, str]]:
    """Step LU4's: 78 weeks, the closed requests of clients, and the hard inputs."""
    lu4 = load("lu4")
    for f in (lu4.weeks, lu4.places, lu4.hard):
        for i, text in enumerate(f()):
            seen: set[str] = set()
            lines: list[str] = []
            for x in text.replace("import Clock", "import Trial").split("\n"):
                m = re.fullmatch(r'(open .* in )?lu4_time "([^|]*)\|(show|find)\|(.*?)" #logic_neg_(?:show|find) (.*)', x)
                if m is None:
                    assert "lu4_time" not in x, x
                    lines.append(x)
                elif m[3] == "find" and (key := f"{m[2]}|{m[4]}") not in seen:
                    seen.add(key)
                    lines.append(ask(key.replace('\\"', '"').replace("\\\\", "\\"), m[5], m[1] or ""))
            yield f"{f.__name__}{i}", "\n".join(lines)


def sample(out: Path) -> dict[str, tuple[str, str]]:
    """Step M135's 77 hard requests, and one of step M145's: the declarations and the answer of each."""
    import queries  # type: ignore[import-not-found,unused-ignore]

    for part, seed, count in (("asked", "1351", "24"), ("fresh", "1451", "300")):
        if not (out / part).exists():
            subprocess.run([sys.executable, "-B", str(HERE.parent / "m135" / "asked.py"), str(out / part), seed, count], check=True)
    # `thick:119` of step M145's second seed was its dearest check.
    dear = [x.replace("thick:119", "thick:n119", 1) for x in (out / "fresh" / "thick.in").read_text().splitlines() if x.startswith("thick:119\t")]
    assert len(dear) == 1
    every = {}
    for text in [*queries.chosen(out / "asked"), *dear]:
        name, n, guards = text.split("\t")
        q = "q_" + "".join(c if c.isalnum() else "_" for c in name)
        free = "; ".join(f"let x{j} : N := free" for j in range(int(n)))
        body = " &> ".join([*map(queries.guard, guards.split(";")), "x0"])
        every[f"sample|{name}"] = (
            f"@[logic] def {q} : N :=\n  {free}\n  {body}\n#logic_graph {q}\n#logic_neg_table {q} rules [{queries.TABLE}]\n",
            f"({q}.replyAny (Request.any {q}.input) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))",
        )
    return every


def samples(out: Path, ask: Ask, size: int) -> Iterable[tuple[str, str]]:
    asked = [(d, a) for k, (d, term) in sample(out).items() if (a := ask(k, term, ""))]
    for i, some in enumerate(batched(asked, size)):
        yield f"sample{i:02}", HEAD + "".join(d + a for d, a in some)


def write(directory: Path, files: Iterable[tuple[str, str]]) -> None:
    directory.mkdir(parents=True)
    for name, text in files:
        if re.search(r"\btrial ", text):
            (directory / f"{name}.lean").write_text(text)


NEAR = ("sample|digits:0", "sample|strip:5", "sample|purse:0", "sample|circle:0", "sample|digits:14", "sample|digits:9")
"""Requests that the command answers, and at the end the one that uses nearly all its heartbeats."""


def several(out: Path) -> Iterable[tuple[str, str]]:
    """Each request in a file of its own, then all in one file, in both orders. Everything on the file's thread, as a user has it."""
    every = sample(out)
    for side in SHOW:
        ask = asking((side,), 1, "here", lambda _: True)
        alone = [(k, every[k][0] + ask(k, every[k][1], "")) for k in NEAR]
        for i, (_, text) in enumerate(alone):
            yield f"{side}-one{i}", HEAD + text
        yield f"{side}-forward", HEAD + "".join(t for _, t in alone)
        yield f"{side}-backward", HEAD + "".join(t for _, t in reversed(alone))


def main(args: list[str]) -> None:
    match args:
        case ["sweep", d]:
            ask = asking(FIND, 1, "alone", lambda _: True)
            write(Path(d) / "sweep", [*sums(ask), *clients(ask), *samples(Path(d), ask, 7)])
        case ["quiet", d, keys]:
            wanted = set(Path(keys).read_text().split("\n"))
            ask = asking(QUIET, ROUNDS, "alone", wanted.__contains__)
            write(Path(d) / "quiet", [*sums(ask), *clients(ask), *samples(Path(d), ask, 4)])
        case ["files", d]:
            write(Path(d) / "files", several(Path(d)))
        case ["pair", d]:
            ask = asking(SHOW, 8, "alone", lambda k: k == "sample|digits:9")
            write(Path(d) / "pair", samples(Path(d), ask, 1))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
