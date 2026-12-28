#!/usr/bin/env python3
"""Step M161: writes the Lean files of the comparison, as PROTOCOL.md describes them.

    make.py sweep DIR          # every request once with today's limits and with the longer last sum: DIR/sweep/*.lean
    make.py quiet DIR KEYS     # five rounds of the requests named in the file KEYS: DIR/quiet/*.lean
    make.py under DIR          # some requests with small heartbeat limits: DIR/under/*.lean

The 941 requests are written by step M143A's program. `extra.in` has step M155's, as rows."""
from __future__ import annotations

import importlib.util
import sys
from collections.abc import Callable, Iterable, Iterator
from itertools import batched
from pathlib import Path
from types import ModuleType

HERE = Path(__file__).resolve().parent


def load(step: str, name: str) -> ModuleType:
    """An earlier step's program. The names repeat, so each gets one of its own."""
    sys.path.append(str(HERE.parent / step))
    spec = importlib.util.spec_from_file_location(f"{step}_{name}", HERE.parent / step / f"{name}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


m143a = load("m143a", "make")
queries = load("m135b", "queries")

SWEEP = ("now", "last")
QUIET = ("now", "again", "last")
ROUNDS = 5
LIMITS = (1000, 2000, 5000, 10000, 20000, 50000)
VALUES = ("sample|twos:10^77", "sample|twos:10^100", "sample|twos:10^153", "sample|twos:10^154", "sample|digits:2", "sample|digits:3", "sample|digits:14", "sample|digits:17", "sample|digits:22", "sample|purse:0", "sample|crowd:0", "sample|circle:0")
SMALL = ("sample|digits:9", "sample|digits:14", "sample|digits:17", "sample|digits:22", "sample|digits:23", "sample|twos:10^77", "sample|twos:10^153", "sample|twos:10^154", "sample|strip:907", "sample|thick:1", "sample|thick:7", "sample|purse:0",
         "lost|back:293", "lost|two", "retry|mixed:236", "control|crowd", "total|10^77, 10")
RUN = "(⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L)"
Declared = dict[str, tuple[str, str]]
"""The declarations and the answer of each request."""


def extra() -> Iterator[tuple[str, tuple[str, str]]]:
    """Step M155's. The rows have the innermost unknown first."""
    for line in (HERE / "extra.in").read_text().splitlines():
        group, row = line.split(" ", 1)
        name, n, guards = row.split("\t")
        q = f"q_{group}_" + "".join(c if c.isalnum() else "_" for c in name)
        free = "; ".join(f"let x{i} : N := free" for i in reversed(range(int(n))))
        body = " &> ".join([*map(queries.guard, guards.split(";")), "x0"])
        yield f"{group}|{name}", (f"@[logic] def {q} : N :=\n  {free}\n  {body}\n#logic_graph {q}\n#logic_neg_table {q} rules [{queries.TABLE}]\n", f"({q}.replyAny (Request.any {q}.input) {RUN.format(q=q)})")


def values(sample: Declared) -> Iterator[tuple[str, tuple[str, str]]]:
    """Whether the result is 7, for some requests of the sample. Then whether a sum of two unknowns has a value, with `2c·a = 2c·b + c`, and without the `c`, where it can have some."""
    for key in VALUES:
        declared, any_ = sample[key]
        q = any_.split(".replyAny", 1)[0].removeprefix("(")
        yield f"value|{key.split('|')[1]}, 7", (declared, f"({q}.reply (Request.value {q}.input (.ofNat 7)) {RUN.format(q=q)})")
    for k in (77, 100, 153):
        for name, more in (("total", 10**k), ("even", 0)):
            q = f"q_{name}_{k}"
            declared = f"@[logic] def {q} : N :=\n  let a : N := free; let b : N := free\n  atom!({2 * 10**k} * a = {2 * 10**k} * b + {more}) &> Cleap.Std.add a b\n#logic_graph {q}\n#logic_neg_table {q} rules [{queries.TABLE}]\n"
            for v in (10, 11):
                yield f"{name}|10^{k}, {v}", (declared if v == 10 else "", f"({q}.reply (Request.value {q}.input (.ofNat {v})) {RUN.format(q=q)})")


def own(out: Path) -> Declared:
    """The requests that aren't among the 941."""
    return dict([*extra(), *values(m143a.sample(out))])


def files(name: str, every: Declared, ask: Callable[[str, str], str], size: int) -> Iterator[tuple[str, str]]:
    for i, some in enumerate(batched(every.items(), size)):
        yield f"{name}{i:02}", m143a.HEAD + "".join(d + ask(k, term) for k, (d, term) in some)


def asked(out: Path, ask: Callable[[str, str, str], str], size: int) -> Iterable[tuple[str, str]]:
    # Some requests of `own` share their declarations, so a file has all of a kind.
    return [*m143a.sums(ask), *m143a.clients(ask), *m143a.samples(out, ask, size), *files("own", own(out), lambda k, t: ask(k, t, ""), 100)]


def under(out: Path) -> Iterator[tuple[str, str]]:
    every = {k: v for k, v in {**m143a.sample(out), **own(out)}.items() if k in SMALL}
    assert set(every) == set(SMALL)
    turn = iter(range(10**6))
    yield from files("under", every, lambda k, t: "".join(f'trial_under {limit} {m143a.quoted(k)} {next(turn)} "{",".join(SWEEP)}" {t}\n' for limit in LIMITS), 5)


def main(args: list[str]) -> None:
    match args:
        case ["sweep", d]:
            m143a.write(Path(d) / "sweep", asked(Path(d), m143a.asking(SWEEP, 1, "alone", lambda _: True), 7))
        case ["quiet", d, keys]:
            wanted = set(Path(keys).read_text().split("\n"))
            m143a.write(Path(d) / "quiet", asked(Path(d), m143a.asking(QUIET, ROUNDS, "alone", wanted.__contains__), 4))
        case ["under", d]:
            directory = Path(d) / "under"
            directory.mkdir(parents=True)
            for name, text in under(Path(d)):
                (directory / f"{name}.lean").write_text(text)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
