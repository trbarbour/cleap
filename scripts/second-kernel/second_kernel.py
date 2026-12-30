#!/usr/bin/env python3
"""A second kernel over the compiled libraries (step I21.4, doc/TASK-I21.md R5; doc/CHECKS.md SK1).

Weekly and by hand (.github/workflows/audit-full.yml), and no required check. It needs a finished `lake build` and
`lake build export-check`:

    lake env python3 scripts/second-kernel/second_kernel.py --work DIR --write MODULE...
    lake env python3 scripts/second-kernel/second_kernel.py --work DIR --part CHECKER-K-of-N
    lake env python3 scripts/second-kernel/second_kernel.py --work DIR --join
    lake env python3 scripts/second-kernel/second_kernel.py --self-test

`--write` takes steps 1 and 2, and the list of step 3. For each of the checkers of steps 3 and 4, `con-ron` and `lean`, the
text is dealt out to N parts, and each takes that step on its share (`cut`), on a machine of its own: one machine would need
longer than GitHub allows (step I47). `--join` requires that the parts were cut from the text that step 2 compared, and that
for each checker they together judged every declaration that it has to judge.

1. `leanexport`, which comes with Lean, writes the modules and all they import as text.
2. `export-check` (ExportCheck.lean beside this file) reads the text back and compares it, constant by constant, with the
   compiled modules; it requires the roots of `roots.txt`. Without it the checkers' verdict would be about whatever the
   file holds: all of them accept an empty one.
3. `con-ron --verified` checks the text. It is **another program**, in another language, with an implementation of the
   rules of its own. It accepts as many declarations as the text has, or this fails. It declines a few inductive types
   and any axiom but Lean's three, which is no verdict. `declined.txt` lists them, exactly. They and what depends on
   them are left out of its text, and only the next step judges them.
4. `leanchecker --from-export` checks the text with **Lean's own kernel**, from an empty environment. It finds what went
   wrong around the kernel (a forged `.olean`, a declaration added without a check), and shares every fault of the kernel.

Exit: 0 when what was asked for holds; 1 otherwise, with the reason; 2 for a wrong call.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import mmap
import os
import re
import subprocess
import sys
import tempfile
import time
from array import array
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import asdict, dataclass, replace
from enum import StrEnum, unique
from pathlib import Path
from typing import Any, Final, assert_never

HERE: Final = Path(__file__).resolve().parent
TREE: Final = HERE.parent.parent
CHECK: Final = TREE / ".lake" / "build" / "bin" / "export-check"
ACCEPTED: Final = re.compile(r"^con-ron: accepted (\d+) declarations \(--verified\)$", re.M)
# One record of the text is one declaration sent to a kernel, but for the quotient (`records`).
DECLINED: Final = re.compile(r"^con-ron: inmodel declined (\S+): (.*)$", re.M)
CENSUS: Final = re.compile(r"^con-ron: inmodel census: \d+ modelled, (\d+) declined ", re.M)
NAME: Final = re.compile(rb'^\{"in":(\d+),"(?:str|num)":\{(?:"i":(\d+),)?"pre":(\d+)(?:,"str":("(?:[^"\\]|\\.)*"))?\}\}$')
RECORD: Final = re.compile(rb'^\{"(axiom|def|thm|opaque|inductive|quot)":')
EXPR: Final = re.compile(rb'"ie":(\d+)')
LEVEL: Final = re.compile(rb'"il":(\d+)')
# What both checkers compute with by themselves, so that a part must hold it although nothing in the part names it.
BUILT_IN: Final = frozenset(["Bool", "Nat", "String", "String.ofList", "Char", "Char.ofNat", "List", "Quot.sound"] + [
    f"Nat.{f}" for f in ("add", "sub", "mul", "div", "mod", "gcd", "beq", "ble", "land", "lor", "xor", "shiftLeft",
                         "shiftRight", "pow", "log2", "pred")])
# What the fields of a line refer to: a name, a level or an expression. The others hold no reference.
NAMES: Final = frozenset(("name", "pre", "typeName", "induct", "param", "all", "levelParams", "ctor", "ctors"))
LEVELS: Final = frozenset(("us", "succ", "max", "imax", "sort"))
EXPRS: Final = frozenset(("fn", "arg", "body", "type", "value", "struct", "expr", "rhs"))
OTHERS: Final = frozenset((
    "in", "il", "ie", "i", "str", "num", "const", "app", "lam", "forallE", "letE", "proj", "mdata", "bvar", "natVal",
    "strVal", "binderInfo", "nondep", "idx", "axiom", "def", "thm", "opaque", "inductive", "quot", "types",
    "recs", "rules", "cidx", "numFields", "numParams", "numIndices", "numMotives", "numMinors", "numNested", "nfields",
    "isUnsafe", "isRec", "isReflexive", "k", "kind", "safety", "hints", "regular"))


class Failed(Exception):
    """A step that didn't give the answer it must give."""


@dataclass(frozen=True)
class Step:
    name: str
    seconds: float
    says: str


@dataclass(frozen=True)
class Counts:
    """What a verdict covers, for one week to be compared with another (section 13 of doc/integration/PLAN.md)."""
    roots: int       # required, and all judged by con-ron
    exported: int    # declarations of the whole text, which Lean's own kernel accepted
    accepted: int    # declarations that con-ron accepted
    types: int       # inductive types that it declines
    axioms: int      # axioms that it declines
    dependents: int  # constants left out of its text because they depend on those

    def __post_init__(self) -> None:
        if min(self.roots, self.accepted) <= 0 or min(self.types, self.axioms, self.dependents) < 0:
            raise Failed(f"counts that can't be: {self}")
        if self.accepted > self.exported or (self.accepted == self.exported) != (self.types + self.axioms == 0):
            raise Failed(f"con-ron's text and the whole one don't differ by what is declined: {self}")

    def table(self) -> str:
        rows = (("required roots, all judged by con-ron", self.roots),
                ("declarations exported, accepted by Lean's own kernel", self.exported),
                ("declarations accepted by con-ron", self.accepted),
                ("inductive types that con-ron declines", self.types),
                ("axioms that con-ron declines", self.axioms),
                ("constants left out because they depend on those", self.dependents))
        return "".join(f"{what}\t{n}\n" for what, n in rows)


@unique
class Checker(StrEnum):
    """Who judges a part."""
    CON_RON = "con-ron"
    LEAN = "lean"


@dataclass(frozen=True)
class Part:
    """The share `index` of `of`. A text of n declarations is dealt out in blocks, one part after the other: a
    block keeps a theorem beside what it was proved with, and neighbours that are slow alike go to different parts."""
    index: int
    of: int
    block: int = 50

    def __post_init__(self) -> None:
        if not (0 <= self.index < self.of and self.block > 0):
            raise Failed(f"no such part: {self}")

    def share(self, n: int) -> list[int]:
        return [i for i in range(n) if i // self.block % self.of == self.index]


@dataclass(frozen=True)
class Text:
    """What the parts are cut from, and what they must judge together."""
    sha256: str           # of the text that `export-check` compared
    lines: int            # its declarations, a line each: the ones that Lean's own kernel must judge, numbered from 0
    left: tuple[int, ...]  # those of them that con-ron doesn't judge: what it declines, and what depends on that
    counts: Counts
    steps: tuple[Step, ...]


@dataclass(frozen=True)
class Judged:
    """What one checker judged of one part: the numbers of the declarations that it accepted."""
    by: Checker
    index: int
    of: int
    sha256: str
    accepted: tuple[int, ...]
    steps: tuple[Step, ...]


@dataclass(frozen=True)
class Lists:
    """The two lists written by hand."""
    roots: Path
    declined: Path


def tool(name: str) -> str:
    """A program of the toolchain. Not by PATH: elan has no entry for the checkers."""
    prefix = subprocess.run(["lean", "--print-prefix"], check=True, capture_output=True, text=True).stdout.strip()
    found = Path(prefix) / "bin" / name
    if not found.is_file():
        raise Failed(f"this Lean has no `{name}`: {found}")
    return str(found)


def shown(command: Sequence[str], env: dict[str, str]) -> subprocess.CompletedProcess[str]:
    """Runs a command and passes on what it writes to standard error, line by line."""
    lines: list[str] = []
    with tempfile.TemporaryFile("w+", encoding="utf-8") as out:
        with subprocess.Popen(command, stdout=out, stderr=subprocess.PIPE, text=True, env=env) as run:
            assert run.stderr is not None
            for line in run.stderr:
                print(line, end="", file=sys.stderr, flush=True)
                lines.append(line)
        out.seek(0)
        return subprocess.CompletedProcess(command, run.returncode, out.read(), "".join(lines))


def ran(command: Sequence[str], out: Path | None = None, exits: int = 0, live: bool = False, **settings: str) -> str:
    """Runs a step; its output, or the end of it as the reason why the step failed. With `live`, what it writes to standard
    error is also shown at once."""
    env = {**os.environ, **settings}
    if live:
        done = shown(command, env)
    elif out is None:
        done = subprocess.run(command, capture_output=True, text=True, check=False, env=env)
    else:
        with out.open("w", encoding="utf-8") as f:
            done = subprocess.run(command, stdout=f, stderr=subprocess.PIPE, text=True, check=False, env=env)
    said = ((done.stdout or "") + done.stderr).strip()
    if done.returncode != exits:
        lines = [line if len(line) <= 400 else line[:400] + " ..." for line in said.splitlines()]
        brief = "\n".join(lines if len(lines) <= 40 else [*lines[:20], "...", *lines[-20:]])
        raise Failed(f"{Path(command[0]).name}: exit {done.returncode}\n{brief}")
    return said


def names_in(file: Path) -> frozenset[str]:
    """The names of a list, one on a line; `#` begins a comment."""
    lines = (line.strip() for line in file.read_text(encoding="utf-8").splitlines())
    return frozenset(line for line in lines if line and not line.startswith("#"))


def types_in(file: Path) -> frozenset[str]:
    """The inductive types among what is declined; `export-check` has read the whole list and its axioms."""
    return frozenset(line.removeprefix("type ") for line in names_in(file) if line.startswith("type "))


def without(export: Path, left: frozenset[str], into: Path) -> int:
    """Copies an export without the declarations of the constants `left`; how many constants went. Terms that name them
    may stay, since only a declaration makes a checker read a term. A declaration goes whole or not at all: one that has
    a constant of `left` and one that isn't there is an error."""
    names: dict[int, str] = {}
    gone = 0
    with export.open("rb") as f, into.open("wb") as g:
        for line in f:
            if left:
                if line.startswith(b'{"in":'):
                    number, name = name_of(line, names)
                    names[number] = name
                elif RECORD.match(line):
                    here = {names[c] for c in constants(line)}
                    if here & left:
                        if not here <= left:
                            raise Failed(f"left out in part: {sorted(here)}")
                        gone += len(here)
                        continue
            g.write(line)
    if gone != len(left):
        raise Failed(f"{len(left)} constants to leave out, and {gone} found")
    return gone


def name_of(line: bytes, names: Mapping[int, str]) -> tuple[int, str]:
    """The number and the name of a line that declares a name, after those before it."""
    if (m := NAME.match(line)) is None:
        raise Failed(f"a name that this script can't read: {line!r}")
    prefix, last = names.get(int(m.group(3)), ""), m.group(2).decode() if m.group(2) is not None else str(json.loads(m.group(4)))
    return int(m.group(1)), f"{prefix}.{last}" if prefix else last


def constants(line: bytes) -> list[int]:
    """The numbers of the names that a declaration gives."""
    [(kind, body)] = json.loads(line).items()
    return [c["name"] for k in ("types", "ctors", "recs") for c in body[k]] if kind == "inductive" else [body["name"]]


def references(x: object) -> Iterator[tuple[str, int]]:
    """What a line refers to, as (`in`, `il` or `ie`, number), and (`const`, name) for a constant that it uses. A field
    that this script doesn't know is an error, so that a part can't silently lack what the field stands for."""
    if isinstance(x, list):
        for y in x:
            yield from references(y)
    if not isinstance(x, dict):
        return
    for key, v in x.items():
        kind = "in" if key in NAMES else "il" if key in LEVELS else "ie" if key in EXPRS else ""
        if not kind and key not in OTHERS:
            raise Failed(f"a field of the export that this script doesn't know: {key}")
        for y in v if isinstance(v, list) else [v]:
            if kind and isinstance(y, int):
                yield kind, y
            elif not isinstance(y, (int, str)):
                yield from references(y)
        if key == "const":
            yield "const", v["name"]
        elif key == "proj":
            yield "const", v["typeName"]


def cut(export: Path, part: Part, into: Path) -> dict[int, frozenset[str]]:
    """Copies the part's share of the declarations with all that they need, in the text's order, and `BUILT_IN`; the
    numbers of the declarations copied, counted from 0, each with the constants that it gives. Every line comes from the text, so whatever `export-check` found
    there holds here, and a checker refuses a text that lacks something."""
    at = {"in": array("q"), "il": array("q", [-1]), "ie": array("q")}
    at["in"].append(-1)                              # 0 is the empty name, and the level zero: no line has them
    declared: list[int] = []                         # where each declaration is
    gives: list[tuple[int, ...]] = []                # the names of its constants
    giver: dict[int, int] = {}                       # name of a constant -> its declaration
    names: dict[int, str] = {}
    always: list[int] = []
    place = 0
    with export.open("rb") as f:
        for line in f:
            if line.startswith(b'{"in":'):
                number, name = name_of(line, names)
                names[number], kind = name, "in"
            elif (r := RECORD.match(line)) is not None:
                gives.append(tuple(constants(line)))
                for c in gives[-1]:
                    giver[c] = len(declared)
                    if r.group(1) == b"quot" or names[c] in BUILT_IN:
                        always.append(len(declared))
                declared.append(place)
                kind = ""
            elif (m := EXPR.search(line)) is not None:
                number, kind = int(m.group(1)), "ie"
            elif (m := LEVEL.search(line)) is not None:
                number, kind = int(m.group(1)), "il"
            elif place == 0:
                kind = ""
            else:
                raise Failed(f"a line that this script can't read: {line[:200]!r}")
            if kind:
                if number != len(at[kind]):
                    raise Failed(f"{kind} {number} isn't the next one, {len(at[kind])}")
                at[kind].append(place)
            place += len(line)
    done = {k: bytearray(len(v)) for k, v in at.items()}
    copied = bytearray(len(declared))
    todo: list[tuple[str, int]] = []
    keep = array("q", [0])                           # where the lines to copy begin; the first says who wrote the text

    def need(declaration: int) -> None:
        if not copied[declaration]:
            copied[declaration] = 1
            todo.append(("", declaration))

    for d in (*part.share(len(declared)), *always):
        need(d)
    with export.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as text:
        def line_at(where: int) -> bytes:
            return text[where:text.find(b"\n", where) + 1]

        while todo:
            kind, number = todo.pop()
            where = at[kind][number] if kind else declared[number]
            keep.append(where)
            for to, n in references(json.loads(line_at(where))):
                if to == "const":
                    if n not in giver:
                        raise Failed(f"a constant without a declaration: name {n}")
                    need(giver[n])
                elif at[to][n] >= 0 and not done[to][n]:
                    done[to][n] = 1
                    todo.append((to, n))
        with into.open("wb") as g:
            for where in sorted(keep):
                g.write(line_at(where))
    return {i: frozenset(names[c] for c in gives[i]) for i, c in enumerate(copied) if c}


def declarations(export: Path) -> list[frozenset[str]]:
    """The constants that each declaration of an export gives, in its order."""
    names: dict[int, str] = {}
    found: list[frozenset[str]] = []
    with export.open("rb") as f:
        for line in f:
            if line.startswith(b'{"in":'):
                number, name = name_of(line, names)
                names[number] = name
            elif RECORD.match(line):
                found.append(frozenset(names[c] for c in constants(line)))
    return found


def records(export: Path) -> int:
    """The declarations of an export, as `con-ron` counts them: the quotient's four constants and `Quot.sound`, whose
    statement it compares with its own, are one."""
    n, quot = 0, False
    quot_name = sound_name = b""
    with export.open("rb") as f:
        for line in f:
            if line.endswith(b',"str":{"pre":0,"str":"Quot"}}\n'):
                quot_name = line[6:line.index(b",")]
            elif quot_name and line.endswith(b',"str":{"pre":' + quot_name + b',"str":"sound"}}\n'):
                sound_name = line[6:line.index(b",")]
            if (m := RECORD.match(line)) is None:
                continue
            if m.group(1) == b"quot":
                quot = True
            elif not (m.group(1) == b"axiom" and sound_name and b'"name":' + sound_name + b"," in line):
                n += 1
    return n + quot


def write(modules: Sequence[str], export: Path) -> str:
    ran([tool("leanexport"), *modules], export)
    return f"{export.stat().st_size / 1e6:.0f} MB, {records(export)} declarations"


def compare(modules: Sequence[str], export: Path, lists: Lists, coverage: Path, left: Path) -> str:
    return ran([str(CHECK), str(export), str(coverage), str(lists.roots), str(lists.declined), str(left), *modules])


def census(export: Path, declined: frozenset[str]) -> str:
    """The inductive types that `con-ron` declines are `declined`, no more and no fewer."""
    said = ran([tool("con-ron"), "--verified", str(export)], exits=2, CON_LECHE_INMODEL_CENSUS="1")
    found = dict(DECLINED.findall(said))
    if (m := CENSUS.search(said)) is None or int(m.group(1)) != len(found):
        raise Failed(f"con-ron: no census that this script knows: {said[-500:]}")
    for name in sorted(found.keys() - declined):
        raise Failed(f"con-ron declines `{name}` ({found[name]}), and declined.txt doesn't list it")
    for name in sorted(declined - found.keys()):
        raise Failed(f"declined.txt lists `{name}`, and con-ron doesn't decline it: take it off the list")
    return f"{len(found)} inductive types declined, as listed"


def con_ron(export: Path) -> str:
    # One worker: each proof in hand may take 13 GB, and four, the default on a machine of 16 GB, don't fit (I47).
    # Its progress goes to the log, so that a part that is stopped shows near which declaration it was.
    said = ran([tool("con-ron"), "--verified", "--jobs=1", "--progress=250", str(export)], live=True)
    if (m := ACCEPTED.search(said)) is None:
        raise Failed(f"con-ron: no verdict that this script knows: {said[-500:]}")
    if int(m.group(1)) != (want := records(export)):
        raise Failed(f"con-ron accepted {m.group(1)} declarations, and the export has {want}")
    return m.group()


def lean_kernel(export: Path) -> str:
    return ran([tool("leanchecker"), "--from-export", str(export)])


def digest(file: Path) -> str:
    with file.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def taken(steps: Sequence[tuple[str, Callable[[], str]]]) -> tuple[Step, ...]:
    """Takes the steps one after the other; the first that fails ends this."""
    done: list[Step] = []
    for name, step in steps:
        start = time.monotonic()
        said = step()
        done.append(Step(name, time.monotonic() - start, said))
        print(f"second_kernel: {name}: {said} ({done[-1].seconds:.0f} s)", flush=True)
    return tuple(done)


def save(value: Text | Judged, into: Path) -> None:
    into.write_text(json.dumps(asdict(value)), encoding="utf-8")


def steps_of(rows: Sequence[Mapping[str, Any]]) -> tuple[Step, ...]:
    return tuple(Step(**row) for row in rows)


def text_of(file: Path) -> Text:
    v = json.loads(file.read_text(encoding="utf-8"))
    return Text(v["sha256"], v["lines"], tuple(v["left"]), Counts(**v["counts"]), steps_of(v["steps"]))


def judged_of(file: Path) -> Judged:
    v = json.loads(file.read_text(encoding="utf-8"))
    return Judged(Checker(v["by"]), v["index"], v["of"], v["sha256"], tuple(v["accepted"]), steps_of(v["steps"]))


def written(modules: Sequence[str], work: Path, lists: Lists) -> Text:
    """Writes the text, compares it with what was compiled, and says what is to be judged."""
    export, coverage, left = work / "export.ndjson", work / "coverage.tsv", work / "left-out.txt"
    steps = taken([
        ("leanexport writes the modules", lambda: write(modules, export)),
        ("export-check: the text is what was compiled, and holds the roots",
         lambda: compare(modules, export, lists, coverage, left)),
        ("con-ron's own list of what it declines", lambda: census(export, types_in(lists.declined)))])
    left_names = names_in(left)
    given = declarations(export)
    out = tuple(i for i, here in enumerate(given) if here & left_names)
    if (found := frozenset().union(*(given[i] for i in out))) != left_names:
        raise Failed(f"to leave out, and not declarations of the text by themselves: {sorted(found ^ left_names)[:9]}")
    text = Text(digest(export), len(given), out, counted(records(export), len(out), left_names, lists), steps)
    save(text, work / "text.json")
    return text


def judged(work: Path, by: Checker, part: Part) -> Judged:
    """One checker on one part of the text."""
    export, mine, rest = (work / f for f in ("export.ndjson", "part.ndjson", "con-ron.ndjson"))
    left = names_in(work / "left-out.txt")
    held: dict[int, frozenset[str]] = {}

    def cutting() -> str:
        held.update(cut(export, part, mine))
        return f"{len(held)} declarations, {len(part.share(max(held, default=-1) + 1))} of them its share"

    def leaving() -> str:
        return f"{without(mine, left & frozenset().union(*held.values()), rest)} constants left out"

    steps = [(f"part {part.index} of {part.of}: its share and all it needs", cutting)]
    match by:
        case Checker.CON_RON:
            steps += [("the text without what con-ron declines", leaving), ("con-ron, another program", lambda: con_ron(rest))]
        case Checker.LEAN:
            steps += [("leanchecker, Lean's own kernel", lambda: lean_kernel(mine))]
        case _:
            assert_never(by)
    done = taken(steps)
    accepted = tuple(i for i, here in held.items() if by is Checker.LEAN or not here & left)
    result = Judged(by, part.index, part.of, digest(export), accepted, done)
    save(result, work / f"judged-{by}-{part.index}.json")
    return result


def joined(text: Text, parts: Sequence[Judged]) -> str:
    """The parts are of this text, none is missing, and for each checker they together judged all that it has to judge."""
    every, left = frozenset(range(text.lines)), frozenset(text.left)
    want: dict[Checker, frozenset[int]] = {Checker.CON_RON: every - left, Checker.LEAN: every}
    for p in parts:
        if p.sha256 != text.sha256:
            raise Failed(f"part {p.index} of {p.by} was cut from another text")
    for by in Checker:
        mine = [p for p in parts if p.by is by]
        if not mine or sorted(p.index for p in mine) != list(range(mine[0].of)) or any(p.of != mine[0].of for p in mine):
            raise Failed(f"{by}: not every part, once: {sorted((p.index, p.of) for p in mine)}")
        if (got := frozenset().union(*(p.accepted for p in mine))) != want[by]:
            raise Failed(f"{by}: {len(want[by] - got)} declarations that no part judged, and {len(got - want[by])} too many")
    return f"{len(parts)} parts judged all {len(every)} declarations; con-ron, the {len(every - left)} that it doesn't decline"


def counted(exported: int, left: int, names: frozenset[str], lists: Lists) -> Counts:
    """`left` declarations, with the constants `names`, are left out of what con-ron judges."""
    listed, types = names_in(lists.declined), types_in(lists.declined)
    all_names = frozenset(line.split(" ", 1)[1] for line in listed)
    if not all_names <= names:
        raise Failed(f"declined, and not left out: {sorted(all_names - names)}")
    return Counts(roots=len(names_in(lists.roots)), exported=exported, accepted=exported - left, types=len(types),
                  axioms=len(listed) - len(types), dependents=len(names - all_names))


def summary(text: Text, parts: Sequence[Judged], coverage: Path) -> str:
    rows = [line.split("\t") for line in coverage.read_text(encoding="utf-8").splitlines()]
    _, constants_there, inside, alone, unsafe, unused = rows[-1]
    table = "".join(f"| {s.name} | {s.seconds:.0f} | {s.says} |\n" for s in text.steps)
    by_part = "".join(f"| {p.by} | {p.index} | {len(p.accepted)} | {p.steps[0].seconds:.0f} | {p.steps[-1].seconds:.0f} |\n"
                      for p in parts)
    numbers = "".join(f"| {line.replace(chr(9), ' | ')} |\n" for line in text.counts.table().splitlines())
    return (f"### A second kernel\n\n| Step | Seconds | Says |\n| --- | --- | --- |\n{table}\n"
            f"| Checker | Part | Declarations | Cut, s | Judged, s |\n| --- | --- | --- | --- | --- |\n{by_part}\n"
            f"| Counted | |\n| --- | --- |\n{numbers}\n"
            f"Of the {constants_there} constants of this repository's modules there, {inside} are in the export; {alone} of them "
            f"depend on what con-ron declines, so only Lean's own kernel judged them. Not in the export: {unsafe} "
            f"unsafe ones and {unused} auxiliaries of Lean's that nothing exported uses. `coverage.tsv` has them by module.\n")


def self_test() -> None:
    """T3 of doc/TASK-I21.md, on `Tiny.lean`, a module that imports nothing."""
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        os.environ["LEAN_PATH"] = d
        ran(["lean", f"--root={HERE}", "-o", str(work / "Tiny.olean"), str(HERE / "Tiny.lean")])
        roots = work / "roots.txt"
        roots.write_text("# by hand\nswap_node\nT.swap\n", encoding="utf-8")
        declined = work / "declined.txt"
        declined.write_text("# by hand\ntype Pending\naxiom Assumed\n", encoding="utf-8")
        lists = Lists(roots, declined)
        whole = work / "export.ndjson"
        text = written(["Tiny"], work, lists)
        assert text == text_of(work / "text.json")
        counts = text.counts
        trio = [judged(work, Checker.CON_RON, Part(k, 3, block=2)) for k in range(3)]
        pair = [judged(work, Checker.LEAN, Part(k, 2, block=2)) for k in range(2)]
        assert trio + pair == [judged_of(work / f"judged-{p.by}-{p.index}.json") for p in trio + pair]
        assert joined(text, trio + pair) == "5 parts judged all 15 declarations; con-ron, the 8 that it doesn't decline"
        # Each part is smaller than the text, and a declaration that two parts need is in both.
        assert all(len(p.accepted) < text.lines for p in pair) and sum(len(p.accepted) for p in pair) > text.lines
        assert counts == Counts(roots=2, exported=15, accepted=8, types=1, axioms=1, dependents=len(names_in(work / "left-out.txt")) - 2)
        said = summary(text, trio + pair, work / "coverage.tsv")
        assert "| declarations accepted by con-ron | 8 |" in said and said.count("\n| con-ron | 2 | ") == said.count("\n| lean | 1 | ") == 1
        assert records(whole) == text.lines == len(text.left) + 8 == 15
        assert {"Pending", "Held", "Pending.rec", "given", "given_same", "Assumed", "assumed_two"} <= names_in(work / "left-out.txt")
        # The faults below are put into the text that both kernels judge whole; `rest` is that text for con-ron.
        good = whole.read_text(encoding="utf-8")
        bad = work / "bad.ndjson"

        def rest() -> Path:
            """`bad` without what con-ron declines."""
            without(bad, names_in(work / "left-out.txt"), work / "rest.ndjson")
            return work / "rest.ndjson"

        def refused(what: str, step: Callable[[], str], why: str) -> None:
            try:
                said = step()
            except Failed as e:
                assert why in str(e), f"{what}: refused for another reason: {e}"
            else:
                raise AssertionError(f"{what}: accepted: {said}")

        def compared(lists: Lists = lists) -> str:
            return compare(["Tiny"], bad, lists, work / "bad.tsv", work / "bad-left.txt")

        parts: dict[str, tuple[str, str]] = {index: (prefix, number or text) for index, number, prefix, text in re.findall(
            r'^\{"in":(\d+),"(?:str|num)":\{(?:"i":(\d+),)?"pre":(\d+)(?:,"str":"([^"]*)")?\}\}$', good, re.M)}

        def full(index: str) -> str:
            prefix, last = parts[index]
            return last if prefix == "0" else f"{full(prefix)}.{last}"

        def index_of(name: str) -> str:
            """The number of a name."""
            [index] = [i for i in parts if full(i) == name]
            return index

        def value(kind: str, name: str) -> tuple[str, str]:
            """The line of a declaration, and the number of its body."""
            index = index_of(name)
            [line] = re.findall(rf'^\{{"{kind}":.*"name":{index},.*$', good, re.M)
            [body] = re.findall(r'"value":(\d+)', line)
            return line, body

        def alter(old: str, new: str) -> None:
            assert good.count(old) == 1 and old != new, (good.count(old), old, new)
            bad.write_text(good.replace(old, new), encoding="utf-8")

        def alter_last(old: str, new: str) -> None:
            """The same for a declaration that no other uses; it goes to the end, so it may name every term."""
            assert good.count(old + "\n") == 1 and old != new, (old, new)
            bad.write_text(good.replace(old + "\n", "") + new + "\n", encoding="utf-8")

        # Parts that don't make up the text.
        refused("no part", lambda: joined(text, []), "con-ron: not every part")
        refused("no part for con-ron", lambda: joined(text, pair), "con-ron: not every part")
        refused("no part for Lean's kernel", lambda: joined(text, trio), "lean: not every part")
        refused("a missing part", lambda: joined(text, trio[:2] + pair), "con-ron: not every part")
        refused("a missing part of the other", lambda: joined(text, trio + pair[:1]), "lean: not every part")
        refused("a part twice", lambda: joined(text, [*trio, trio[0], *pair]), "not every part")
        refused("parts of two divisions", lambda: joined(text, [*trio[:2], replace(trio[2], of=4), *pair]), "not every part")
        refused("a part of another text", lambda: joined(text, [*trio[:2], replace(trio[2], sha256="0"), *pair]), "another text")
        refused("a part that judged nothing", lambda: joined(text, [replace(trio[0], accepted=()), *trio[1:], *pair]),
                "con-ron: 3 declarations that no part judged")
        refused("a part that Lean's kernel didn't judge", lambda: joined(text, [*trio, replace(pair[0], accepted=()), pair[1]]),
                "declarations that no part judged, and 0 too many")
        refused("con-ron on what it declines",
                lambda: joined(text, [replace(p, by=Checker.CON_RON) for p in pair] + pair), "con-ron: 0 declarations that no "
                "part judged, and 7 too many")
        refused("a part beyond the last", lambda: str(Part(3, 3)), "no such part")
        # A text that this script can't cut: a field that it doesn't know, a line that is missing, a constant without its
        # declaration.
        for what, old, new, why in (
                ("an unknown field", '"binderInfo":', '"binding":', "a field of the export that this script doesn't know: binding"),
                ("a missing line", next(x for x in good.splitlines(True) if '"ie":3' in x), "", "isn't the next one"),
                ("a missing declaration", next(x for x in good.splitlines(True) if x.startswith('{"inductive"')), "",
                 "a constant without a declaration")):
            bad.write_text(good.replace(old, new), encoding="utf-8")
            refused(what, lambda: str(cut(bad, Part(0, 1), work / "cut.ndjson")), why)
        # An empty export: both checkers accept it.
        bad.write_text(good.split("\n", 1)[0] + "\n", encoding="utf-8")
        assert "accepted 0" in con_ron(bad)
        lean_kernel(bad)
        refused("an empty export", compared, "the required root `swap_node` isn't in the export")
        # A required root that the export lacks: left out of it, and of the modules too.
        line, body = value("thm", "swap_node")
        alter(line + "\n", "")
        con_ron(rest())
        refused("a theorem left out", compared, "the required root `swap_node` isn't in the export")
        two = work / "two.txt"
        two.write_text("two\n", encoding="utf-8")
        refused("a theorem left out, not required", lambda: compared(Lists(two, declined)),
                "`swap_node` is compiled, and isn't in the export")
        bad.write_text(good, encoding="utf-8")
        none = work / "none.txt"
        none.write_text("# none\n", encoding="utf-8")
        refused("no root required", lambda: compared(Lists(none, declined)), "no root is required")
        none.write_text("swap_gone\n", encoding="utf-8")
        refused("a root that nobody proved", lambda: compared(Lists(none, declined)), "`swap_gone` isn't in the export")
        # A proof altered: another theorem's in its place.
        _, other = value("thm", "swap_leaf")
        alter_last(line, line.replace(f'"value":{body}', f'"value":{other}'))
        refused("an altered proof", lambda: con_ron(rest()), "exit 1")
        refused("an altered proof", lambda: lean_kernel(bad), "exit 1")
        refused("an altered proof", compared, "`swap_node` differs from what was compiled: proof")
        # A definition altered so that it is still well typed, and one theorem stated under another's name: only the
        # comparison finds them.
        [leaf] = re.findall(rf'^\{{"const":\{{"name":{index_of("T.leaf")},"us":\[\]\}},"ie":(\d+)\}}$', good, re.M)
        line, body = value("def", "two")
        alter(line, line.replace(f'"value":{body}', f'"value":{leaf}'))
        con_ron(rest())
        refused("an altered definition", compared, "`two` differs from what was compiled: body")
        line, body = value("thm", "swap_node")
        [kept] = re.findall(r'"type":(\d+)', line)
        leaf_line, _ = value("thm", "swap_leaf")
        [stated] = re.findall(r'"type":(\d+)', leaf_line)
        alter_last(line, line.replace(f'"type":{kept}', f'"type":{stated}').replace(f'"value":{body}', f'"value":{other}'))
        con_ron(rest())
        refused("another statement", compared, "`swap_node` differs from what was compiled: type")
        # An axiom in the place of the proof.
        alter(line, re.sub(r'"thm":\{"all":\[\d+\],', '"axiom":{"isUnsafe":false,', line).replace(f',"value":{body}', ""))
        refused("an axiom for a proof", compared, "`swap_node` is an axiom in the export")
        # What con-ron declines: a list with a type too few, one with a type too many, a root that only Lean's kernel
        # would judge, and too little left out of the text.
        refused("a declined type that isn't listed", lambda: census(whole, frozenset()), "con-ron declines `Pending`")
        refused("a type that isn't declined", lambda: census(whole, frozenset({"Pending", "T"})), "declined.txt lists `T`")
        refused("con-ron on the whole text", lambda: con_ron(whole), "exit 2")
        bad.write_text(good, encoding="utf-8")
        none.write_text("given_same\n", encoding="utf-8")
        refused("a root that con-ron doesn't judge", lambda: compared(Lists(none, declined)),
                "the required root `given_same` depends on what is declined")
        none.write_text("type Pending\n", encoding="utf-8")
        refused("an axiom that isn't listed", lambda: compared(Lists(roots, none)), "`Assumed` is an axiom that isn't listed")
        none.write_text("Pending\n", encoding="utf-8")
        refused("an entry without its kind", lambda: compared(Lists(roots, none)), "neither `type NAME` nor `axiom NAME`")
        none.write_text("type two\n", encoding="utf-8")
        refused("a definition listed as declined", lambda: compared(Lists(roots, none)), "isn't an inductive type of the export")
        refused("a type in part", lambda: str(without(whole, frozenset({"Pending"}), bad)), "left out in part")
        refused("a name that isn't there", lambda: str(without(whole, frozenset({"nobody"}), bad)), "0 found")
        without(whole, names_in(work / "left-out.txt") - {"given_same"}, bad)
        refused("a dependent that stays", lambda: con_ron(bad), "exit")
        # Another version of Lean.
        alter('"githash":"', '"githash":"0')
        refused("another Lean", compared, "not an export by Lean")
        # Counts that no run can give.
        apart = "don't differ by what is declined"
        refused("no root", lambda: replace(counts, roots=0).table(), "counts that can't be")
        refused("nothing accepted", lambda: replace(counts, accepted=0).table(), "counts that can't be")
        refused("more accepted than exported", lambda: replace(counts, accepted=16).table(), apart)
        refused("all accepted, and some declined", lambda: replace(counts, accepted=15).table(), apart)
        refused("fewer accepted, and none declined", lambda: replace(counts, types=0, axioms=0).table(), apart)
        # The quotient: con-ron counts its axiom with it, and refuses another statement under that name.
        ran([tool("leanexport"), "Init.Core", "--", "Quot.sound"], whole)
        assert records(whole) == 2 and "accepted 2" in con_ron(whole)
        good = whole.read_text(encoding="utf-8")
        [(line, kept)] = re.findall(r'^(\{"axiom":.*"type":(\d+).*\})$', good, re.M)
        alter(line, line.replace(f'"type":{kept}', f'"type":{int(kept) - 1}'))
        refused("another statement of Quot.sound", lambda: con_ron(bad), "quotient soundness axiom mismatch")
    print("second_kernel: self-test passed")


def part_named(text: str) -> tuple[Checker, Part]:
    """`CHECKER-K-of-N` of the command line; it is also the name of the artifact."""
    if (m := re.fullmatch(rf"({'|'.join(Checker)})-(\d+)-of-(\d+)", text)) is None or not int(m[2]) < int(m[3]):
        raise argparse.ArgumentTypeError(f"not CHECKER-K-of-N, with one of {', '.join(Checker)} and K below N: {text}")
    return Checker(m[1]), Part(int(m[2]), int(m[3]))


def main(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(description="A second kernel over the compiled libraries.")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--work", type=Path, help="where the text, coverage.tsv and what each part judged are written")
    parser.add_argument("--write", action="store_true", help="write the text of the modules, and compare it")
    parser.add_argument("--part", metavar="CHECKER-K-of-N", type=part_named,
                        help="let one checker judge part K, from 0, of N")
    parser.add_argument("--join", action="store_true", help="require that the parts judged all of the text")
    parser.add_argument("modules", nargs="*")
    args = parser.parse_args(argv)
    if (args.write or args.self_test) and not CHECK.is_file():
        parser.error(f"{CHECK} isn't there: run `lake build export-check`")
    if [args.self_test, args.write, args.part is not None, args.join].count(True) != 1:
        parser.error("give one of --self-test, --write, --part and --join")
    if args.write != bool(args.modules) or args.self_test == (args.work is not None):
        parser.error("--write needs the modules, and it, --part and --join need --work DIR")
    try:
        if args.self_test:
            self_test()
        elif args.write:
            args.work.mkdir(parents=True, exist_ok=True)
            text = written(args.modules, args.work, Lists(HERE / "roots.txt", HERE / "declined.txt"))
            (args.work / "counts.tsv").write_text(text.counts.table(), encoding="utf-8")
        elif args.part is not None:
            judged(args.work, *args.part)
        else:
            text = text_of(args.work / "text.json")
            parts = sorted(map(judged_of, args.work.glob("judged-*.json")), key=lambda p: (p.by, p.index))
            print(f"second_kernel: {joined(text, parts)}")
            print(text.counts.table(), end="")
            if (into := os.environ.get("GITHUB_STEP_SUMMARY")) is not None:
                with open(into, "a", encoding="utf-8") as f:
                    f.write(summary(text, parts, args.work / "coverage.tsv"))
    except Failed as e:
        print(f"second_kernel: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
