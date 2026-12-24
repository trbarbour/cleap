#!/usr/bin/env python3
"""A second kernel over the compiled libraries (step I21.4, doc/TASK-I21.md R5; doc/CHECKS.md SK1).

Weekly and by hand (.github/workflows/audit-full.yml), and no required check. It needs a finished `lake build` and
`lake build export-check`:

    lake env python3 scripts/second-kernel/second_kernel.py --work DIR MODULE...
    lake env python3 scripts/second-kernel/second_kernel.py --self-test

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

Exit: 0 when all four agree; 1 otherwise, with the reason; 2 for a wrong call.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
TREE: Final = HERE.parent.parent
CHECK: Final = TREE / ".lake" / "build" / "bin" / "export-check"
ACCEPTED: Final = re.compile(r"^con-ron: accepted (\d+) declarations \(--verified\)$", re.M)
# One record of the text is one declaration sent to a kernel, but for the quotient (`records`).
DECLINED: Final = re.compile(r"^con-ron: inmodel declined (\S+): (.*)$", re.M)
CENSUS: Final = re.compile(r"^con-ron: inmodel census: \d+ modelled, (\d+) declined ", re.M)
NAME: Final = re.compile(rb'^\{"in":(\d+),"(?:str|num)":\{(?:"i":(\d+),)?"pre":(\d+)(?:,"str":("(?:[^"\\]|\\.)*"))?\}\}$')
RECORD: Final = re.compile(rb'^\{"(axiom|def|thm|opaque|inductive|quot)":')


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


def ran(command: Sequence[str], out: Path | None = None, exits: int = 0, **settings: str) -> str:
    """Runs a step; its output, or the end of it as the reason why the step failed."""
    env = {**os.environ, **settings}
    if out is None:
        done = subprocess.run(command, capture_output=True, text=True, check=False, env=env)
    else:
        with out.open("w", encoding="utf-8") as f:
            done = subprocess.run(command, stdout=f, stderr=subprocess.PIPE, text=True, check=False, env=env)
    said = ((done.stdout or "") + done.stderr).strip()
    if done.returncode != exits:
        brief = "\n".join(line if len(line) <= 400 else line[:400] + " ..." for line in said.splitlines()[:40])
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
                    if (m := NAME.match(line)) is None:
                        raise Failed(f"a name that this script can't read: {line!r}")
                    number, prefix = m.group(2), names.get(int(m.group(3)), "")
                    last = number.decode() if number is not None else str(json.loads(m.group(4)))
                    names[int(m.group(1))] = f"{prefix}.{last}" if prefix else last
                elif RECORD.match(line):
                    [(kind, body)] = json.loads(line).items()
                    parts = [c for k in ("types", "ctors", "recs") for c in body[k]] if kind == "inductive" else [body]
                    here = {names[c["name"]] for c in parts}
                    if here & left:
                        if not here <= left:
                            raise Failed(f"left out in part: {sorted(here)}")
                        gone += len(here)
                        continue
            g.write(line)
    if gone != len(left):
        raise Failed(f"{len(left)} constants to leave out, and {gone} found")
    return gone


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
    said = ran([tool("con-ron"), "--verified", str(export)])
    if (m := ACCEPTED.search(said)) is None:
        raise Failed(f"con-ron: no verdict that this script knows: {said[-500:]}")
    if int(m.group(1)) != (want := records(export)):
        raise Failed(f"con-ron accepted {m.group(1)} declarations, and the export has {want}")
    return m.group()


def lean_kernel(export: Path) -> str:
    return ran([tool("leanchecker"), "--from-export", str(export)])


def run(modules: Sequence[str], work: Path, lists: Lists) -> list[Step]:
    export, rest, coverage, left = (work / f for f in ("export.ndjson", "con-ron.ndjson", "coverage.tsv", "left-out.txt"))
    done: list[Step] = []
    steps: list[tuple[str, Callable[[], str]]] = [
        ("leanexport writes the modules", lambda: write(modules, export)),
        ("export-check: the text is what was compiled, and holds the roots",
         lambda: compare(modules, export, lists, coverage, left)),
        ("con-ron's own list of what it declines", lambda: census(export, types_in(lists.declined))),
        ("the text without them", lambda: f"{without(export, names_in(left), rest)} constants left out"),
        ("con-ron, another program", lambda: con_ron(rest)),
        ("leanchecker, Lean's own kernel, on the whole text", lambda: lean_kernel(export))]
    for name, step in steps:
        start = time.monotonic()
        said = step()
        done.append(Step(name, time.monotonic() - start, said))
        print(f"second_kernel: {name}: {said} ({done[-1].seconds:.0f} s)", flush=True)
    return done


def counted(work: Path, lists: Lists) -> Counts:
    """After `run`, which fails unless con-ron accepts all of its text and the lists are exact."""
    listed, left = names_in(lists.declined), names_in(work / "left-out.txt")
    types, all_names = types_in(lists.declined), frozenset(line.split(" ", 1)[1] for line in listed)
    if not all_names <= left:
        raise Failed(f"declined, and not left out: {sorted(all_names - left)}")
    return Counts(roots=len(names_in(lists.roots)), exported=records(work / "export.ndjson"),
                  accepted=records(work / "con-ron.ndjson"), types=len(types), axioms=len(listed) - len(types),
                  dependents=len(left - all_names))


def summary(modules: Sequence[str], steps: Sequence[Step], counts: Counts, coverage: Path) -> str:
    rows = [line.split("\t") for line in coverage.read_text(encoding="utf-8").splitlines()]
    _, constants, inside, alone, unsafe, unused = rows[-1]
    table = "".join(f"| {s.name} | {s.seconds:.0f} | {s.says} |\n" for s in steps)
    numbers = "".join(f"| {line.replace(chr(9), ' | ')} |\n" for line in counts.table().splitlines())
    return (f"### A second kernel over `{' '.join(modules)}`\n\n| Step | Seconds | Says |\n| --- | --- | --- |\n{table}\n"
            f"| Counted | |\n| --- | --- |\n{numbers}\n"
            f"Of the {constants} constants of this repository's modules there, {inside} are in the export; {alone} of them "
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
        steps = run(["Tiny"], work, lists)
        counts = counted(work, lists)
        assert counts == Counts(roots=2, exported=15, accepted=8, types=1, axioms=1, dependents=len(names_in(work / "left-out.txt")) - 2)
        said = summary(["Tiny"], steps, counts, work / "coverage.tsv")
        assert len(steps) == 6 and "accepted" in said and "| declarations accepted by con-ron | 8 |" in said
        assert records(whole) == records(work / "con-ron.ndjson") + 7 == 15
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


def main(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(description="A second kernel over the compiled libraries.")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--work", type=Path, help="where the export and coverage.tsv are written")
    parser.add_argument("modules", nargs="*")
    args = parser.parse_args(argv)
    if not CHECK.is_file():
        parser.error(f"{CHECK} isn't there: run `lake build export-check`")
    try:
        if args.self_test:
            self_test()
            return 0
        if not args.modules or args.work is None:
            parser.error("give --work DIR and the modules")
        args.work.mkdir(parents=True, exist_ok=True)
        lists = Lists(HERE / "roots.txt", HERE / "declined.txt")
        steps = run(args.modules, args.work, lists)
        counts = counted(args.work, lists)
    except Failed as e:
        print(f"second_kernel: {e}", file=sys.stderr)
        return 1
    (args.work / "counts.tsv").write_text(counts.table(), encoding="utf-8")
    print(counts.table(), end="")
    text = summary(args.modules, steps, counts, args.work / "coverage.tsv")
    if (into := os.environ.get("GITHUB_STEP_SUMMARY")) is not None:
        with open(into, "a", encoding="utf-8") as f:
            f.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
