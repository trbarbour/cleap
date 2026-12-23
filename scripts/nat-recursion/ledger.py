#!/usr/bin/env python3
"""ledger.py OUT HERE: joins the verdicts of `run.sh judge` into two tables, and decides whether the runs are as expected.

The judge refuses all three runs, since some tools still need choice. So this names everything that may be wrong, and
fails on the rest:

* a root over its budget must be in HERE/evidence/residue.tsv, in the same arm, and each name there must be found;
* a declaration of the baseline that is gone must be in HERE/evidence/missing.tsv, unless the compiler made it;
* the definitions reached that aren't the baseline's, by hash, must be those in HERE/evidence/definitions.tsv;
* nothing else may be wrong in the two arms with the change: no refusal by the kernel, nothing blocked, no other
  statement, no constant of core that isn't as it should be, no further proof at fault;
* the release as it is may differ in budgets only.

OUT/roots.tsv has every root: name, module, kind, the axioms on 4.36.0, on the release, on the frozen proofs with the
change, and after rebuilding, with the outcome of the last two. OUT/residue.tsv has the roots that go over their budget
in either arm; the file of the same name in `evidence` gives their owner and role by hand.

`ledger.py --next OUT HERE cut` writes the baseline of the modules that 4.38.0-rc2 built, since not all do, and
`... compare` decides about its two runs: nothing may be wrong but budgets, and with the change exactly the names in
HERE/evidence/next.tsv may go over theirs, with the axioms given there.

`ledger.py --self-test` checks on small tables that each fault is reported.
"""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path
from typing import NamedTuple

ARMS = ("stock", "frozen", "rebuilt")
KEPT, NEW = "within its budget", "new, within the policy"
OVER = ("over its budget", "new, over the policy")
CHANGED = "another statement"
POLICY = {'"propext"', '"Quot" "sound"'}


class Row(NamedTuple):
    module: str
    kind: str
    outcome: str
    axioms: str
    baseline: str
    made: bool
    way: str


class Arm(NamedTuple):
    rows: dict[str, Row]
    missing: set[str]
    """Without what the compiler made."""
    faults: list[str]
    """The lines of `core.tsv` and `failures.tsv`."""
    definitions: set[str]
    """The lines of `definitions.tsv`: name, module, and the hashes of statement and body."""


def lines_of(path: Path) -> list[str]:
    return path.read_text(encoding="utf-8").splitlines()


def noted(path: Path) -> list[list[str]]:
    return [line.split("\t") for line in lines_of(path) if not line.startswith("#")]


def table(path: Path) -> dict[str, Row]:
    out: dict[str, Row] = {}
    for line in lines_of(path):
        name, module, kind, outcome, axioms, baseline, made, _over, way = line.split("\t")
        if name in out:
            raise SystemExit(f"ledger: {name} is twice in {path}")
        if made not in ("", "compiler-made"):
            raise SystemExit(f"ledger: {name} has an unknown mark in {path}: {made}")
        out[name] = Row(module, kind, outcome, axioms, baseline, made != "", way)
    return out


def read(directory: Path) -> Arm:
    missing = set()
    for line in lines_of(directory / "missing.tsv"):
        name, made = line.split("\t")
        if made != "compiler-made":
            missing.add(name)
    return Arm(table(directory / "verdict.tsv"), missing,
               lines_of(directory / "core.tsv") + lines_of(directory / "failures.tsv"),
               set(lines_of(directory / "definitions.tsv")))


def looked_at(path: Path) -> set[tuple[str, str]]:
    """The committed definitions, each with every arm it is in. The arm comes first in a line."""
    out = set()
    for where, *rest in noted(path):
        for a in ("frozen", "rebuilt") if where == "both" else (where,):
            out.add(("\t".join(rest), a))
    return out


def axioms(text: str) -> set[str]:
    return set() if text in ("", "-") else set(text.split(","))


def is_over(r: Row) -> bool:
    """Over its budget. A compiler-made one with another statement has as budget the policy and what its old one had."""
    return r.outcome in OVER or (
        r.outcome == CHANGED and r.made and not axioms(r.axioms) <= POLICY | axioms(r.baseline))


def is_sound(r: Row) -> bool:
    return r.outcome in (KEPT, NEW) or (r.outcome == CHANGED and r.made and not is_over(r))


def wrong(arms: dict[str, Arm], residue: set[tuple[str, str]], missing: set[tuple[str, str]],
          definitions: set[tuple[str, str]]) -> list[str]:
    """Everything that isn't as expected."""
    out = []
    for a, arm in arms.items():
        if not arm.rows:
            out.append(f"{a}: no roots")
        out += [f"{a}: {f}" for f in arm.faults]
        out += [f"{a}: {n}: {r.outcome}" for n, r in sorted(arm.rows.items()) if not (is_over(r) or is_sound(r))]
    gone = {(n, a) for a, arm in arms.items() for n in arm.missing}
    out += [f"{a}: {n} is missing" for n, a in sorted(gone - missing)]
    out += [f"{a}: {n} isn't missing, though evidence/missing.tsv says so" for n, a in sorted(missing - gone)]
    changed = {(line, a) for a in ("frozen", "rebuilt") for line in arms[a].definitions}
    out += [f"{a}: a definition that nobody looked at: {d}" for d, a in sorted(changed - definitions)]
    out += [f"{a}: not a changed definition any more: {d}" for d, a in sorted(definitions - changed)]
    if arms["stock"].rows.keys() != arms["frozen"].rows.keys():
        out.append("the two runs over the release have different roots")
    found = {(n, where) for n, where in over(arms).items()}
    out += [f"not in the ledger: {n} ({where})" for n, where in sorted(found - residue)]
    out += [f"in the ledger and not found: {n} ({where})" for n, where in sorted(residue - found)]
    return out


def over(arms: dict[str, Arm]) -> dict[str, str]:
    """The roots over their budget with the change, and in which arms."""
    f, r = ({n for n, row in arms[a].rows.items() if is_over(row)} for a in ("frozen", "rebuilt"))
    return {n: "both" if n in f and n in r else "frozen" if n in f else "rebuilt" for n in sorted(f | r)}


def main(out: Path, here: Path) -> int:
    arms = {a: read(out / f"judged-{a}") for a in ARMS}
    stock, frozen, rebuilt = (arms[a].rows for a in ARMS)
    lines = []
    for n in sorted(stock.keys() | rebuilt.keys()):
        s, f, r = stock.get(n), frozen.get(n), rebuilt.get(n)
        some = s or r
        assert some is not None
        lines.append("\t".join((n, some.module, some.kind, some.baseline, s.axioms if s else "absent",
                                f.axioms if f else "absent", r.axioms if r else "absent",
                                f.outcome if f else "-", r.outcome if r else "-")))
    (out / "roots.tsv").write_text("\n".join(lines) + "\n", encoding="utf-8")
    where = over(arms)
    text = ""
    for n, w in where.items():
        row = rebuilt[n] if w == "rebuilt" else frozen[n]
        text += f"{n}\t{row.module}\t{row.kind}\t{w}\t{row.axioms}\t{row.way}\n"
    (out / "residue.tsv").write_text(text, encoding="utf-8")
    faults = wrong(arms, {(r[0], r[1]) for r in noted(here / "evidence/residue.tsv")},
                   {(r[0], r[1]) for r in noted(here / "evidence/missing.tsv")},
                   looked_at(here / "evidence/definitions.tsv"))
    for fault in faults:
        print(fault)
    print(f"{len(lines)} roots, {len(where)} over their budget in the frozen proofs or after rebuilding, "
          f"{sum(w == 'both' for w in where.values())} in both; {len(faults)} not as expected")
    return 1 if faults else 0


def next_cut(out: Path) -> int:
    tree = out / "next/.lake/build/lib/lean"
    built = {" ".join(f'"{p}"' for p in f.relative_to(tree).with_suffix("").parts) for f in tree.rglob("*.olean")
             if f.name.count(".") == 1}
    core = ('"Init"', '"Std"', '"Lean"', '"Lake"')
    rows = [(line, line.split("\t")[1]) for line in lines_of(out / "baseline.tsv")]
    kept = [line for line, m in rows if m in built or m.split(" ")[0] in core]
    (out / "next-baseline.tsv").write_text("\n".join(kept) + "\n", encoding="utf-8")
    left = sorted({m for _, m in rows if m not in built and m.split(" ")[0] not in core})
    print(f"{len(left)} modules of the baseline aren't built: " + ", ".join(m.replace('" "', ".") for m in left))
    return 0


def next_compare(out: Path, here: Path) -> int:
    faults = []
    for a in ("stock", "frozen"):
        arm = read(out / f"next-{a}")
        faults += [f"{a}: {f}" for f in arm.faults] + [f"{a}: {n} is missing" for n in sorted(arm.missing)]
        faults += [f"{a}: {n}: {r.outcome}" for n, r in sorted(arm.rows.items()) if not (is_over(r) or is_sound(r))]
        if a == "frozen":
            found = {(n, r.module, r.axioms) for n, r in arm.rows.items() if is_over(r)}
            (out / "next.tsv").write_text("".join("\t".join(x) + "\n" for x in sorted(found)), encoding="utf-8")
            known = {(r[0], r[1], r[2]) for r in noted(here / "evidence/next.tsv")}
            faults += [f"not in the ledger: {x}" for x in sorted(found - known)]
            faults += [f"in the ledger and not found: {x}" for x in sorted(known - found)]
            print(f"{len(arm.rows)} roots, {len(found)} over their budget with the change; {len(faults)} not as expected")
    for f in faults:
        print(f)
    return 1 if faults else 0


def self_test() -> int:
    choice = '"Classical" "choice"'

    def row(name: str, outcome: str, ax: str = "", base: str = "", made: str = "") -> str:
        return "\t".join((name, "M", "theorem", outcome, ax, base, made, "", "")) + "\n"

    good = row("a", KEPT) + row("t", OVER[0], choice) + row("e", CHANGED, '"propext"', "", "compiler-made")
    # What is altered: the arm, its file, and the text that goes on the end (or, with `None`, an empty file).
    cases: list[tuple[str, str, str, str | None, bool]] = [
        ("as expected", "frozen", "failures.tsv", "", True),
        ("a refusal", "frozen", "verdict.tsv", row("x", "refused by the kernel"), False),
        ("something blocked", "rebuilt", "verdict.tsv", row("x", "rests on something refused"), False),
        ("another statement", "rebuilt", "verdict.tsv", row("x", CHANGED), False),
        ("an unknown outcome", "rebuilt", "verdict.tsv", row("x", "?"), False),
        ("a new name over the policy", "rebuilt", "verdict.tsv", row("x", OVER[1], choice, "-"), False),
        ("a compiler-made name that gains choice", "rebuilt", "verdict.tsv",
         row("x", CHANGED, choice, "", "compiler-made"), False),
        ("a new name within the policy", "rebuilt", "verdict.tsv", row("x", NEW, '"propext"', "-"), True),
        ("a failure of the kernel", "frozen", "failures.tsv", "refused\tx\tbecause\n", False),
        ("another core", "stock", "core.tsv", "x\thas another body\n", False),
        ("a theorem gone", "frozen", "missing.tsv", "x\t\n", False),
        ("a compiler-made name gone", "frozen", "missing.tsv", "x\tcompiler-made\n", True),
        ("a definition that nobody looked at", "rebuilt", "definitions.tsv", "x\tM\t1\t2\n", False),
        ("a definition changed again", "frozen", "definitions.tsv", "d\tM\t1\t3\n", False),
        ("a definition that isn't changed any more", "frozen", "definitions.tsv", None, False),
        ("no roots", "rebuilt", "verdict.tsv", None, False),
        ("a residue that is gone", "rebuilt", "missing.tsv", None, False)]
    bad = 0
    for name, arm, file, extra, accepted in cases:
        with tempfile.TemporaryDirectory() as d:
            out, here = Path(d, "out"), Path(d, "here")
            (here / "evidence").mkdir(parents=True)
            (here / "evidence/residue.tsv").write_text("# name\twhere\nt\tboth\n")
            (here / "evidence/missing.tsv").write_text("# name\twhere\nold\trebuilt\n")
            for a in ARMS:
                (out / f"judged-{a}").mkdir(parents=True)
                for f, text in (("verdict.tsv", good), ("core.tsv", ""), ("failures.tsv", ""),
                                ("definitions.tsv", "d\tM\t1\t2\n"),
                                ("missing.tsv", "old\t\n" if a == "rebuilt" else "")):
                    more = extra if (a, f) == (arm, file) else ""
                    # The two runs over the release have the same roots, so a new one is in both.
                    if arm == "frozen" and a == "stock" and f == file == "verdict.tsv":
                        more = extra
                    (out / f"judged-{a}" / f).write_text("" if more is None else text + more)
            arms = {a: read(out / f"judged-{a}") for a in ARMS}
            faults = wrong(arms, {("t", "both")}, {("old", "rebuilt")},
                           {("d\tM\t1\t2", "frozen"), ("d\tM\t1\t2", "rebuilt")})
            if (not faults) != accepted:
                bad += 1
                print(f"ledger: WRONG on {name}: {faults}")
    print(f"ledger: {len(cases)} cases, {bad} wrong")
    return 1 if bad else 0


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["--self-test"]: raise SystemExit(self_test())
        case ["--next", o, _, "cut"]: raise SystemExit(next_cut(Path(o)))
        case ["--next", o, h, "compare"]: raise SystemExit(next_compare(Path(o), Path(h)))
        case [o, h]: raise SystemExit(main(Path(o), Path(h)))
        case _: raise SystemExit(f"usage: {__doc__}")
