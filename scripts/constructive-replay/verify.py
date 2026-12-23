#!/usr/bin/env python3
"""Runs the demonstration and compares every result with `expected.tsv`.

    ./verify.py [--toolchains DIR] [--work DIR] [--write]

The exit code is 0 if each case ended exactly as expected: a certificate where one is expected, and a
refusal for the expected reason where a refusal is. `--write` writes the table instead of comparing it.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from collections.abc import Callable, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Final

import judge

HERE: Final = Path(__file__).resolve().parent
LEAN: Final = HERE / "lean"
#: What the policy lets a proof use. A theorem's budget is the part of it that the baseline version uses.
POLICY: Final = frozenset({"propext", "Quot.sound"})
CHOICE: Final = "Classical.choice"
COLUMNS: Final = ("source", "case", "stock axioms", "choice comes from", "checkers that accept", "verdict",
                  "target axioms", "statement", "reason")
FIXTURES: Final = ("and_swap", "succ_le", "half_le", "countdown_succ", "exists_length", "exists_length_chosen")


class Broken(Exception):
    """The demonstration itself failed, which is no verdict about anything."""


@dataclass(frozen=True)
class Toolchain:
    pin: judge.Pin
    root: Path

    def run(self, tool: str, *args: str, path: str | None = None, out: Path | None = None,
            may_fail: bool = False) -> subprocess.CompletedProcess[str]:
        env = {"PATH": f"{self.root}/bin:/usr/bin:/bin", "HOME": os.environ.get("HOME", "/")}
        if path is not None:
            env["LEAN_PATH"] = path
        command = [str(self.root / "bin" / tool), *args]
        if out is None:
            done = subprocess.run(command, env=env, capture_output=True, text=True, check=False)
        else:
            with out.open("w") as file:
                done = subprocess.run(command, env=env, stdout=file, stderr=subprocess.PIPE, text=True, check=False)
        if done.returncode != 0 and not may_fail:
            raise Broken(f"{tool} {' '.join(args)}: exit {done.returncode}: {done.stdout or ''}{done.stderr}")
        return done

    def compile(self, name: str, into: Path) -> None:
        into.mkdir(parents=True, exist_ok=True)
        self.run("lean", f"--root={LEAN}", "-o", str(into / f"{name}.olean"), str(LEAN / f"{name}.lean"))

    def export(self, module: str, constants: Sequence[str], path: str, out: Path) -> None:
        self.run("leanexport", module, "--", *constants, path=path, out=out)


def toolchains(where: Path) -> dict[str, Toolchain]:
    pins = json.loads((HERE / "pins.json").read_text())
    out: dict[str, Toolchain] = {}
    for role, pin in pins.items():
        tc = Toolchain(judge.Pin(pin["version"], pin["githash"]), where / f"lean-{pin['version']}-linux")
        if not (tc.root / "bin" / "lean").exists():
            raise Broken(f"{tc.root} isn't there: run ./setup.sh")
        found = judge.Pin(tc.run("lean", "--short-version").stdout.strip(), tc.run("lean", "--githash").stdout.strip())
        if found != tc.pin:
            raise Broken(f"{tc.root} is {found}, not {tc.pin}")
        out[role] = tc
    return out


@dataclass(frozen=True)
class Row:
    source: str
    case: str
    stock_axioms: str = "-"
    choice_from: str = "-"
    checkers: str = "-"
    verdict: str = "-"
    target_axioms: str = "-"
    statement: str = "-"
    reason: str = "-"

    def text(self) -> str:
        return "\t".join((self.source, self.case, self.stock_axioms, self.choice_from, self.checkers, self.verdict,
                          self.target_axioms, self.statement, self.reason))


def listed(names: Sequence[str]) -> str:
    return ", ".join(names) if names else "none"


def choice_from(terms: judge.Terms, stock: judge.Export, root: str) -> str:
    """Whether the stock theorem reaches choice through the recursion, by another path, or both."""
    whole = judge.walk(terms, stock, root)
    if CHOICE not in whole.axioms:
        return "none"
    # The same graph with the bodies of the recursion taken out: what is left is a path of its own.
    cut = {n: replace(d, value=None) if n in judge.SWAPS else d for n, d in stock.decls.items()}
    own = CHOICE in judge.walk(terms, replace(stock, decls=cut), root).axioms
    through = any(n in whole.came for n in judge.SWAPS)
    return " and ".join(w for w, holds in (("recursion", through), ("own use", own)) if holds)


def certified(row: Row, v: judge.Verdict) -> Row:
    """The judge has found nothing. The kernel has the last word, and a checker that objects is named."""
    row = replace(row, target_axioms=listed(v.target.axioms),
                  statement=f"read over {listed(v.read_over)}" if v.read_over else "unchanged")
    accepted = row.checkers.split(", ")
    if row.checkers == "all":
        return replace(row, verdict="certified")
    if {"kernel", "con-leche", "con-ron"} <= set(accepted):
        return replace(row, verdict="certified, with an objection", reason=f"accepted only by {row.checkers}")
    return replace(row, reason=f"accepted only by {row.checkers}")


class Demonstration:
    def __init__(self, tcs: dict[str, Toolchain], work: Path) -> None:
        self.baseline, self.target, self.source = tcs["baseline"], tcs["target"], tcs["source"]
        self.work = work
        self.real = work / "Realisation.ndjson"
        for tc in (self.baseline, self.target, self.source):
            tc.compile("Fixtures", self.modules(tc))
        for tc in (self.target, self.source):
            tc.compile("Unfold", self.modules(tc))
        self.source.compile("SameKernel", self.modules(self.source))
        self.target.compile("Realisation", self.modules(self.target))
        constants = [*judge.SWAPS.values(), *(f"Realisation.{q}" for q in judge.QUOTIENT)]
        self.target.export("Realisation", constants, self.search(self.target), self.real)

    def modules(self, tc: Toolchain) -> Path:
        return self.work / tc.pin.version

    def search(self, tc: Toolchain) -> str:
        """Where a version finds the modules built for it."""
        return str(self.modules(tc))

    def boundary(self) -> list[Row]:
        """The restriction, and its control, on each version."""
        rows = []
        for tc in (self.baseline, self.target, self.source):
            for name in ("ToProp", "ToData"):
                done = tc.run("lean", str(LEAN / f"{name}.lean"), may_fail=True)
                message = " ".join(done.stdout.split()).partition("error: ")[2]
                rows.append(Row(tc.pin.version, name, verdict="refused" if done.returncode else "accepted",
                                reason=message or "-"))
        return rows

    def budget(self, fixture: str) -> frozenset[str]:
        file = self.work / f"baseline.{fixture}.ndjson"
        self.baseline.export("Fixtures", [f"Fixture.{fixture}"], self.search(self.baseline), file)
        terms = judge.Terms()
        return POLICY & set(judge.walk(terms, judge.load(file, terms), f"Fixture.{fixture}").axioms)

    def checkers(self, file: Path, budget: frozenset[str]) -> str:
        """The programs that accept every proof in `file`: the kernel of the target version, three checkers
        that are independent of it, and the kernel of the baseline version."""
        config = file.with_suffix(".nanoda.json")
        config.write_text(json.dumps({
            "export_file_path": str(file), "permitted_axioms": sorted(budget), "unpermitted_axiom_hard_error": True,
            "nat_extension": True, "string_extension": True, "num_threads": 2}))
        runs: list[tuple[str, Toolchain, tuple[str, ...]]] = [
            ("kernel", self.target, ("leanchecker", "--from-export", str(file))),
            ("nanoda", self.target, ("nanoda_bin", str(config))),
            ("con-leche", self.target, ("con-leche", "--verified", str(file))),
            ("con-ron", self.target, ("con-ron", "--verified", str(file))),
            ("baseline kernel", self.baseline, ("leanchecker", "--from-export", str(file)))]
        return self.accepted(file, runs)

    def accepted(self, file: Path, runs: Sequence[tuple[str, Toolchain, tuple[str, ...]]]) -> str:
        accepted = []
        for name, tc, (tool, *args) in runs:
            done = tc.run(tool, *args, may_fail=True)
            (file.parent / f"{file.stem}.{name.replace(' ', '-')}.log").write_text(done.stdout + done.stderr)
            if done.returncode == 0:
                accepted.append(name)
        return "all" if len(accepted) == len(runs) else listed(accepted)

    def verdict(self, source: Toolchain, case: str, root: str, stock: Path, target: Path, budget: frozenset[str]) -> Row:
        """The verdict on a target file."""
        terms = judge.Terms()
        export = judge.load(stock, terms)
        row = Row(source.pin.version, case, listed(judge.walk(terms, export, root).axioms),
                  choice_from(terms, export, root), self.checkers(target, budget), "refused")
        try:
            v = judge.judge(stock, target, self.real, root, budget, source.pin, self.target.pin)
        except judge.Refusal as e:
            return replace(row, reason=str(e))
        return certified(row, v)

    def replay(self, source: Toolchain, module: str, root: str, budget: frozenset[str]) -> tuple[Row, Path, Path]:
        """The theorem `root` of `source`, in the kernel of the target version."""
        case = root.removeprefix("Fixture.")
        stem = f"{source.pin.version}.{case}"
        stock, target, report = (self.work / f"{stem}.{s}" for s in ("stock.ndjson", "target.ndjson", "report.tsv"))
        source.export(module, [root], self.search(source), stock)
        done = self.target.run("lean", "--run", str(LEAN / "Translate.lean"), root, str(stock), str(self.real), str(report),
                               out=target, may_fail=True)
        if done.returncode not in (0, 1) or not report.exists():
            raise Broken(f"Translate on {root}: {done.stderr}")
        lines = [line.split("\t") for line in report.read_text().splitlines() if line]
        refused = "; ".join(f"not replayed: {n}: {why.partition(',')[0]}" for k, n, why in lines if k == "refused")
        if done.returncode == 0:
            return self.verdict(source, case, root, stock, target, budget), stock, target
        terms = judge.Terms()
        export = judge.load(stock, terms)
        row = Row(source.pin.version, case, listed(judge.walk(terms, export, root).axioms),
                  choice_from(terms, export, root), verdict="refused", reason=refused)
        return row, stock, target

    def maybe_prop(self) -> Row:
        """The objection of one checker to `succ_le`, without any replay."""
        self.target.compile("MaybeProp", self.modules(self.target))
        file = self.work / "maybe_prop.ndjson"
        self.target.export("MaybeProp", ["maybe_prop"], self.search(self.target), file)
        return Row(self.target.pin.version, "MaybeProp", checkers=self.checkers(file, frozenset()))

    def same_kernel(self, root: str, budget: frozenset[str], module: str = "Fixtures") -> Row:
        """The theorem with one body of core replaced, checked by the source version itself."""
        old, new = "Nat.strongRecOn", "SameKernel.strongRecOn"
        case = root.removeprefix("Fixture.")
        stock = self.work / f"{self.source.pin.version}.{case}.stock.ndjson"
        file = self.work / f"same-kernel.{case}.ndjson"
        done = self.source.run("leanexport", module, "SameKernel", "--", new, root, path=self.search(self.source))
        lines = done.stdout.splitlines()
        names: dict[int, str] = {0: ""}
        body: int | None = None
        for i, line in enumerate(lines):
            r = json.loads(line)
            if "in" in r:
                judge.read_name(r, names)
            elif "def" in r and names[r["def"]["name"]] == new:
                body = r["def"]["value"]
            elif "def" in r and names[r["def"]["name"]] == old:
                if body is None:
                    raise Broken(f"{new} comes after {old}")
                r["def"]["value"] = body
                lines[i] = json.dumps(r, sort_keys=True, separators=(",", ":"))
        file.write_text("\n".join(lines) + "\n")
        checkers = self.accepted(file, [
            (name, self.source, (tool, *flags, str(file)))
            for name, tool, *flags in (("kernel", "leanchecker", "--from-export"),
                                       ("con-leche", "con-leche", "--verified"), ("con-ron", "con-ron", "--verified"))])
        terms = judge.Terms()
        export = judge.load(stock, terms)
        row = Row(self.source.pin.version, f"{case}, same kernel", listed(judge.walk(terms, export, root).axioms),
                  choice_from(terms, export, root), checkers, "refused")
        try:
            return certified(row, judge.judge_same_kernel(stock, file, root, budget, self.source.pin, (old, new)))
        except judge.Refusal as e:
            return replace(row, reason=str(e))

    def tampered(self, stock: Path, target: Path, budget: frozenset[str]) -> list[Row]:
        """Faults put into the files of `half_le` by hand."""
        root, lemma = "Fixture.half_le", "Nat.div_le_self"
        lines = target.read_text().splitlines()
        names: dict[int, str] = {0: ""}
        where: dict[str, int] = {}
        for i, line in enumerate(lines):
            r = json.loads(line)
            if "in" in r:
                judge.read_name(r, names)
            elif "thm" in r:
                where[names[r["thm"]["name"]]] = i

        def theorem(name: str) -> dict[str, Any]:
            return dict(json.loads(lines[where[name]])["thm"])

        def conclusion(ls: list[str]) -> None:
            other = theorem("Nat.le_refl")
            ls[where[root]] = json.dumps(
                {"thm": {**theorem(root), "type": other["type"], "value": other["value"]}})

        def as_axiom(ls: list[str]) -> None:
            t = theorem(lemma)
            ls[where[lemma]] = json.dumps({"axiom": {
                "name": t["name"], "levelParams": t["levelParams"], "type": t["type"], "isUnsafe": False}})

        def without(ls: list[str]) -> None:
            del ls[where[lemma]]

        def lost(ls: list[str]) -> None:
            del ls[where[root]]

        def renamed(ls: list[str]) -> None:
            """The same proof under the name `«Fixture.half_le»`, which has one component and not two."""
            new = max(names) + 1
            ls[where[root]:where[root] + 1] = [
                json.dumps({"in": new, "str": {"pre": 0, "str": root}}),
                json.dumps({"thm": {**theorem(root), "name": new, "all": [new]}})]

        def case(name: str, change: Callable[[list[str]], None]) -> Row:
            copy = list(lines)
            change(copy)
            file = self.work / f"tampered.{name.replace(' ', '-')}.ndjson"
            file.write_text("\n".join(copy) + "\n")
            return self.verdict(self.source, name, root, stock, file, budget)

        rows = [case("another conclusion", conclusion), case("a proof made an axiom", as_axiom),
                case("a missing dependency", without), case("the theorem left out", lost),
                case("a name of one component", renamed)]
        text = stock.read_text()
        if self.source.pin.githash not in text:
            raise Broken("the stock export doesn't name its revision")
        other = self.work / "tampered.another-pin.stock.ndjson"
        other.write_text(text.replace(self.source.pin.githash, "0" * 40, 1))
        rows.append(self.verdict(self.source, "another source revision", root, other, target, budget))
        return rows

    def run(self) -> list[Row]:
        rows = self.boundary()
        files: dict[tuple[str, str], tuple[Path, Path]] = {}
        budgets = {f: self.budget(f) for f in FIXTURES}
        for source in (self.target, self.source):
            for fixture in FIXTURES:
                row, stock, target = self.replay(source, "Fixtures", f"Fixture.{fixture}", budgets[fixture])
                files[source.pin.version, fixture] = stock, target
                rows.append(row)
            rows.append(self.replay(source, "Unfold", "Fixture.stock_body", POLICY)[0])
        rows.append(self.maybe_prop())
        rows += [self.same_kernel(f"Fixture.{f}", budgets[f]) for f in ("succ_le", "half_le", "exists_length")]
        rows += self.tampered(*files[self.source.pin.version, "half_le"], budgets["half_le"])
        # The stock proof itself, offered as its own replay.
        stock, _ = files[self.target.pin.version, "half_le"]
        rows.append(self.verdict(self.target, "no replay at all", "Fixture.half_le", stock, stock, budgets["half_le"]))
        return rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--toolchains", type=Path, default=HERE / "toolchains")
    parser.add_argument("--work", type=Path, help="keep the files here (default: a temporary directory)")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        work: Path = args.work or Path(scratch)
        work.mkdir(parents=True, exist_ok=True)
        try:
            rows = Demonstration(toolchains(args.toolchains.resolve()), work.resolve()).run()
        except Broken as e:
            print(f"The demonstration couldn't run. {e}", file=sys.stderr)
            return 2
    expected = HERE / "expected.tsv"
    if args.write:
        expected.write_text("\t".join(COLUMNS) + "\n" + "".join(row.text() + "\n" for row in rows))
        return 0
    want = {tuple(line.split("\t")[:2]): line for line in expected.read_text().splitlines()[1:]}
    wrong = 0
    for row in rows:
        line = want.pop((row.source, row.case), "(not expected at all)")
        ok = line == row.text()
        wrong += not ok
        print(f"{'ok   ' if ok else 'WRONG'} {row.source:11} {row.case:25} {row.verdict}".rstrip(" -"))
        if not ok:
            print(f"      expected: {line}\n      found:    {row.text()}")
    for line in want.values():
        wrong += 1
        print(f"WRONG no result for: {line}")
    print(f"{len(rows)} cases, {wrong} not as expected")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
