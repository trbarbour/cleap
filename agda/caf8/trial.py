#!/usr/bin/env python3
"""The split audit of step CAF8 against the present gate (doc/reports/REPORT-CAF8.md). Everything happens on copies. Needs Nix.

    trial.py mutants [NAME...]     the changed studies of CAF3's mutants.py: both audits on each, a quarter of an hour
    trial.py roots                 changes that matter because the roots are divided, the same way
    trial.py faults                the plan, the evidence or a job isn't what it should be: some minutes
    trial.py time ROUNDS LOG       the whole study: the gate, each job by itself, and the verdict, in turn
Exit codes: 0 as expected, 1 not.
"""
from __future__ import annotations

import argparse
import os
import re
import resource
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Callable, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final
from unittest.mock import patch

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "caf3"), str(HERE.parents[1] / "scripts")]
sys.dont_write_bytecode = True

import change_routes                    # noqa: E402
import gate                             # noqa: E402
import mutants                          # noqa: E402
import split                            # noqa: E402
from mutants import CORE, LABELS, SMALL, Copy, adding, module, root, support    # noqa: E402

SPLIT: Final = [sys.executable, str(HERE / "split.py")]


def start_of(at: Path, roots: Sequence[str]) -> None:
    """CAF3's small study as a repository."""
    at.mkdir()
    mutants.baseline(at, roots)


@dataclass(frozen=True)
class Said:
    code: int
    findings: tuple[str, ...]
    unknown: tuple[str, ...]
    result: str             # the gate's file, or nothing
    text: str


def said(command: Sequence[str], result: Path) -> Said:
    r = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    lines = r.stderr.splitlines()
    # The jobs of `whole` speak first. The verdict is what comes after them, and it has its own lines for the whole.
    find = tuple(sorted(l[12:] for l in lines if l.startswith("FINDING")))
    none = tuple(l[12:] for l in lines if l.startswith("NO VERDICT"))
    return Said(r.returncode, find, none, result.read_text(encoding="utf-8") if result.exists() else "", r.stdout + r.stderr)


def reasons(unknown: Sequence[str]) -> set[str]:
    """What stands in the way, without the names of temporary directories and of the job that met it."""
    out = set()
    for line in unknown:
        what, _, rest = line.partition(": ")
        for part in re.split(r"; (?=job \d: )", rest):
            out.add(what + ": " + re.sub(r"/tmp/\S*?/agda/|/tmp/\S*?/study/|/tmp/tmp\.\w+/audit/study/", "", re.sub(r"^job \d: ", "", part)))
    return out


def compare(name: str, repo: Path, base: str, scratch: Path) -> tuple[Said, Said]:
    now = said([sys.executable, str(repo / "agda/caf3/gate.py"), "check", "--base", base, "--result", str(scratch / "now.tsv")], scratch / "now.tsv")
    two = said([*SPLIT, "--repo", str(repo), "whole", str(scratch / "split"), "--base", base, "--result", str(scratch / "two.tsv")], scratch / "two.tsv")
    return now, two


def equal(now: Said, two: Said) -> bool:
    # In `two` a job that fails says so itself before the verdict does: those lines are the verdict's reasons too, or say that there is no plan.
    return now.code == two.code and now.findings == two.findings and now.result == two.result and reasons(now.unknown) <= reasons(two.unknown)


def differential(name: str, start: Path, at: Path, change: Callable[[Copy], None], code: int, apart: int | None) -> tuple[bool, str]:
    subprocess.run(["cp", "-r", str(start), str(at)], check=True)
    change(Copy(at / "agda"))
    mutants.commit(at)
    scratch = at.with_name(at.name + "-scratch")
    scratch.mkdir()
    base = "HEAD^1" if not (at / "agda/no-base").exists() else "0" * 40
    now, two = compare(name, at, base, scratch)
    ok = now.code == code and (equal(now, two) if apart is None else two.code == apart)
    text = f"{'ok    ' if ok else 'FAILED'}  exit {now.code} and {two.code}, {len(now.findings)} and {len(two.findings)} findings  {name}\n"
    subprocess.run(["rm", "-rf", str(at), str(scratch)], check=True)
    return ok, text if ok else text + f"--- now\n{now.text}--- two jobs\n{two.text}"


@dataclass(frozen=True)
class Case:
    name: str
    change: Callable[[Copy], None]
    code: int
    roots: tuple[str, ...] = SMALL
    apart: int | None = None        # the jobs' exit code, if it isn't one run's: both refuse, for another reason


def bound(name: str, *imports: str) -> str:
    """A module that binds a builtin which nothing in the small study binds or uses."""
    return module(name, "Kics.Base", *imports) + "number : {A : Set} → A → A\nnumber x = x\n{-# BUILTIN FROMNAT number #-}\n"


def shares_of(c: Copy) -> list[list[str]]:
    roots = [(e.path, gate.CLASS[e.kind]) for e in gate.read_inventory(gate.tsv_files(c.agda / gate.INVENTORY))[0].values() if e.kind in gate.ROOTS]
    return [[path for path, _ in s] for s in split.divide(c.agda, roots, split.read_cost(split.COST))]


def rooted(directory: str, name: str) -> tuple[str, ...]:
    return ("core-root", f"clients/{directory}/{name}.agda", CORE)


def two_places(first: Mapping[str, str], second: Mapping[str, str]) -> Callable[[Copy], None]:
    """New roots for both jobs. The first ones join the small study's own directory, whose roots stay together; the others are a
    study by themselves, which goes to the other job. If they don't, the case tests nothing, and stops."""
    def change(c: Copy) -> None:
        paths = [[rooted(d, n) for n in fs] for d, fs in (("CA9A", first), ("CA99", second))]
        for lines, files in zip(paths, (first, second)):
            for (_, path, _), text in zip(lines, files.values()):
                c.add(path, text)
        c.admit(*paths[0], *paths[1])
        one, two = shares_of(c)
        assert {l[1] for l in paths[0]} <= set(one) and {l[1] for l in paths[1]} == set(two), (one, two)
    return change


STRICT: Final = "Agda.Builtin.Strict"
FORCE: Final = module("CA99.Force") + "open import Agda.Primitive\nprimitive\n  primForce : ∀ {a b} {A : Set a} {B : A → Set b} (x : A) → (∀ x → B x) → B x\n"
WRONG: Final = module("{}", "Kics.Base") + "open Kics.Base\nwrong : 1 ≡ 2\nwrong = refl\n"

def shared_low(c: Copy) -> None:
    two_places({"A": module("CA9A.A", "Low")}, {"B": module("CA99.B", "Low")})(c)
    c.add("src/Low.agda", module("Low", STRICT))
    c.text("caf3/inventory/NEW.tsv", lambda t: t + f"core\tsrc/Low.agda\t{CORE}\n")


ROOTS: Final[tuple[Case, ...]] = (
    Case("a forbidden import in the first job", two_places({"A": module("CA9A.A", STRICT)}, {"B": module("CA99.B")}), 1),
    Case("a forbidden import in the second job", two_places({"A": module("CA9A.A")}, {"B": module("CA99.B", STRICT)}), 1),
    Case("a forbidden import in both", two_places({"A": module("CA9A.A", STRICT)}, {"B": module("CA99.B", STRICT)}), 1),
    Case("one module with a forbidden import below roots of both jobs", shared_low, 1),
    Case("a false statement in the second job", two_places({"A": module("CA9A.A")}, {"B": WRONG.replace("{}", "CA99.B")}), 2),
    Case("false statements in both", two_places({"A": WRONG.replace("{}", "CA9A.A")}, {"B": WRONG.replace("{}", "CA99.B")}), 2),
    Case("twin: two sound roots", two_places({"A": module("CA9A.A")}, {"B": module("CA99.B")}), 0),
    Case("a builtin bound in one job alone, and Agda's own module for it in the other", two_places({"A": bound("CA9A.A")}, {"B": module("CA99.B", "Agda.Builtin.FromNat")}), 2, apart=1),
    Case("a builtin bound in both jobs, by two modules", two_places({"A": bound("CA9A.A")}, {"B": bound("CA99.B")}), 2, apart=1),
    Case("a builtin bound twice in one job", two_places({"A": bound("CA9A.A"), "B": bound("CA9A.B")}, {"C": module("CA99.C", "Kics.Base")}), 2),
    # Since 26 December no audited module may declare a primitive or bind a builtin: the report's section 8.
    Case("a builtin bound in one place", two_places({"A": bound("CA9A.A")}, {"B": module("CA99.B", "Kics.Base")}), 1),
    Case("core declares primForce itself, without Agda.Builtin.Strict", adding({"Force": FORCE}, root("Force")), 1),
)


def run_differential(chosen: Sequence[Case]) -> int:
    with tempfile.TemporaryDirectory(prefix="caf8-trial-") as d, ThreadPoolExecutor(os.cpu_count() or 1) as pool:
        starts = {roots: Path(d) / f"start{i}" for i, roots in enumerate({c.roots: None for c in chosen})}
        for roots, at in starts.items():
            start_of(at, roots)
        results = [pool.submit(differential, c.name, starts[c.roots], Path(d) / f"copy{i}", c.change, c.code, c.apart) for i, c in enumerate(chosen)]
        good = 0
        for r in results:
            ok, text = r.result()
            good += ok
            print(text, end="", flush=True)
    print(f"{good} of {len(results)} as expected: the same exit code, findings, reasons and result file, or each its own exit code where that is said")
    return 0 if good == len(results) else 1


# Faults of the machinery.

@dataclass(frozen=True)
class Bench:
    """A small study with its plan and both results, which each fault then changes."""
    repo: Path
    plan: Path
    evidence: tuple[Path, Path]

    def verdict(self, *evidence: Path, plan: Path | None = None, base: str = "HEAD^1") -> tuple[int, str]:
        r = subprocess.run([*SPLIT, "--repo", str(self.repo), "verdict", str(plan or self.plan), *map(str, evidence or self.evidence), "--base", base],
                           stdin=subprocess.DEVNULL, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr


def split_py(repo: Path, *args: str) -> tuple[int, str]:
    r = subprocess.run([*SPLIT, "--repo", str(repo), *args], stdin=subprocess.DEVNULL, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def faults() -> int:
    good = total = 0

    def expect(name: str, got: tuple[int, str], code: int, says: str) -> None:
        nonlocal good, total
        ok = got[0] == code and says in got[1]
        good, total = good + ok, total + 1
        print(f"{'ok    ' if ok else 'FAILED'}  exit {got[0]}  {name}: {says}" + ("" if ok else "\n" + got[1]), flush=True)

    with tempfile.TemporaryDirectory(prefix="caf8-trial-") as d:
        at = Path(d)
        repo = at / "study"
        start_of(repo, SMALL)
        adding({"Print": ["Kics.Base", STRICT]}, support("Print"))(Copy(repo / "agda"))
        mutants.commit(repo)
        plan, one, two = at / "plan.json", at / "one.json", at / "two.json"
        assert split_py(repo, "plan", str(plan), "--base", "HEAD^1")[0] == 0
        with ThreadPoolExecutor(2) as pool:
            assert [r[0] for r in pool.map(lambda j: split_py(repo, "job", str(j[0]), str(plan), str(j[1])), ((1, one), (2, two)))] == [0, 0]
        bench = Bench(repo, plan, (one, two))
        p, a, b = split.read_plan(plan), split.read_collected(one), split.read_collected(two)
        at_fault = at / "changed.json"

        def with_plan(new: split.Plan, honest: bool) -> tuple[int, str]:
            """Another plan. If the jobs are honest about it, their results name it."""
            at_fault.write_text(new.text(), encoding="utf-8")
            paths = []
            for r in (a, b):
                paths.append(at / f"for-{r.job}.json")
                paths[-1].write_text(replace(r, plan=new.digest if honest else r.plan).text(), encoding="utf-8")
            return bench.verdict(*paths, plan=at_fault)

        def with_second(new: split.Collected) -> tuple[int, str]:
            at_fault.write_text(new.text(), encoding="utf-8")
            return bench.verdict(one, at_fault)

        def without_line(r: split.Collected, start: str) -> split.Collected:
            lines = r.out.splitlines()
            kept = [l for l in lines[:-1] if not l.startswith(start)]
            assert len(kept) < len(lines) - 1, start
            return replace(r, out="\n".join(kept) + f"\nend\t{len(kept)}\n")

        def with_line(r: split.Collected, line: str) -> split.Collected:
            lines = r.out.splitlines()[:-1] + [line]
            return replace(r, out="\n".join(lines) + f"\nend\t{len(lines)}\n")

        expect("as it is", bench.verdict(), 0, "gate: passed")
        expect("the results in the other order", bench.verdict(two, one), 0, "gate: passed")
        # The plan.
        (first, *rest), second = p.shares
        not_ours = "the plan isn't the one that this checkout has"
        expect("a root missing from the plan", with_plan(replace(p, shares=(tuple(rest), second)), True), 2, not_ours)
        expect("a root in both shares", with_plan(replace(p, shares=((first, *rest), (first, *second))), True), 2, not_ours)
        expect("a root moved to the other job", with_plan(replace(p, shares=(tuple(rest), (*second, first))), True), 2, not_ours)
        expect("a root with another class", with_plan(replace(p, shares=(((first[0], "support"), *rest), second)), True), 2, not_ours)
        expect("no plan", bench.verdict(plan=at / "nowhere.json"), 2, "there is no plan nowhere.json")
        expect("another base", bench.verdict(base="HEAD"), 2, not_ours)
        # The results.
        expect("one result is missing", bench.verdict(one, at / "nowhere.json"), 2, "there is no evidence nowhere.json")
        expect("one result alone", bench.verdict(one), 2, "the results are those of the jobs [1]")
        expect("the same result twice", bench.verdict(one, one), 2, "the results are those of the jobs [1, 1]")
        expect("a third result", bench.verdict(one, two, two), 2, "the results are those of the jobs [1, 2, 2]")
        expect("a result under the other job's number", with_second(replace(a, job=2)), 2, "the evidence is about other roots than those asked for")
        root_line = next(l for l in b.out.splitlines() if l.startswith("root\t"))
        expect("a root missing from a result", with_second(without_line(b, root_line)), 2, "the evidence is about other roots than those asked for")
        other = next(l for l in a.out.splitlines() if l.startswith("root\t"))
        expect("the other job's root in a result too", with_second(with_line(b, other)), 2, "the evidence is about other roots than those asked for")
        expect("a module missing from a result", with_second(without_line(b, "module\tKics.Base\t")), 2, "the evidence isn't closed")
        expect("a shared module with fewer imports in one result", with_second(without_line(b, "import\tKics.Base\tAgda.Builtin.Bool")), 2, "the jobs disagree about Kics.Base")
        expect("a shared module that breaks a rule in one result only", with_second(with_line(b, "breach\tKics.Base\tpostulates x")), 2, "the jobs disagree about Kics.Base")
        expect("the collector failed in one job", with_second(replace(b, code=137, out="")), 2, "job 2: the collector of evidence ended with exit code 137")
        expect("the collector's output is cut", with_second(replace(b, out=b.out[:-9])), 2, "job 2: the evidence isn't whole")
        whole = two.read_text(encoding="utf-8")
        for part in (0.0, 0.5, 1.0):
            at_fault.write_text(whole[:int(part * (len(whole) - 1))], encoding="utf-8")
            expect(f"a file cut after {part:.0%}, without its end", bench.verdict(one, at_fault), 2, "isn't whole" if part < 1 else "isn't a file of the form")
        expect("another toolchain", with_second(replace(b, toolchain=a.toolchain[:-5] + "x.drv")), 2, "the jobs had different toolchains")
        expect("made for another plan", with_second(replace(b, plan="0" * 64)), 2, "job 2 worked on another plan")
        expect("made from another tree", with_second(replace(b, tree="0" * 40)), 2, "job 2 read another commit")
        # A job is killed: no file, and so no verdict.
        late = at / "late.json"
        job = subprocess.Popen([*SPLIT, "--repo", str(repo), "job", "2", str(plan), str(late)], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
        time.sleep(5)
        os.killpg(job.pid, signal.SIGKILL)
        expect("a job is killed", (job.wait(), "" if late.exists() else "it leaves no result"), -9, "it leaves no result")
        expect("the verdict after that", bench.verdict(one, late), 2, "there is no evidence late.json")
        # Interfaces that lie in the checkout, unseen by git: the job has a copy without them.
        (repo / ".git/info/exclude").write_text("_build\n")
        lying = repo / "agda/_build/2.8.0.2/agda/src/Kics/Base.agdai"
        lying.parent.mkdir(parents=True)
        lying.write_bytes(b"from a worker of CAF7")
        again = at / "again.json"
        assert split_py(repo, "job", "2", str(plan), str(again))[0] == 0
        expect("interfaces lie in the checkout", (0 if again.read_text() == whole else 1, "the same result, byte for byte"), 0, "the same result, byte for byte")
        # The checkout changes.
        (repo / "agda/src/Kics/Base.agda").write_text((repo / "agda/src/Kics/Base.agda").read_text() + "-- x\n")
        expect("a job on changed files", split_py(repo, "job", "1", str(plan), str(late)), 2, "aren't those of the commit")
        expect("the verdict on changed files", bench.verdict(), 2, "aren't those of the commit")
        mutants.commit(repo)
        expect("a job on another commit than the plan's", split_py(repo, "job", "1", str(plan), str(late)), 2, "the plan is for commit")
        expect("the plan and the results of the commit before", bench.verdict(base=p.base or ""), 2, not_ours)
        new = at / "new.json"
        assert split_py(repo, "plan", str(new), "--base", p.base or "")[0] == 0
        expect("the results of the commit before, with the new plan", bench.verdict(plan=new, base=p.base or ""), 2, "job 1 worked on another plan")
        digest = split.read_plan(new).digest
        one.write_text(replace(a, plan=digest).text(), encoding="utf-8")
        expect("the same, and they claim the new plan", bench.verdict(plan=new, base=p.base or ""), 2, "job 1 read another commit")
        one.write_text(a.text(), encoding="utf-8")
        Copy(repo / "agda").line(LABELS, f"support-root\t{LABELS}\t{CORE}\tit only prints")
        mutants.commit(repo)
        code, text = bench.verdict(base=p.base or "")
        expect("the inventory changed after the plan", (code, text), 2, not_ours)
        expect("and the gate's own finding about that change is still there", (code, text), 2, "to 'support-root | --safe --cubical-compatible', and no line that this change adds")

    # `all green`, if CI had the jobs in its matrix and the verdict as one more job: scripts/change_routes.py with one more name.
    with patch.object(change_routes, "AGDA_JOBS", ("agda", "agda-verdict")):
        def green(agda: str, verdict: str | None) -> tuple[int, str]:
            result = {"changes": "success", "scripts": "success", "agda": agda} | {j: "skipped" for j in change_routes.LEAN_JOBS} | ({"agda-verdict": verdict} if verdict else {})
            needs: dict[str, object] = {j: {"result": r, "outputs": {"lean": "false", "agda": "true"} if j == "changes" else {}} for j, r in result.items()}
            why = change_routes.refusal(needs)
            return (1, why) if why else (0, "all green")
        expect("all green: jobs and verdict succeeded", green("success", "success"), 0, "all green")
        for bad in ("failure", "cancelled", "skipped"):
            expect(f"all green: the verdict ended as {bad}", green("success", bad), 1, f"agda-verdict: {bad}, must be success")
        expect("all green: there is no verdict", green("success", None), 1, "unexpected jobs")
        expect("all green: a job was lost, whatever the verdict says", green("cancelled", "success"), 1, "agda: cancelled, must be success")
    print(f"{good} of {total} as expected")
    return 0 if good == total else 1


# Time.

class Memory:
    """The resident memory of all processes below this one, read five times a second."""
    def __init__(self) -> None:
        self.peak_kb = 0
        self.done = threading.Event()
        self.thread = threading.Thread(target=self.watch, daemon=True)
        self.thread.start()

    def watch(self) -> None:
        page = os.sysconf("SC_PAGE_SIZE") // 1024
        while not self.done.wait(0.2):
            parent, size = {}, {}
            for p in Path("/proc").iterdir():
                if p.name.isdigit():
                    try:
                        f = (p / "stat").read_text().rsplit(")", 1)[1].split()
                        parent[int(p.name)], size[int(p.name)] = int(f[1]), int(f[21]) * page
                    except (OSError, IndexError, ValueError):
                        continue
            below, me = 0, os.getpid()
            for pid in parent:
                up = pid
                while up in parent and up != me:
                    up = parent[up]
                below += size[pid] if up == me and pid != me else 0
            self.peak_kb = max(self.peak_kb, below)

    def stop(self) -> int:
        self.done.set()
        self.thread.join()
        return self.peak_kb


def clocked(command: Sequence[str]) -> tuple[int, float, float, int]:
    memory, before, start = Memory(), resource.getrusage(resource.RUSAGE_CHILDREN), time.monotonic()
    code = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode
    wall, after = time.monotonic() - start, resource.getrusage(resource.RUSAGE_CHILDREN)
    return code, wall, after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime, memory.stop()


def timed(rounds: int, log: Path, revision: str) -> int:
    with tempfile.TemporaryDirectory(prefix="caf8-time-") as d:
        at, repo = Path(d), Path(d) / "study"
        subprocess.run(["git", "clone", "-q", "--no-checkout", str(HERE.parents[1]), str(repo)], check=True)
        subprocess.run(["git", "checkout", "-q", "--detach", revision], cwd=repo, check=True)
        plan = at / "plan.json"
        assert split_py(repo, "plan", str(plan), "--base", "HEAD^1")[0] == 0
        split.toolchain_of(repo / "agda")       # warm: Nix's own files, and what the page cache then holds
        same = True
        for n in range(1, rounds + 1):
            now, two, ev = at / f"now-{n}.tsv", at / f"two-{n}.tsv", [at / f"{j}-{n}.json" for j in split.JOBS]
            steps: list[tuple[str, list[str]]] = [("gate", [sys.executable, str(repo / "agda/caf3/gate.py"), "check", "--base", "HEAD^1", "--result", str(now)])]
            jobs = [(f"job {j}", [*SPLIT, "--repo", str(repo), "job", str(j), str(plan), str(ev[j - 1])]) for j in split.JOBS]
            steps = jobs[::-1] + steps if n % 2 == 0 else steps + jobs
            steps.append(("verdict", [*SPLIT, "--repo", str(repo), "verdict", str(plan), *map(str, ev), "--base", "HEAD^1", "--result", str(two)]))
            for name, command in steps:
                code, wall, cpu, peak = clocked(command)
                line = f"{n}\t{name}\t{code}\t{wall:.1f}\t{cpu:.1f}\t{peak // 1024}"
                print(line, flush=True)
                with log.open("a", encoding="utf-8") as f:
                    f.write(line + "\n")
            same = same and now.read_bytes() == two.read_bytes()
            for j, e in zip(split.JOBS, ev):
                subprocess.run(["cp", str(e), str(log.parent / f"evidence-{j}.json")], check=True)
        print("the result files are the same, byte for byte" if same else "the result files DIFFER")
        return 0 if same else 1


def main() -> int:
    ap = argparse.ArgumentParser(prog="trial.py")
    sub = ap.add_subparsers(dest="command", required=True)
    sub.add_parser("mutants").add_argument("names", nargs="*")
    sub.add_parser("roots")
    sub.add_parser("faults")
    t = sub.add_parser("time")
    t.add_argument("rounds", type=int)
    t.add_argument("log", type=Path)
    t.add_argument("--from", dest="revision", default="HEAD")
    a = ap.parse_args()
    match a.command:
        case "mutants":
            return run_differential([Case(m.name, m.change, m.code, m.roots) for m in mutants.MUTANTS if not a.names or m.name in a.names])
        case "roots":
            return run_differential(ROOTS)
        case "faults":
            return faults()
        case _:
            return timed(a.rounds, a.log, a.revision)


if __name__ == "__main__":
    sys.exit(main())
