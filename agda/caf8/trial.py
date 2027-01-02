#!/usr/bin/env python3
"""CI's audit by a job for each share, ../caf3/shares.py, against the gate in one run (step CAF8, doc/reports/REPORT-CAF8.md). Everything happens on copies. Needs Nix.

    trial.py mutants [NAME...]     the changed studies of CAF3's mutants.py: both audits on each, some minutes
    trial.py roots                 changes that matter because the roots are divided, the same way
    trial.py faults                the evidence or a job isn't what it should be: a minute
    trial.py time ROUNDS LOG       the whole study: the gate, each job by itself, and the verdict, in turn
Exit codes: 0 as expected, 1 not.
"""
from __future__ import annotations

import argparse
import io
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
from contextlib import redirect_stderr
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "caf3"))
sys.dont_write_bytecode = True

import gate                             # noqa: E402
import mutants                          # noqa: E402
import shares                           # noqa: E402
from mutants import BORROWS, CORE, DROPPED, LABELS, NUMBER, SMALL, Copy, adding, module, root, support    # noqa: E402

FIRST, SECOND, *OTHERS = shares.SHARES


def shares_py(repo: Path, *args: str) -> list[str]:
    """The study's own copy, as a job runs it in its checkout."""
    return [sys.executable, str(repo / "agda/caf3/shares.py"), *args]


def by_jobs(repo: Path, scratch: Path, *verdict: str) -> list[list[str]]:
    """CI's jobs, one after the other. A job that fails doesn't stop the verdict."""
    files = [str(scratch / f"roots-{n}.json") for n in shares.SHARES]
    return [shares_py(repo, "collect", str(n), f) for n, f in zip(shares.SHARES, files)] + [shares_py(repo, "verdict", *files, *verdict)]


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
        for part in re.split(r"; (?=share \d: )", rest):
            out.add(what + ": " + re.sub(r"/tmp/\S*?/agda/|/tmp/\S*?/study/|/tmp/tmp\.\w+/audit/study/", "", re.sub(r"^share \d: ", "", part)))
    return out


def compare(name: str, repo: Path, base: str, scratch: Path) -> tuple[Said, Said]:
    now = said([sys.executable, str(repo / "agda/caf3/gate.py"), "check", "--base", base, "--result", str(scratch / "now.tsv")], scratch / "now.tsv")
    *jobs, verdict = by_jobs(repo, scratch, "--base", base, "--result", str(scratch / "two.tsv"))
    for job in jobs:
        subprocess.run(job, stdin=subprocess.DEVNULL, capture_output=True)
    two = said(verdict, scratch / "two.tsv")
    return now, two


def equal(now: Said, two: Said) -> bool:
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
    return ok, text if ok else text + f"--- now\n{now.text}--- by jobs\n{two.text}"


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


def rooted(directory: str, name: str) -> tuple[str, ...]:
    return ("core-root", f"clients/{directory}/{name}.agda", CORE)


def two_places(first: Mapping[str, str], second: Mapping[str, str]) -> Callable[[Copy], None]:
    """New roots for two jobs. The first ones join the small study's own directory, whose roots stay together; the others are a
    study by themselves, which goes to another job. Any further job gets a sound study of its own. If it isn't so, the case tests nothing, and stops."""
    def change(c: Copy) -> None:
        paths = [[rooted(d, n) for n in fs] for d, fs in (("CA9A", first), ("CA99", second))]
        for lines, files in zip(paths, (first, second)):
            for (_, path, _), text in zip(lines, files.values()):
                c.add(path, text)
        sound = [rooted(f"CA9B{n}", "Sound") for n in OTHERS]
        for (_, path, _), n in zip(sound, OTHERS):
            c.add(path, module(f"CA9B{n}.Sound"))
        c.admit(*paths[0], *paths[1], *sound)
        found = [set(s) for s in shares.shares_of(c.agda)]
        assert any({l[1] for l in paths[0]} < s for s in found) and all({l[1] for l in ls} in found for ls in (paths[1], *([l] for l in sound))), found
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
    # And it may not use a builtin that it doesn't import: doc/reports/REPORT-CAF9B.md. Agda accepts it only after a
    # module that does, and the roots are imported in the order of their paths, so CA99 comes first.
    Case("a number whose type an earlier module of the same job imports", two_places({"A": NUMBER.replace("CA99.First", "CA9A.A"), "B": BORROWS.replace("CA99.Second", "CA9A.B")}, {"C": module("CA99.C")}), 1),
    Case("the same in a private definition that nothing uses", two_places({"A": NUMBER.replace("CA99.First", "CA9A.A"), "B": DROPPED.replace("CA99.Second", "CA9A.B")}, {"C": module("CA99.C")}), 1),
    Case("a number whose type only a module of the other job imports", two_places({"A": BORROWS.replace("CA99.Second", "CA9A.A")}, {"B": NUMBER.replace("CA99.First", "CA99.B")}), 1, apart=2),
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
        # The small study has roots for three shares with that one. Each further share gets one more, or its own faults would test nothing.
        extra, small = [rooted(f"CA9B{n}", "Sound") for n in OTHERS[1:]], Copy(repo / "agda")
        for (_, path, _), n in zip(extra, OTHERS[1:]):
            small.add(path, module(f"CA9B{n}.Sound", "Kics.Base"))
        adding({"Print": ["Kics.Base", STRICT]}, support("Print"), *extra)(small)
        mutants.commit(repo)
        first = "HEAD^1"

        def run(*args: str | Path) -> tuple[int, str]:
            r = subprocess.run(shares_py(repo, *map(str, args)), stdin=subprocess.DEVNULL, capture_output=True, text=True)
            return r.returncode, r.stdout + r.stderr

        # From the trial's own copy of shares.py, which divides as the study's does.
        assert all(shares.shares_of(repo / "agda")), "a share has no root"
        one, two, changed = at / "one.json", at / "two.json", at / "changed.json"
        rest = [at / f"share-{n}.json" for n in OTHERS]
        with ThreadPoolExecutor(2) as pool:
            assert not any(r[0] for r in pool.map(lambda j: run("collect", str(j[0]), j[1]), zip(shares.SHARES, (one, two, *rest))))
        a, b = shares.read_collected(one), shares.read_collected(two)

        def verdict(*files: Path) -> tuple[int, str]:
            """With these for the first two shares; the other shares have their own."""
            return run("verdict", *(files or (one, two)), *rest, "--base", first)

        def those(*of: int) -> str:
            return f"the results are those of the shares {sorted([*of, *OTHERS])}, not one of each"

        def with_second(new: shares.Collected) -> tuple[int, str]:
            changed.write_text(new.text(), encoding="utf-8")
            return verdict(one, changed)

        def without_line(r: shares.Collected, start: str) -> shares.Collected:
            lines = r.out.splitlines()
            kept = [l for l in lines[:-1] if not l.startswith(start)]
            assert len(kept) < len(lines) - 1, start
            return replace(r, out="\n".join(kept) + f"\nend\t{len(kept)}\n")

        def with_line(r: shares.Collected, line: str) -> shares.Collected:
            lines = r.out.splitlines()[:-1] + [line]
            return replace(r, out="\n".join(lines) + f"\nend\t{len(lines)}\n")

        expect("as it is", verdict(), 0, "gate: passed")
        expect("the results in the other order", verdict(two, one), 0, "gate: passed")
        # Which results there are.
        expect("one result is missing", verdict(one, at / "nowhere.json"), 2, "there is no nowhere.json")
        expect("both are missing", verdict(at / "neither.json", at / "nowhere.json"), 2, "there is no neither.json")
        expect("no result at all", run("verdict", "--base", first), 2, "the results are those of the shares []")
        expect("one result alone", verdict(one), 2, those(FIRST))
        expect("the same result twice", verdict(one, one), 2, those(FIRST, FIRST))
        expect("a result too many", verdict(one, two, two), 2, those(FIRST, SECOND, SECOND))
        for n, own in zip(OTHERS, rest):
            others_own = [f for f in rest if f != own]
            expect(f"share {n} is missing", run("verdict", one, two, *others_own, "--base", first), 2, "not one of each")
            expect(f"share {n} comes twice", verdict(one, two, own), 2, those(FIRST, SECOND, n))
            expect(f"share {n} under another share's number", run("verdict", one, own, own, *others_own, "--base", first), 2, "not one of each")
            c = shares.read_collected(own)
            for what, new, says in (("breaks a rule in a shared module that the others don't see", with_line(c, "breach\tKics.Base\tpostulates x"), "the shares disagree about Kics.Base"),
                                    ("lacks its evidence", replace(c, code=137, out=""), f"share {n}: the collector of evidence ended with exit code 137"),
                                    ("is about a root less", replace(c, roots=c.roots[1:]), f"share {n} was collected for other roots than this commit gives it"),
                                    ("is from another tree", replace(c, tree="0" * 40), f"share {n} was collected from another commit")):
                changed.write_text(new.text(), encoding="utf-8")
                expect(f"share {n} {what}", run("verdict", one, two, changed, *others_own, "--base", first), 2, says)
        # For which roots.
        others = "share 2 was collected for other roots than this commit gives it"
        expect("a result under the other share's number", with_second(replace(a, share=SECOND)), 2, others)
        expect("a result for a root less", with_second(replace(b, roots=b.roots[1:])), 2, others)
        expect("a result for the other share's root too", with_second(replace(b, roots=(a.roots[0], *b.roots))), 2, others)
        asked = "the evidence is about other roots than those asked for"
        expect("the evidence lacks a root", with_second(without_line(b, next(l for l in b.out.splitlines() if l.startswith("root\t")))), 2, asked)
        expect("the evidence has the other share's root", with_second(with_line(b, next(l for l in a.out.splitlines() if l.startswith("root\t")))), 2, asked)
        # What it says.
        expect("a module missing from a result", with_second(without_line(b, "module\tKics.Base\t")), 2, "the evidence isn't closed")
        expect("a shared module with fewer imports in one result", with_second(without_line(b, "import\tKics.Base\tAgda.Builtin.Bool")), 2, "the shares disagree about Kics.Base")
        expect("a shared module that breaks a rule in one result only", with_second(with_line(b, "breach\tKics.Base\tpostulates x")), 2, "the shares disagree about Kics.Base")
        expect("the collector failed in one job", with_second(replace(b, code=137, out="")), 2, "share 2: the collector of evidence ended with exit code 137")
        expect("the collector's output is cut", with_second(replace(b, out=b.out[:-9])), 2, "share 2: the evidence isn't whole")
        whole = two.read_text(encoding="utf-8")
        for part in (0.0, 0.5, 1.0):
            changed.write_text(whole[:int(part * (len(whole) - 1))], encoding="utf-8")
            expect(f"a file cut after {part:.0%}, without its end", verdict(one, changed), 2, "isn't whole" if part < 1 else "isn't a file of the form")
        # From what it was made.
        expect("another toolchain", with_second(replace(b, toolchain=a.toolchain[:-5] + "x.drv")), 2, "share 2 was collected with another toolchain than this commit's")
        # Both the same, and wrong: comparing them with each other isn't enough.
        odd = [at / "odd-1.json", at / "odd-2.json"]
        for r, o in zip((a, b), odd):
            o.write_text(replace(r, toolchain=a.toolchain[:-5] + "x.drv").text(), encoding="utf-8")
        expect("the same other toolchain in both", verdict(*odd), 2, "share 1 was collected with another toolchain than this commit's")
        expect("made from another tree", with_second(replace(b, tree="0" * 40)), 2, "share 2 was collected from another commit")
        # It says what it is at, and that changes nothing in what the command gives.
        said_so = io.StringIO()
        with redirect_stderr(said_so):
            w = shares.watched(["sh", "-c", "echo out; echo err >&2; sleep 1; exit 3"], dict(os.environ), 0.3)
        expect("a job says what it is at", (w.returncode, said_so.getvalue()), 3, "sleep 0 s")
        expect("and its output is whole", (w.returncode, repr((w.stdout, w.stderr))), 3, repr(("out\n", "err\n")))
        # A job is killed: no file, and so no verdict.
        late = at / "late.json"
        job = subprocess.Popen(shares_py(repo, "collect", "2", str(late)), stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
        time.sleep(5)
        os.killpg(job.pid, signal.SIGKILL)
        expect("a job is killed", (job.wait(), "" if late.exists() else "it leaves no result"), -9, "it leaves no result")
        expect("the verdict after that", verdict(one, late), 2, "there is no late.json")
        # Interfaces that lie in the checkout, unseen by git: the job has a copy without them.
        (repo / ".git/info/exclude").write_text("_build\n")
        lying = repo / "agda/_build/2.8.0.2/agda/src/Kics/Base.agdai"
        lying.parent.mkdir(parents=True)
        lying.write_bytes(b"from a worker of CAF7")
        again = at / "again.json"
        assert run("collect", "2", again)[0] == 0
        expect("interfaces lie in the checkout", (0 if again.read_text() == whole else 1, "the same result, byte for byte"), 0, "the same result, byte for byte")
        # The checkout changes.
        first = gate.git(repo, "rev-parse", first).strip()
        (repo / "agda/src/Kics/Base.agda").write_text((repo / "agda/src/Kics/Base.agda").read_text() + "-- x\n")
        expect("a job on changed files", run("collect", "1", late), 2, "aren't those of the commit")
        expect("the verdict on changed files", verdict(), 2, "aren't those of the commit")
        mutants.commit(repo)
        expect("the results of the commit before", verdict(), 2, "share 1 was collected from another commit")
        claims = [at / f"claim-{n}.json" for n in shares.SHARES]
        # The commit's new root goes into a share: results that claim the new commit are for other roots than it has.
        more = Copy(repo / "agda")
        more.add("clients/CA99/More.agda", module("CA99.More", "Kics.Base"))
        more.text("caf3/inventory/NEW.tsv", lambda t: t + f"core-root\tclients/CA99/More.agda\t{CORE}\n")
        mutants.commit(repo)
        source = shares.source_of(repo)
        for r, claim in zip((a, b, *map(shares.read_collected, rest)), claims):
            claim.write_text(replace(r, commit=source[0], tree=source[1]).text(), encoding="utf-8")
        expect("a new root, and results that claim the new commit", run("verdict", *claims, "--base", first), 2, "was collected for other roots than this commit gives it")
        Copy(repo / "agda").line(LABELS, f"support-root\t{LABELS}\t{CORE}\tit only prints")
        mutants.commit(repo)
        code, text = verdict()
        expect("the inventory changed after the results", (code, text), 2, "was collected from another commit")
        expect("and the gate's own finding about that change is still there", (code, text), 2, "to 'support-root | --safe --cubical-compatible', and no line that this change adds")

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
        shares.toolchain_of(repo / "agda")      # warm: Nix's own files, and what the page cache then holds
        same = True
        for n in range(1, rounds + 1):
            scratch = at / f"round-{n}"
            scratch.mkdir()
            now, two = scratch / "now.tsv", scratch / "two.tsv"
            one: list[tuple[str, list[str]]] = [("gate", [sys.executable, str(repo / "agda/caf3/gate.py"), "check", "--base", "HEAD^1", "--result", str(now)])]
            *jobs, verdict = zip([*(f"job {j}" for j in shares.SHARES), "verdict"], by_jobs(repo, scratch, "--base", "HEAD^1", "--result", str(two)))
            for name, command in [*(jobs[::-1] + one if n % 2 == 0 else one + jobs), verdict]:
                code, wall, cpu, peak = clocked(command)
                line = f"{n}\t{name}\t{code}\t{wall:.1f}\t{cpu:.1f}\t{peak // 1024}"
                print(line, flush=True)
                with log.open("a", encoding="utf-8") as f:
                    f.write(line + "\n")
            same = same and now.read_bytes() == two.read_bytes()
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
