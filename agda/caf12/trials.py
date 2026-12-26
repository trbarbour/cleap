#!/usr/bin/env python3
"""The runner of step CAF12 under faults and with little memory (doc/reports/REPORT-CAF12.md).

    trials.py rules                  what the runner concludes, for all short histories of a module, against a table. Seconds
    trials.py cases                  a small study with one fault each, under three schedules. A minute
    trials.py mutants                the runner with one rule taken out: some trial above must fail for each. Three minutes
    trials.py joint DIR              the present study: all audited modules in one run, into DIR. Ten minutes
    trials.py whole DIR WORK W MB    each module by itself, against DIR: W workers, MB of memory together
    trials.py killed DIR WORK K     the 40 modules that need the most memory, four at a time, while the kernel gives them only K MB
                                    together, and kills one if they need more. As root, with control groups of version 1
    trials.py paired DIR WORK K N   N rounds of every K-th module, with one, two and four workers in turn
    trials.py limits DIR WORK MODULE one module under limits of its heap from 60 MB up, as it is and with a mistake

With --agda v290 before the command, Agda 2.9.0 takes the place of the pin. Exit codes: 0 as expected, 1 not. It needs Nix, and
works on copies. Run it from the root of the repository.
"""
from __future__ import annotations

import argparse
import gzip
import itertools
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import zlib
from collections.abc import Callable, Iterator, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
RUNNER: Final = "CAF12_RUNNER"          # where to find another runner than the present one; for `mutants`
sys.path.insert(0, os.environ.get(RUNNER, str(HERE)))

import runner                           # noqa: E402
from runner import TOP, Accept, Accepted, Broken, Event, Finding, Hooks, Issued, Module, NoVerdict, Raw, Refuse, Refused, Returned, Short, Verdict, check, classify, module_of, verdict  # noqa: E402


@dataclass
class Tally:
    good: int = 0
    all: int = 0

    def add(self, name: str, ok: bool, detail: str = "") -> None:
        self.good, self.all = self.good + ok, self.all + 1
        print(f"{'ok      ' if ok else 'FAILED  '}{name}" + ("" if ok else f"\n{detail}"), flush=True)

    def end(self) -> int:
        print(f"{self.good} of {self.all} as expected")
        return 0 if self.all and self.good == self.all else 1


# The rules, without Agda.

A, R, S, B = Accept(), Refuse("wrong"), Short("short"), Broken("broken")


def history(*findings: Finding) -> tuple[Event, ...]:
    return tuple(e for n, f in enumerate(findings, 1) for e in (Issued("M", n), Returned("M", n, f)))


# The only histories that say anything. All others must end without a verdict.
TABLE: Final[Mapping[frozenset[Event], Verdict]] = {
    frozenset(history(A)): Accepted(), frozenset(history(S, A)): Accepted(),
    frozenset(history(R)): Refused("wrong"), frozenset(history(S, R)): Refused("wrong"),
}


def said(top: str = f"Checking {TOP} (/t/src/{TOP}.agda).\n", own: str = " Checking D.M (/t/src/D/M.agda).\n", rest: str = "") -> str:
    return top + own + rest


MISTAKE: Final = "/t/src/D/M.agda:3.5-6: error: [UnequalTerms]\n1 != 2\n"
HEAP: Final = "agda: Heap exhausted;\nagda: Current maximum heap size is 104857600 bytes (100 MB).\nagda: Use `+RTS -M<size>' to increase it.\n"
OUTPUTS: Final[tuple[tuple[str, Raw, type[Finding]], ...]] = (
    ("accepted, the same interface", Raw(0, said(), "same"), Accept),
    ("accepted, another interface", Raw(0, said(), "other"), Broken),
    ("accepted, no interface", Raw(0, said(), "none"), Broken),
    ("accepted without being checked", Raw(0, said(own=""), "same"), Broken),
    ("accepted, and an import was checked too", Raw(0, said(rest="  Checking N (/t/src/N.agda).\n"), "same"), Broken),
    ("accepted, with a warning", Raw(0, said(rest="/t/src/D/M.agda:3.5-6: warning: -W[no]UserWarning\n"), "same"), Broken),
    ("a mistake", Raw(42, said(rest=MISTAKE), "none"), Refuse),
    ("a mistake, below a directory with a space", Raw(42, said(rest=MISTAKE.replace("/t/", "/a t/")), "none"), Refuse),
    ("a mistake that the parser finds", Raw(42, said(own="", rest=MISTAKE), "none"), Refuse),
    ("a mistake in another source", Raw(42, said(rest=MISTAKE.replace("D/M", "N")), "none"), Broken),
    ("the code of a mistake, and no words", Raw(42, said(), "none"), Broken),
    ("a mistake, but an import was checked too", Raw(42, said(rest="  Checking N (/t/src/N.agda).\n" + MISTAKE), "none"), Broken),
    ("the limit of the heap", Raw(251, said(rest=HEAP), "none"), Short),
    ("the limit of the heap, after a mistake", Raw(251, said(rest=MISTAKE + HEAP), "none"), Broken),
    ("the code of the limit, and no words", Raw(251, said(), "none"), Broken),
    ("killed", Raw(-9, said(), "none"), Short),
    ("killed before it said anything", Raw(-9, "", "none"), Short),
    ("killed after a mistake", Raw(-9, said(rest=MISTAKE), "none"), Broken),
    ("killed after an import was checked too", Raw(-9, said(rest="  Checking N (/t/src/N.agda).\n"), "none"), Broken),
    ("a crash, not a kill", Raw(-11, said(), "none"), Broken),
    ("Agda's own bug", Raw(154, said(rest="An internal error has occurred. Please report this as a bug.\n"), "none"), Broken),
    ("any other error, such as a full disk", Raw(1, said(rest="agda: withFile: resource exhausted (No space left on device)\n"), "none"), Broken),
)


def rules() -> int:
    t = Tally()
    events: list[Event] = [Issued("M", n) for n in (1, 2, 3)]
    events += [Returned("M", n, f) for n in (1, 2, 3) for f in (A, R, S, B)]
    seen = wrong = 0
    for size in range(6):
        for es in itertools.combinations_with_replacement(events, size):
            plain = TABLE.get(frozenset(es)) if len(set(es)) == size else None
            for order in (es, es[::-1]):
                seen, got = seen + 1, verdict(order)
                wrong += got != plain if plain else isinstance(got, Accepted | Refused)
    t.add(f"histories of up to 5 events in two orders, against the table: {seen}", not wrong, f"{wrong} differ")
    for name, raw, kind in OUTPUTS:
        f = classify("D.M", "src/D/M.agda", raw)
        t.add(f"{name}: {kind.__name__}", isinstance(f, kind), str(f))
    with tempfile.TemporaryDirectory(prefix="caf12-") as d:
        inside = Path(d) / "study/work"
        inside.mkdir(parents=True)
        try:
            check("no Agda is needed", Path(d) / "study", ["M"], inside, 1, 1000)
            refused = "it began"
        except NoVerdict as e:
            refused = str(e)
        t.add("a directory for the work inside the study: no verdict, and nothing copied", "is inside the study" in refused and not any(inside.iterdir()), refused)
    outcomes: tuple[Verdict, ...] = (Accepted(), Refused(""), runner.Unknown(""))
    codes = [(vs, runner.code_of(dict(zip("KLM", vs)))) for n in range(4) for vs in itertools.product(outcomes, repeat=n)]
    t.add("the exit code: 1 with any refusal, 0 if all are accepted and there is one, else 2", all(c == (1 if Refused("") in vs else 0 if vs and set(vs) == {Accepted()} else 2) for vs, c in codes))
    return t.end()


# The small study. Zero is below Mid2, and Mid2 is below Above.

PRAGMA: Final = runner.PRAGMA


def module(name: Module, *needs: Module, says: str = "2 + 2 ≡ 4", more: str = "") -> str:
    return f"{PRAGMA}module {name} where\n" + "".join(f"open import {n}\n" for n in needs) + f"open import Basis\n\nprivate\n  four : {says}\n  four = refl\n{more}"


ZERO: Final = "data No : Set where\n"
BIG: Final = """data N : Set where
  z : N
  s : N → N
add : N → N → N
add z m = m
add (s n) m = s (add n m)
pow : Nat → N
pow zero = s z
pow (suc n) = add (pow n) (pow n)
big : pow SIZE ≡ add (pow SIZE) z
big = refl
"""
SMALL: Final[Mapping[Module, str]] = {
    "Basis": f"{PRAGMA}module Basis where\nopen import Agda.Builtin.Nat public\nopen import Agda.Builtin.Equality public\n",
    "Above": module("Above", "Mid1", "Mid2"), "Mid1": module("Mid1"), "Mid2": module("Mid2", "Zero"),
    "Zero": module("Zero", more=ZERO), "Lone": module("Lone"),
}
FALSE: Final = "2 + 2 ≡ 5"


def study(tree: Path, modules: Mapping[Module, str]) -> None:
    (tree / "src").mkdir(parents=True, exist_ok=True)
    shutil.copy(HERE.parent / "cleap-agda.agda-lib", tree)
    for m, text in modules.items():
        (tree / f"src/{m}.agda").write_text(text, encoding="utf-8")


def together(agda: str, tree: Path, home: Path, modules: Sequence[Module]) -> str:
    """One run of Agda on all modules, which leaves the ready interfaces. The answer is what it says."""
    home.mkdir(exist_ok=True)
    (tree / f"src/{TOP}.agda").write_text(f"{PRAGMA}module {TOP} where\n" + "".join(f"import {m}\n" for m in modules), encoding="utf-8")
    r = subprocess.run([agda, f"src/{TOP}.agda"], cwd=tree, env={"HOME": str(home), "LANG": "C.UTF-8", "PATH": os.environ["PATH"]}, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    if r.returncode:
        raise NoVerdict(r.stdout[-600:])
    return r.stdout


def interface(tree: Path, m: Module) -> Path:
    [found] = tree.rglob(f"{m}.agdai")
    return found


Act = Callable[[Path], None]


def at(m: Module, runs: Sequence[int], act: Act) -> Callable[[Module, int, Path], None]:
    return lambda x, n, tree: act(tree) if x == m and n in runs else None


def kill_soon(tree: Path) -> None:
    """Kills the Agda that is about to start in this tree, as the system does when memory runs out."""
    def hunt() -> None:
        until = time.monotonic() + 20
        while time.monotonic() < until:
            for d in Path("/proc").iterdir():
                try:
                    if d.name.isdigit() and Path(os.readlink(d / "cwd")) == tree and b"agda" in (d / "cmdline").read_bytes():
                        os.kill(int(d.name), signal.SIGKILL)
                        return
                except OSError:
                    continue
            time.sleep(0.002)
    threading.Thread(target=hunt, daemon=True).start()


def lose(m: Module) -> Callable[[Returned], Sequence[Returned]]:
    return lambda r: () if r.module == m else (r,)


def double(m: Module, second: Finding | None = None) -> Callable[[Returned], Sequence[Returned]]:
    return lambda r: (r, r if second is None else replace(r, finding=second)) if r.module == m else (r,)


def cut_off(m: Module) -> Callable[[Module, int, Raw], Raw]:
    """The run is killed after Agda has said what is wrong."""
    return lambda x, n, r: replace(r, code=-9) if x == m and n == 1 else r


def half(m: Module) -> Act:
    def act(tree: Path) -> None:
        # Agda writes an interface piece by piece into its final place, so a kill can leave a part of it.
        found = list((tree / "_build").glob(f"*/agda/src/{m}.agdai"))
        if found:
            found[0].write_bytes(found[0].read_bytes()[:200])
    return act


@dataclass(frozen=True)
class Case:
    name: str
    code: int
    says: tuple[str, ...]                                   # each must be in the report
    now: Mapping[Module, str] = field(default_factory=dict)                          # sources that changed after the interfaces were made
    then: Mapping[Module, str] = field(default_factory=dict)                         # sources that differ from SMALL all the time
    hooks: Hooks = Hooks()
    ready: Callable[[str, Path, Path], None] = lambda agda, tree, tmp: None     # changes the ready interfaces
    listed: Callable[[list[Module]], list[Module]] = lambda ms: ms
    runs: int = 1                                           # of the module at fault
    fault: Module = "Lone"
    budget: int = 1000
    pin_only: bool = False


def remake(*modules: Module) -> Callable[[str, Path, Path], None]:
    """These interfaces are made from the present sources, and the others stay old."""
    def act(agda: str, tree: Path, tmp: Path) -> None:
        shutil.copytree(tree, tmp / "new")
        together(agda, tmp / "new", tmp / "h", sorted(p.stem for p in (tree / "src").glob("*.agda") if p.stem != TOP))
        for m in modules:
            shutil.copyfile(interface(tmp / "new", m), interface(tree, m))
    return act


def forge(m: Module, text: str) -> Callable[[str, Path, Path], None]:
    """The interface of another text for m, with the hash of the present text in both places that have it, so that Agda takes
    it for a fresh one. Mid2, above m, uses it to prove something false of the present text."""
    def act(agda: str, tree: Path, tmp: Path) -> None:
        shutil.copytree(tree, tmp / "other")
        (tmp / "other/src" / f"{m}.agda").write_text(text, encoding="utf-8")
        for place in (tmp / "other", tree):
            (place / "src/Mid2.agda").write_text(CHEATS, encoding="utf-8")
        together(agda, tmp / "other", tmp / "h", sorted(SMALL))
        real = interface(tree, m).read_bytes()
        for x in SMALL:
            shutil.copyfile(interface(tmp / "other", x), interface(tree, x))
        other = interface(tmp / "other", m).read_bytes()
        # The hash of the source, that of the interface, Agda's version, and the interface itself, compressed.
        body = zlib.decompress(other[24:], 31)
        assert body.count(other[:8]) == 1
        interface(tree, m).write_bytes(real[:8] + other[8:24] + gzip.compress(body.replace(other[:8], real[:8]), mtime=0))
        for x in ("Mid2", "Above"):
            interface(tree, x).unlink()
        out = together(agda, tree, tmp / "h", sorted(SMALL))
        assert set(runner.CHECKING.findall(out)) == {TOP, "Mid2", "Above"}, out     # Agda takes Zero's interface
    return act


CHEATS: Final = module("Mid2", "Zero", more="false : No\nfalse = oops\n")
WRONG: Final = module("Lone", says=FALSE)
OTHER_ZERO: Final = module("Zero", says="3 + 1 ≡ 4", more=ZERO)
BORROWS: Final = f"{PRAGMA}module Lone where\ndata One : Set where\n  one : One\ndata Box {{A : Set}} (x : A) : Set where\n  box : Box x\nprivate\n  b = box {{x = 3}}\n"


def big(size: int, says: str = "2 + 2 ≡ 4") -> str:
    return module("Lone", says=says).replace("private\n", BIG.replace("SIZE", str(size)) + "private\n")


ALL: Final = ("6 of 6 modules accepted",)
CASES: Final = (
    Case("the small study as it is", 0, ALL),
    Case("a module is wrong", 1, ("REFUSED     Lone", "[UnequalTerms]", "5 of 6"), {"Lone": WRONG}),
    Case("a module is wrong that others import: they can't be judged", 1, ("REFUSED     Zero", "NO VERDICT  Mid2: Agda checked Zero too", "NO VERDICT  Above: Agda checked", "3 of 6"), {"Zero": module("Zero", says=FALSE, more=ZERO)}, fault="Zero"),
    Case("a module borrows a builtin, which the run together didn't notice", 1, ("REFUSED     Lone", "[NoBindingForBuiltin]", "5 of 6"), then={"Lone": BORROWS}),
    Case("a run is killed once", 0, ALL, hooks=Hooks(before=at("Lone", (1,), kill_soon)), runs=2),
    Case("a run is killed twice", 2, ("NO VERDICT  Lone: it was killed; it was killed", "5 of 6"), hooks=Hooks(before=at("Lone", (1, 2), kill_soon)), runs=2),
    Case("a run is killed once, and the module is wrong", 1, ("REFUSED     Lone", "[UnequalTerms]", "5 of 6"), {"Lone": WRONG}, hooks=Hooks(before=at("Lone", (1,), kill_soon)), runs=2),
    Case("a run is killed when Agda has already refused the module", 2, ("NO VERDICT  Lone: Agda ended with -9, and had said:", "[UnequalTerms]"), {"Lone": WRONG}, hooks=Hooks(raw=cut_off("Lone"))),
    Case("a killed run leaves half an interface", 0, ALL, hooks=Hooks(after=at("Lone", (1,), half("Lone")), raw=cut_off("Lone")), runs=2),
    Case("a module needs more than its share of the memory", 0, ALL, then={"Lone": big(15)}, runs=0),
    Case("the same, and it is wrong", 1, ("REFUSED     Lone", "[UnequalTerms]", "5 of 6"), {"Lone": big(15, FALSE)}, then={"Lone": big(15)}, runs=0),
    Case("a module needs more than all of the memory", 2, ("NO VERDICT  Lone: its heap reached the limit; its heap reached the limit", "5 of 6"), then={"Lone": big(17)}, runs=2),
    Case("a module is never checked", 2, ("NO VERDICT  Lone: it was never checked", "5 of 6"), hooks=Hooks(forgets=lambda m: m == "Lone"), runs=0),
    Case("a result is lost", 2, ("NO VERDICT  Lone: no result came from run 1", "5 of 6"), hooks=Hooks(deliver=lose("Lone"))),
    Case("a refusal is lost", 2, ("NO VERDICT  Lone: no result came from run 1", "5 of 6"), {"Lone": WRONG}, hooks=Hooks(deliver=lose("Lone"))),
    Case("a result comes twice", 2, ("NO VERDICT  Lone: the result of run 1 came 2 times: accepted; accepted", "5 of 6"), hooks=Hooks(deliver=double("Lone"))),
    Case("a refusal comes, and then an acceptance of the same run", 2, ("NO VERDICT  Lone: the result of run 1 came 2 times: accepted; refused:", "[UnequalTerms]"), {"Lone": WRONG}, hooks=Hooks(deliver=double("Lone", Accept()))),
    Case("a killed run is reported twice", 2, ("NO VERDICT  Lone: the result of run 1 came 2 times: it was killed; it was killed",), hooks=Hooks(before=at("Lone", (1,), kill_soon), deliver=lambda r: (r, r) if r.module == "Lone" and r.attempt == 1 else (r,)), runs=2),
    Case("a result comes for a module that isn't in the list", 2, ("NO VERDICT  Ghost: it isn't in the list", "6 of 7"), hooks=Hooks(deliver=lambda r: (r, Returned("Ghost", 1, Accept())) if r.module == "Lone" else (r,))),
    Case("a source changed, and its interface is old", 2, ("NO VERDICT  Zero: Agda makes another interface", "NO VERDICT  Mid2: Agda checked Zero too", "NO VERDICT  Above: Agda checked", "3 of 6"), {"Zero": OTHER_ZERO}, fault="Zero"),
    Case("a source changed, and only its own interface is new", 2, ("NO VERDICT  Mid2: Agda makes another interface", "NO VERDICT  Above: Agda checked Mid2 too", "4 of 6"), {"Zero": OTHER_ZERO}, ready=remake("Zero"), fault="Mid2"),
    Case("an interface is of another text, with the hash of the present one", 2, ("NO VERDICT  Zero: Agda makes another interface", "5 of 6"), ready=forge("Zero", module("Zero", more=ZERO + "  oops : No\n")), fault="Zero", pin_only=True),       # 2.9.0 compresses with zstd, which this Python lacks
    Case("a ready interface has a wrong byte at its end", 2, ("NO VERDICT  Lone: Agda makes another interface", "5 of 6"), ready=lambda agda, tree, tmp: spoil(interface(tree, "Lone"))),
    Case("the module's own interface is there when Agda starts", 2, ("NO VERDICT  Lone: Agda checked CLeaPAuditedRoots", "5 of 6"), hooks=Hooks(before=lambda m, n, tree: put_back(tree) if m == "Lone" else None)),
    Case("a listed module has no interface", 2, ("no verdict: Lone has 0 ready interfaces",), ready=lambda agda, tree, tmp: interface(tree, "Lone").unlink(), runs=0),
    Case("a module with an interface isn't in the list", 2, ("no verdict: there is an interface of Zero, which isn't listed",), listed=lambda ms: [m for m in ms if m != "Zero"], runs=0),
    Case("a listed module has no source", 2, ("no verdict: Ghost has 0 ready interfaces; Ghost has 0 sources",), listed=lambda ms: [*ms, "Ghost"], runs=0),
)


def spoil(file: Path) -> None:
    file.write_bytes(file.read_bytes() + b"\0")


def put_back(tree: Path) -> None:
    [version] = (tree / "_build").iterdir()
    shutil.copyfile(tree / "Lone.kept", version / "agda/src/Lone.agdai")


SCHEDULES: Final = ((1, 0), (2, 1), (4, 2))                 # workers, and a seed for the delays


def delayed(hooks: Hooks, seed: int) -> Hooks:
    """The same faults, with random pauses, so that the workers finish in other orders."""
    rng = random.Random(seed)

    def before(m: Module, n: int, tree: Path) -> None:
        if seed:
            time.sleep(rng.random() * 0.3)
        hooks.before(m, n, tree)
    return replace(hooks, before=before)


def one_case(agda: str, base: Path, c: Case) -> tuple[bool, str]:
    reports: list[tuple[int, str]] = []
    runs: list[int] = []
    with tempfile.TemporaryDirectory(prefix="caf12-") as d:
        tmp = Path(d)
        tree = tmp / "study"
        shutil.copytree(base, tree)
        if c.then:
            study(tree, c.then)
            together(agda, tree, tmp / "h", sorted(SMALL))
        shutil.copyfile(interface(tree, "Lone"), tree / "Lone.kept")
        study(tree, c.now)
        c.ready(agda, tree, tmp)
        for workers, seed in SCHEDULES:
            work = tmp / f"work by {workers}"         # the spaces are meant
            work.mkdir()
            try:
                r = check(agda, tree, c.listed(sorted(SMALL)), work, workers, c.budget, delayed(c.hooks, seed))
                reports.append((r.code, r.report()))
                runs.append(sum(x.module == c.fault for x in r.costs))
            except NoVerdict as e:
                reports.append((2, f"no verdict: {e}\n"))
    code, report = reports[0]
    ok = code == c.code and all(s in report for s in c.says) and len(set(reports)) == 1 and (not c.runs or runs == [c.runs] * len(SCHEDULES))
    return ok, "\n".join(f"exit {x}\n{y}" for x, y in dict.fromkeys(reports)) + f"runs {runs}"


def cases(agda: str, name: str) -> int:
    t = Tally()
    chosen = [c for c in CASES if name == "pin" or not c.pin_only]
    with tempfile.TemporaryDirectory(prefix="caf12-") as d:
        base = Path(d) / "base"
        study(base, SMALL)
        together(agda, base, Path(d) / "home", ["Lone", "Above"])
        # The small study's Lone comes last here, after Basis has brought the numbers. So a borrower passes together.
        with ThreadPoolExecutor(2) as pool:
            for c, (ok, detail) in zip(chosen, pool.map(lambda c: one_case(agda, base, c), chosen)):
                t.add(f"{c.name}: exit {c.code}", ok, detail)
    return t.end()


# The runner without one of its rules.

MUTANTS: Final = (
    ("a refusal is checked again", "return isinstance(f, Short) and attempt", "return isinstance(f, Short | Refuse) and attempt"),
    ("anything unclear is checked again", "return isinstance(f, Short) and attempt", "return isinstance(f, Short | Broken) and attempt"),
    ("a kill counts without looking at what Agda had said", "if code == -signal.SIGKILL and not rest:", "if code == -signal.SIGKILL:"),
    ("a result may come twice", "if len(fs) > 1:", "if len(fs) > 9:"),
    ("a lost result counts as an acceptance", 'return Unknown(f"no result came', 'return Accepted() or Unknown(f"no result came'),
    ("the new interface isn't compared", 'return Accept() if r.made == "same" else', 'return Accept() if r.made != "none" else'),
    ("modules that Agda checks besides are passed over", "if x not in (TOP, m)]", "if False]"),
    ("the tree isn't put right after a fault", "for x in [m] if isinstance(finding, Accept | Refuse) else study.ready:", "for x in [m]:"),
    ("a second run gets no more memory", "todo.append((m, attempt + 1, whole))", "todo.append((m, attempt + 1, share))"),
    ("interfaces outside the list are passed over", "for m in ready.keys() - set(modules)}", "for m in ()}"),
    ("no verdict hides a refusal", "return 1 if Refused in kinds else 0 if kinds == {Accepted} else 2", "return 0 if kinds == {Accepted} else 2 if Unknown in kinds else 1"),
)


def mutants() -> int:
    t = Tally()
    text = (HERE / "runner.py").read_text(encoding="utf-8")

    def one(x: tuple[str, str, str]) -> tuple[bool, str]:
        assert text.count(x[1]) == 1, x[0]
        with tempfile.TemporaryDirectory(prefix="caf12-") as d:
            (Path(d) / "runner.py").write_text(text.replace(x[1], x[2]), encoding="utf-8")
            failed: list[str] = []
            for command in ("rules", "cases"):
                if failed:
                    break               # the quick trial shows it already
                r = subprocess.run([sys.executable, str(HERE / "trials.py"), command], env=os.environ | {RUNNER: d}, capture_output=True, text=True)
                failed += [l.removeprefix("FAILED  ") for l in r.stdout.splitlines() if l.startswith("FAILED")]
                if "as expected" not in r.stdout:       # a trial that broke down shows nothing
                    return False, f"{x[0]}: {r.stderr[-300:]}"
            return bool(failed), f"{x[0]}: {len(failed)} fail, first: {failed[0] if failed else 'none'}"
    with ThreadPoolExecutor(2) as pool:
        for ok, line in pool.map(one, MUTANTS):
            t.add(line, ok)
    return t.end()


# The present study.

def joint(agda: str, d: Path) -> int:
    sys.path.insert(0, str(HERE.parent / "caf10"))
    import trial as caf10               # noqa: E402  (the audited roots, and a copy of the study)
    caf10.unpack(d)
    roots = [module_of(p) for p in caf10.roots_of(HERE.parent)]
    start = time.monotonic()
    out = together(agda, d, d.parent / f"{d.name}-home", roots)
    print(f"{len(roots)} roots, {len(runner.CHECKING.findall(out)) - 1} modules, {time.monotonic() - start:.0f} s")
    return 0


def listed(d: Path) -> list[Module]:
    """The modules that the run together checked: the roots, and what they import."""
    return sorted(module_of(p.relative_to(d).as_posix()) for p in d.rglob("*.agdai") if p.stem != TOP)


@contextmanager
def held(agda: str, mb: int) -> Iterator[str]:
    """An Agda whose runs together get only so much memory from the kernel, which kills one of them when there is no more."""
    group = Path(f"/sys/fs/cgroup/memory/caf12-{os.getpid()}")
    group.mkdir()
    try:
        (group / "memory.limit_in_bytes").write_text(f"{mb}M")
        with tempfile.TemporaryDirectory(prefix="caf12-") as tmp:
            inside = Path(tmp) / "agda"
            inside.write_text(f"#!/bin/sh\necho $$ > {group}/cgroup.procs\nexec {agda} \"$@\"\n")
            inside.chmod(0o755)
            yield str(inside)
    finally:
        group.rmdir()


def killed(agda: str, d: Path, work: Path, kernel: int) -> int:
    """Four at a time and without limits of our own, the 40 modules that needed the most memory in recorded/whole.tsv."""
    needs: dict[Module, int] = {}
    for line in (HERE / "recorded/whole.tsv").read_text(encoding="utf-8").splitlines()[1:]:
        f = line.split("\t")
        needs[f[0]] = max(needs.get(f[0], 0), int(f[6]))
    part = frozenset(sorted(needs, key=lambda m: (-needs[m], m))[:40])
    work.mkdir(parents=True)
    with held(agda, kernel) as inside:
        r = check(inside, d, listed(d), work, 4, 400_000, Hooks(forgets=lambda m: m not in part))
    shutil.rmtree(work)
    accepted = {m for m, v in r.verdicts.items() if v == Accepted()}
    print(r.repeated() + f"{len(part)} modules, {kernel} MB from the kernel: {sum(c.said == 'it was killed' for c in r.costs)} of {len(r.costs)} runs killed, {len(accepted)} modules accepted, {r.seconds:.0f} s")
    return 0 if accepted == part and any(c.said == "it was killed" for c in r.costs) else 1


def whole(agda: str, d: Path, work: Path, workers: int, budget: int) -> int:
    work.mkdir(parents=True)
    r = check(agda, d, listed(d), work, workers, budget)
    work.with_suffix(".tsv").write_text(runner.record(r), encoding="utf-8")
    shutil.rmtree(work)
    over = max((c.peak - c.limit for c in r.costs), default=0)
    print(r.repeated() + r.report() + f"exit {r.code}; {workers} workers, budget {budget} MB: {r.seconds:.0f} s, runs together {sum(c.end - c.begin for c in r.costs):.0f} s, processor {sum(c.cpu for c in r.costs):.0f} s, "
          f"at most {r.peak} MB; the largest run {max(c.peak for c in r.costs)} MB, at most {over} MB over the limit of its heap")
    return r.code


def paired(agda: str, d: Path, work: Path, every: int, rounds: int) -> int:
    """The time of a part of the study: each so many-th of its modules, with one worker and with several, in turn."""
    work.mkdir(parents=True)
    modules = listed(d)
    part = frozenset(modules[::every])
    ways = ((1, 8000), (2, 8000), (4, 8000))
    print("round\tworkers\tseconds\tprocessor\tpeak MB\taccepted\trepeated", flush=True)
    good = True
    for n in range(rounds):
        for workers, budget in ways if n % 2 == 0 else ways[::-1]:
            place = work / "run"
            place.mkdir()
            r = check(agda, d, modules, place, workers, budget, Hooks(forgets=lambda m: m not in part))
            shutil.rmtree(place)
            accepted = {m for m, v in r.verdicts.items() if v == Accepted()}
            good = good and accepted == part
            print(f"{n + 1}\t{workers}\t{max(c.end for c in r.costs) - min(c.begin for c in r.costs):.0f}\t{sum(c.cpu for c in r.costs):.0f}\t{r.peak}\t{len(accepted)} of {len(part)}\t{len(r.costs) - len(part)}", flush=True)
    return 0 if good else 1


def limits(agda: str, d: Path, work: Path, m: Module) -> int:
    """What Agda does when its heap is too small for a module. Nothing but the two answers with enough memory, or a shortage."""
    work.mkdir(parents=True)
    study_ = runner.read_study(d, listed(d))
    t = Tally()
    source = d / study_.sources[m]
    steps = [60 + 20 * i for i in range(20)]

    def one(x: tuple[bool, int]) -> tuple[bool, int, Finding, int]:
        wrong, limit = x
        tree = work / f"{wrong}{limit}"
        shutil.copytree(d, tree)
        if wrong:
            (tree / study_.sources[m]).write_text(source.read_text(encoding="utf-8") + "\nmistake-at-the-end : Set\nmistake-at-the-end = mistake-at-the-end mistake-at-the-end\n", encoding="utf-8")
        mine = tree / study_.ready[m]
        mine.unlink()
        (tree / f"src/{TOP}.agda").write_text(f"{PRAGMA}module {TOP} where\nimport {m}\n", encoding="utf-8")
        p = subprocess.Popen([agda, f"src/{TOP}.agda", "+RTS", f"-M{limit}m", "-RTS"], cwd=tree, env={"HOME": str(tree), "LANG": "C.UTF-8", "PATH": os.environ["PATH"]}, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert p.stdout is not None
        out = p.stdout.read().decode("utf-8", "replace")
        _, status, usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
        old = (d / study_.ready[m]).read_bytes()
        f = classify(m, study_.sources[m], Raw(p.returncode, out, "none" if not mine.exists() else "same" if mine.read_bytes() == old else "other"))
        shutil.rmtree(tree)
        return wrong, limit, f, usage.ru_maxrss // 1024
    with ThreadPoolExecutor(3) as pool:
        got = list(pool.map(one, [(w, l) for w in (False, True) for l in steps]))
    for wrong in (False, True):
        mine_ = [(l, f, peak) for w, l, f, peak in got if w == wrong]
        full: type[Finding] = Refuse if wrong else Accept
        need = min((l for l, f, _ in mine_ if isinstance(f, full)), default=0)
        ok = need > 0 and all(isinstance(f, full if l >= need else Short) for l, f, _ in mine_)
        t.add(f"{m}{', with a mistake' if wrong else ''}: a shortage below {need} MB, {full.__name__} from there on; at most {max(p - l for l, _, p in mine_)} MB over the limit", ok, "\n".join(map(str, mine_)))
    return t.end()


def main() -> int:
    ap = argparse.ArgumentParser(prog="trials.py")
    ap.add_argument("--agda", choices=("pin", "v290"), default="pin")
    sub = ap.add_subparsers(dest="command", required=True)
    for name in ("rules", "cases", "mutants"):
        sub.add_parser(name)
    sub.add_parser("joint").add_argument("directory", type=Path)
    for name in ("whole", "paired", "killed", "limits"):
        s = sub.add_parser(name)
        s.add_argument("directory", type=Path)
        s.add_argument("work", type=Path)
        if name == "whole":
            s.add_argument("workers", type=int)
            s.add_argument("budget", type=int)
        if name == "killed":
            s.add_argument("kernel", type=int)
        if name == "paired":
            s.add_argument("every", type=int)
            s.add_argument("rounds", type=int)
        if name == "limits":
            s.add_argument("module")
    a = ap.parse_args()
    if a.command == "rules":
        return rules()
    if a.command == "mutants":
        return mutants()
    agda = subprocess.run(["nix-shell", "--pure", str(HERE.parent / "caf10/toolchain.nix"), "--argstr", "name", a.agda, "--run", 'echo "$PILOT"'], capture_output=True, text=True, check=True).stdout.strip()
    match a.command:
        case "cases": return cases(agda, a.agda)
        case "joint": return joint(agda, a.directory.resolve())
        case "whole": return whole(agda, a.directory.resolve(), a.work.resolve(), a.workers, a.budget)
        case "killed": return killed(agda, a.directory.resolve(), a.work.resolve(), a.kernel)
        case "paired": return paired(agda, a.directory.resolve(), a.work.resolve(), a.every, a.rounds)
        case _: return limits(agda, a.directory.resolve(), a.work.resolve(), a.module)


if __name__ == "__main__":
    sys.exit(main())
