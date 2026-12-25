#!/usr/bin/env python3
"""The runner of step CAF7 against the present check: the same verdict, faults, and time (doc/reports/REPORT-CAF7.md).

    trial.py cases                 a small study with one fault each, against the real script: about three minutes
    trial.py broken                the whole study with a fault in the middle of its sources
    trial.py sources ROUNDS LOG    the study's sources, one after another and with two and four workers, in turn
    trial.py whole LOG WAY PART    one part of check.sh, WAY being `now` or `two`, a copy that uses the runner

Everything works on copies of HEAD. Nothing else should run on the machine while the last two do.
Exit codes: 0 as expected, 1 not, 2 no verdict.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import random
import re
import resource
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Callable
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "caf6"))

from replay import CHECK, Tally, bad, good, replace_once, tree_at     # noqa: E402  (step CAF6's copies of the study)
from runner import LIBRARY, Hooks, Memory, Module, Ran, Refused, Result, Source, Unknown, agda, check, interface_of, read_sources  # noqa: E402


def enter_toolchain() -> None:
    """The pinned Agda on this process's path. The rest of the path stays, for git and nix-shell."""
    r = subprocess.run(["nix-shell", "--pure", str(HERE.parent / "toolchain.nix"), "--run", "env -0"], capture_output=True, text=True, check=True)
    pure = dict(line.split("=", 1) for line in r.stdout.split("\0") if "=" in line)
    os.environ["PATH"] = pure["PATH"] + ":" + os.environ["PATH"]
    os.environ["LANG"] = pure["LANG"]


# The small study. In the order of the names, Above comes before the sources that it needs.

HEAD: Final = "{-# OPTIONS --safe --cubical-compatible #-}\n"


def module(name: str, *needs: str, says: str = "2 + 2 ≡ 4") -> str:
    return HEAD + f"module {name} where\n" + "".join(f"import {n}\n" for n in needs) + f"open import Basis\n\nfour : {says}\nfour = refl\n"


SMALL: Final = {
    "src/Basis.agda": HEAD + "module Basis where\nopen import Agda.Builtin.Nat public\nopen import Agda.Builtin.Equality public\n",
    "src/Above.agda": module("Above", "Mid1", "Mid2"),
    "src/Mid1.agda": module("Mid1"),
    "src/Mid2.agda": module("Mid2", "Zero"),
    "src/Zero.agda": module("Zero"),
    "src/Lone.agda": module("Lone"),
    "clients/A1/Good.agda": good("A1"), "test/refused/A1/Bad.agda": bad("A1"),
    "clients/B1/Good.agda": good("B1"), "test/refused/B1/Bad.agda": bad("B1"),
}
FALSE: Final = "2 + 2 ≡ 5"


def small(to: Path, changes: dict[str, str | None]) -> Path:
    to.mkdir(exist_ok=True)
    tree = tree_at("HEAD", to)
    for d in ("src", "clients", "test"):
        subprocess.run(["rm", "-r", str(tree / "agda" / d)], check=True)
    for path, text in (SMALL | changes).items():
        if text is not None:
            (tree / "agda" / path).parent.mkdir(parents=True, exist_ok=True)
            (tree / "agda" / path).write_text(text, encoding="utf-8")
    return tree


def put_interface(tree: Path, name: str, content: bytes) -> None:
    version = next(iter((tree / "_build").glob("*")), None)
    at = (version or tree / "_build" / "2.8.0.2") / "agda/src" / (name + ".agdai")
    at.parent.mkdir(parents=True, exist_ok=True)
    at.write_bytes(content)


def when(name: Module, act: Callable[[Path], None]) -> Callable[[Source, Path], None]:
    return lambda s, tree: act(tree) if s.module == name else None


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


def without(lost: Module) -> Callable[[dict[Module, Source]], dict[Module, Source]]:
    return lambda all_: {m: s for m, s in all_.items() if m != lost}


def overlook(all_: dict[Module, Source]) -> dict[Module, Source]:
    return all_ | {"Mid2": replace(all_["Mid2"], needs=all_["Mid2"].needs - {"Zero"})}


def invent(all_: dict[Module, Source]) -> dict[Module, Source]:
    return all_ | {a: replace(all_[a], needs=all_[a].needs | {b}) for a, b in (("Lone", "Mid1"), ("Mid1", "Lone"))}


def commented(name: Module) -> str:
    return f"-- {{- not the beginning of a comment\n{{- outside {{- inside -}}\nimport {name}\n-}}\n"


@dataclass(frozen=True)
class Case:
    name: str
    code: int
    says: tuple[str, ...]                           # each must be in the runner's report
    changes: dict[str, str | None]
    hooks: Hooks | None = None                      # a fault of the machinery, which the script can't have


# The interface of Zero when its statement was another one: Agda accepted that text, and not in this run.
OLD: Final = module("Zero", says="3 + 1 ≡ 4")


def cases_with(old: bytes, now: bytes) -> tuple[Case, ...]:
    return (
        Case("the small study as it is", 0, ("6 of 6 sources accepted",), {}),
        Case("a source below another one is wrong", 1, ("REFUSED     src/Zero.agda is not accepted", "[UnequalTerms]", "not checked src/Above.agda, because of Zero", "not checked src/Mid2.agda, because of Zero", "3 of 6 sources accepted", "agda check: src/Above.agda is not accepted"), {"src/Zero.agda": module("Zero", says=FALSE)}),
        Case("two sources are wrong", 1, ("REFUSED     src/Lone.agda", "REFUSED     src/Mid1.agda", "because of Mid1"), {"src/Lone.agda": module("Lone", says=FALSE), "src/Mid1.agda": module("Mid1", says=FALSE)}),
        Case("a warning, which is an error here", 1, ("REFUSED     src/Lone.agda", "-W[no]ModuleDoesntExport"), {"src/Lone.agda": module("Lone") + "open import Basis using (nowhere)\n"}),
        Case("a source doesn't ask for --safe", 1, ("REFUSED     src/Lone.agda doesn't ask for --safe on its first line",), {"src/Lone.agda": module("Lone").replace(" --safe", "")}),
        Case("a source without --safe that an earlier one imports", 1, ("REFUSED     src/Mid1.agda doesn't ask for --safe on its first line", "5 of 6 sources accepted", "agda check: src/Mid1.agda doesn't ask"), {"src/Mid1.agda": module("Mid1").replace(" --safe", "")}),
        Case("a source without --safe that is wrong too, and that an earlier one imports", 1, ("REFUSED     src/Mid1.agda doesn't ask for --safe on its first line", "[UnequalTerms]", "not checked src/Above.agda, because of Mid1", "agda check: src/Above.agda is not accepted"), {"src/Mid1.agda": module("Mid1", says=FALSE).replace(" --safe", "")}),
        Case("comments within comments, with imports that would make a cycle", 0, ("6 of 6 sources accepted",), {"src/Lone.agda": module("Lone") + commented("Mid1"), "src/Mid1.agda": module("Mid1") + commented("Lone")}),
        Case("a source that another one imports is missing", 1, ("REFUSED     src/Mid2.agda", "[FileNotFound]"), {"src/Zero.agda": None}),
        Case("two sources import each other", 1, ("REFUSED     src/Mid2.agda is not accepted", "REFUSED     src/Zero.agda is not accepted", "[CyclicModuleDependency]", "not checked src/Above.agda, because of Mid2, Zero", "agda check: src/Above.agda is not accepted"), {"src/Zero.agda": module("Zero", "Mid2")}),
        Case("an old interface lies in the study, and its source is wrong now", 1, ("REFUSED     src/Zero.agda",), {"src/Zero.agda": module("Zero", says=FALSE)}, Hooks()),
        Case("a worker is killed", 2, ("NO VERDICT  src/Zero.agda: Agda was killed (exit -9)", "not checked src/Mid2.agda, because of Zero"), {}, Hooks(before=when("Zero", kill_soon))),
        Case("the runner loses a source that nobody imports", 2, ("NO VERDICT  src/Lone.agda was never checked",), {}, Hooks(sources=without("Lone"))),
        Case("the runner loses a source that another one imports", 2, ("NO VERDICT  src/Zero.agda was never checked", "NO VERDICT  src/Mid2.agda: Agda should have checked Mid2 alone, and checked Mid2 Zero"), {}, Hooks(sources=without("Zero"))),
        Case("the runner overlooks an import", 2, ("NO VERDICT  src/Mid2.agda: Agda should have checked Mid2 alone, and checked Mid2 Zero",), {}, Hooks(sources=overlook)),
        Case("the runner sees a cycle where there is none", 2, ("NO VERDICT  src/Lone.agda seemed to import itself, by way of Lone, Mid1, and Agda accepts it", "not checked src/Above.agda, because of Lone, Mid1"), {}, Hooks(sources=invent)),
        Case("a worker gets an old interface of what it imports", 2, ("NO VERDICT  src/Mid2.agda: Agda should have checked Mid2 alone, and checked Mid2 Zero",), {}, Hooks(before=when("Mid2", lambda t: put_interface(t, "Zero", old)))),
        Case("a worker has an interface of the source itself", 2, ("NO VERDICT  src/Zero.agda: Agda should have checked Zero alone, and checked nothing",), {}, Hooks(before=when("Zero", lambda t: put_interface(t, "Zero", now)))),
        Case("a worker's interface is gone when it is fetched", 2, ("NO VERDICT  src/Zero.agda: 0 interfaces",), {}, Hooks(after=when("Zero", lambda t: next(t.glob("_build/*/agda/src/Zero.agdai")).unlink()))),
    )


SCHEDULES: Final = ((1, 0), (2, 1), (2, 2), (4, 3))         # workers, and a seed for the delays


def delayed(hooks: Hooks, seed: int) -> Hooks:
    """The same faults, with random pauses before and after each run, so that the workers finish in other orders."""
    rng = random.Random(seed)

    def pause(then: Callable[[Source, Path], None]) -> Callable[[Source, Path], None]:
        def act(s: Source, tree: Path) -> None:
            if seed:
                time.sleep(rng.random() * 0.4)
            then(s, tree)
        return act
    return replace(hooks, before=pause(hooks.before), after=pause(hooks.after))


def script_says(tree: Path) -> tuple[int, str]:
    """The real script on part studies1: its exit code, and its words about a source."""
    env = {k: v for k, v in os.environ.items() if k != "CLEAP_AGDA_TOOLCHAIN"}
    r = subprocess.run([str(tree / CHECK), "studies1"], env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return r.returncode, next((l for l in r.stdout.splitlines() if l.startswith("agda check: src/")), "")


def last_words(report: str) -> str:
    return next((l for l in report.splitlines() if l.startswith("agda check: ")), "")


def one_interface(tree: Path, text: str) -> bytes:
    """What Agda makes of Zero with this text."""
    study = small(tree / "s", {"src/Zero.agda": text}) / "agda"
    result = check(study, tree / "o", 1)
    assert result.code == 0, result.report()
    return next((tree / "o").glob("_build/*/agda/src/Zero.agdai")).read_bytes()


def cases() -> int:
    tally = Tally()
    with tempfile.TemporaryDirectory() as d:
        for n in ("old", "now"):
            (Path(d) / n / "s").mkdir(parents=True)
        old, now = one_interface(Path(d) / "old", OLD), one_interface(Path(d) / "now", SMALL["src/Zero.agda"])
    assert old != now
    for case in cases_with(old, now):
        with tempfile.TemporaryDirectory() as d:
            tree = small(Path(d) / "study", case.changes)
            if case.hooks == Hooks():
                put_interface(tree / "agda", "Zero", now)
            results = [check(tree / "agda", Path(d) / f"out-{i}", w, delayed(case.hooks or Hooks(), seed)) for i, (w, seed) in enumerate(SCHEDULES)]
            reports = {r.report() for r in results}
            report = results[0].report()
            lacks = [s for s in case.says if s not in report]
            tally.expect(f"{case.name}: exit {case.code}, with the expected words", {r.code for r in results} == {case.code} and not lacks, f"lacks {lacks}" if lacks else "")
            tally.expect(f"{case.name}: one report over {len(SCHEDULES)} schedules", len(reports) == 1, "" if len(reports) == 1 else "\n---\n".join(reports))
            if case.code != 2:
                code, said = script_says(tree)
                tally.expect(f"{case.name}: check.sh gives the same exit code and names the same source", (code, said) == (case.code, last_words(report)), said or f"exit {code}")
            if case.code == 0:
                tally.expect(f"{case.name}: all schedules leave the same interfaces", len({digest(Path(d) / f"out-{i}") for i in range(len(SCHEDULES))}) == 1)
            if case.code != 0:
                tally.expect(f"{case.name}: no interfaces are handed over", not any((Path(d) / f"out-{i}" / "_build").exists() for i in range(len(SCHEDULES))))
    return tally.end()


def digest(out: Path) -> str:
    """Of the names and contents of all interfaces."""
    h = hashlib.sha256()
    for p in sorted((out / "_build").rglob("*.agdai")):
        h.update(str(p.relative_to(out)).encode() + b"\0" + hashlib.sha256(p.read_bytes()).digest())
    return h.hexdigest()


def broken() -> int:
    """A false statement at the end of a source on which 20 or more others rest."""
    tally = Tally()
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "study").mkdir()
        tree = tree_at("HEAD", Path(d) / "study")
        victim = tree / "agda/src/Meaning/Narrow.agda"
        text = victim.read_text(encoding="utf-8")
        victim.write_text(text + "\nopen import Agda.Builtin.Equality using () renaming (_≡_ to _same_; refl to same)\nopen import Agda.Builtin.Nat using () renaming (Nat to ℕ′)\nplanted : _same_ {A = ℕ′} 1 2\nplanted = same\n", encoding="utf-8")
        results = [check(tree / "agda", Path(d) / f"out-{w}", w) for w in (2, 4)]
        print(results[0].report())
        tally.expect("the whole study with a false statement: exit 1, the same report with two and four workers", [r.code for r in results] == [1, 1] and results[0].report() == results[1].report())
        refused = [m for m, o in results[0].outcomes.items() if isinstance(o, Refused)]
        tally.expect("only the changed source is refused", refused == ["Meaning.Narrow"], " ".join(refused))
        code, said = script_says(tree)
        tally.expect("check.sh fails with the same words", (code, said) == (1, last_words(results[0].report())), said)
    return tally.end()


# Time.

def one_after_another(study: Path, out: Path) -> tuple[float, int, list[Ran]]:
    """As check.sh does it: one tree, in the order of the names. Agda then checks what a source imports on the way."""
    out.mkdir()
    sources, home = read_sources(study), out / "home"
    home.mkdir()
    subprocess.run(["cp", "-r", str(study / "src"), str(study / LIBRARY), str(out)], check=True)
    memory = Memory()
    watcher = threading.Thread(target=memory.watch, daemon=True)
    started = time.monotonic()
    watcher.start()
    ran = [agda(out, s, home, started) for s in sorted(sources.values(), key=lambda s: s.path.encode())]
    wall = time.monotonic() - started
    memory.done.set()
    watcher.join()
    if any(r.code for r in ran):
        raise SystemExit("a source isn't accepted")
    return wall, memory.peak_kb, ran


def runs_of(result: Result) -> list[Ran]:
    return [o.ran for o in result.outcomes.values() if not isinstance(o, Unknown) and hasattr(o, "ran") and o.ran is not None]


def sources(rounds: int, log: Path) -> int:
    seen: set[str] = set()
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "study").mkdir()
        study = tree_at("HEAD", Path(d) / "study") / "agda"
        one_after_another(small(Path(d) / "warm", {}) / "agda", Path(d) / "warmed")
        for n in range(rounds):
            ways = [0, 2, 4]
            for w in ways[n % 3:] + ways[:n % 3]:
                out = Path(d) / f"{n}-{w}"
                if w == 0:
                    wall, peak, ran = one_after_another(study, out)
                else:
                    result = check(study, out, w)
                    if result.code:
                        print(result.report())
                        return 1
                    wall, peak, ran = result.wall, result.peak_kb, runs_of(result)
                seen.add(digest(out))
                checked = [m for r in ran for m in r.checked]
                line = "\t".join([str(n + 1), "one after another" if w == 0 else f"{w} workers", f"{wall:.1f}", f"{sum(r.cpu for r in ran):.1f}", str(peak // 1024), str(max(r.peak_kb for r in ran) // 1024),
                                  str(len(ran)), str(len(checked)), str(len(checked) - len(set(checked))), digest(out)[:12]])
                print(line, flush=True)
                with log.open("a", encoding="utf-8") as f:
                    f.write(line + "\n")
                subprocess.run(["rm", "-r", str(out)], check=True)
    print("all runs left the same interfaces" if len(seen) == 1 else f"{len(seen)} different sets of interfaces")
    return 0 if len(seen) == 1 else 1


LOOP: Final = '  for f in "${sources[@]}"; do accepted "$f"; done\n'


def with_runner(script: str, workers: int) -> str:
    """check.sh with the runner in place of its loop. Then it looks for the interface of each source that it found itself."""
    return replace_once(script, LOOP, f'''  {sys.executable} {HERE / "runner.py"} . "$tmp/parallel" --workers {workers} || fail "the sources are not accepted"
  mv "$tmp/parallel/_build" _build; rm -r "$tmp/parallel"
  for f in "${{sources[@]}}"; do [ -e _build/*/agda/"${{f%.agda}}.agdai" ] || fail "$f was not checked"; done
''')


def whole(log: Path, way: str, part: str) -> int:
    with tempfile.TemporaryDirectory() as d:
        tree = tree_at("HEAD", Path(d))
        script = tree / CHECK
        if way == "two":
            script.write_text(with_runner(script.read_text(encoding="utf-8"), 2), encoding="utf-8")
        env = {k: v for k, v in os.environ.items() if k != "CLEAP_AGDA_TOOLCHAIN"}
        before, started = resource.getrusage(resource.RUSAGE_CHILDREN), time.monotonic()
        r = subprocess.run([str(script), part], env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        wall, after = time.monotonic() - started, resource.getrusage(resource.RUSAGE_CHILDREN)
        last = next((l for l in r.stdout.splitlines() if l.startswith(part + ": ")), r.stdout[-600:])
        last = re.sub(r"groups .*: ", lambda m: f"{len(m.group().split()) - 1} groups: ", last)
        cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
        line = f"{part}\t{way}\t{r.returncode}\t{wall:.0f}\t{cpu:.0f}\t{last}"
        print(line, flush=True)
        with log.open("a", encoding="utf-8") as f:
            f.write(line + "\n")
        return r.returncode


def main() -> int:
    p = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    sub = p.add_subparsers(dest="command", required=True)
    sub.add_parser("cases")
    sub.add_parser("broken")
    s = sub.add_parser("sources")
    s.add_argument("rounds", type=int)
    s.add_argument("log", type=Path)
    w = sub.add_parser("whole")
    w.add_argument("log", type=Path)
    w.add_argument("way", choices=("now", "two"))
    w.add_argument("part", choices=("modules", "studies1", "studies2"))
    a = p.parse_args()
    enter_toolchain()
    match a.command:
        case "cases":
            return cases()
        case "broken":
            return broken()
        case "sources":
            return sources(a.rounds, a.log)
        case _:
            return whole(a.log, a.way, a.part)


if __name__ == "__main__":
    sys.exit(main())
