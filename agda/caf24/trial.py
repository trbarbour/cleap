#!/usr/bin/env python3
"""Faults of the Agda check in CI as it runs since PR 1632: three shares of the roots, 14 study jobs (step CAF24; doc/reports/REPORT-CAF24.md).

    trial.py message        messages of Agda's of up to 600 kB, against the landed check.sh, a copy without I48's line, and the audit: about two minutes
    trial.py evidence DIR   the real study: DIR holds roots-1.json to roots-3.json, which `caf3/shares.py collect` made at this commit

../caf8/trial.py faults does the like of `evidence` for the small study. Everything is changed in copies only. Needs Nix.
Exit codes: 0 as expected, 1 not.
"""
from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable, Sequence
from dataclasses import replace
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
AGDA: Final = HERE.parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(AGDA / step) for step in ("caf3", "caf6")]
import gate  # noqa: E402
import mutants  # noqa: E402
import replay  # noqa: E402
import shares  # noqa: E402
from mutants import CORE, SMALL, Copy  # noqa: E402
from replay import CHECK, Tally, replace_once  # noqa: E402

LINE: Final = "export -n out\n"         # I48's
LIMIT: Final = 128 * 1024               # Linux's, for one variable of the environment, its name and its end included
HARMLESS: Final = ["HOME", "name"]      # a path, and the name of a compiled client: both short
SIZES: Final = (100_000, 140_000, 600_000)


def ran(command: Sequence[str | Path], cwd: Path | None = None) -> tuple[int, str]:
    r = subprocess.run([str(c) for c in command], cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
    return r.returncode, r.stdout


# --- A long message -----------------------------------------------------------------------------------------------------------------------

def long(module: str, size: int, expect: str = "UnequalTerms", because: str = "of type String") -> str:
    """A false statement about a long text, which Agda says twice when it refuses: a message of over `size` characters. The words
    that `because` asks for come after the first text."""
    return (f"{{-# OPTIONS --safe --cubical-compatible #-}}\n-- expect: {expect}\n-- because: {because}\nmodule {module} where\n"
            f'open import Agda.Builtin.Equality\nopen import Agda.Builtin.String\n\nsame : "{"a" * (size // 2)}" ≡ "b"\nsame = refl\n')


TRUE: Final = '{-# OPTIONS --safe --cubical-compatible #-}\n-- expect: UnequalTerms\n-- because: of type String\nmodule A1.Bad where\nopen import Agda.Builtin.Equality\nopen import Agda.Builtin.String\n\nsame : "b" ≡ "b"\nsame = refl\n'


def without_line(script: str) -> str:
    return replace_once(script, LINE, "")


def names_set(script: str) -> set[str]:
    """The variables that the script sets, in any of the ways that it uses."""
    found = set(re.findall(r"(?:^|[\s;(&|!])([A-Za-z_]\w*)\+?=", script, re.M))
    for names in re.findall(r"\b(?:local|declare -A|read -r|mapfile -t|for)\s+([^=;\n<]*)", script):
        found |= set(re.findall(r"\b[A-Za-z_]\w*\b", names.split(" in ")[0]))
    return found


def message() -> int:
    tally = Tally()
    landed = (AGDA.parent / CHECK).read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="caf24-") as d:
        def check(name: str, text: str, edit: Callable[[str], str] = lambda s: s) -> tuple[int, str]:
            """The part studies1 of a small study, whose refused example in A1 is this one."""
            at = Path(d) / name
            at.mkdir()
            tree = replay.small(at)
            (tree / "agda/test/refused/A1/Bad.agda").write_text(text, encoding="utf-8")
            (tree / CHECK).write_text(edit((tree / CHECK).read_text(encoding="utf-8")), encoding="utf-8")
            result = ran([tree / CHECK, "studies1"])
            shutil.rmtree(at)
            return result

        def expect(name: str, got: tuple[int, str], code: int, says: str) -> None:
            ok = got[0] == code and says in got[1]
            tally.expect(f"exit {got[0]}  {name}: {says}", ok, "" if ok else re.sub(r"a{50,}", "a...a", got[1])[-1500:])

        whole, refuses = "files of clients and refusals as expected", "is refused, but not with UnequalTerms"
        for size in SIZES:
            expect(f"a message of over {size:,} characters", check(f"l{size}", long("A1.Bad", size)), 0, whole)
        big = SIZES[-1]
        for size in SIZES:
            code, says = (0, whole) if size < LIMIT else (1, refuses)
            expect(f"without I48's line, over {size:,}", check(f"w{size}", long("A1.Bad", size), without_line), code, says)
        expect("without that line, for the reason that I48 names", check("why", long("A1.Bad", big), without_line), 1, "Argument list too long")
        # The line must not make the check blind.
        expect("a long message with another error than the file expects", check("other", long("A1.Bad", big, expect="NotInScope")), 1, "is refused, but not with NotInScope")
        expect("a long message without the words that the file asks for", check("words", long("A1.Bad", big, because="of type Nat")), 1, "is refused, but not because 'of type Nat'")
        expect("the statement is true, so Agda accepts it", check("true", TRUE), 1, "Bad.agda is accepted; expected UnequalTerms")
        # Any other variable of nix-shell's that the script sets would bring the fault back.
        probe = check("probe", long("A1.Bad", 1), lambda s: replace_once(s, LINE, LINE + "compgen -e | sed 's/^/exported /'; exit 0\n"))
        exported = set(re.findall(r"^exported (\w+)$", probe[1], re.M))
        both = sorted(exported & names_set(landed))
        tally.expect(f"of the {len(exported)} variables that nix-shell exports, the script sets {', '.join(both)}", len(exported) > 20 and both == HARMLESS, probe[1][-800:] if len(exported) <= 20 else "")
        probe = check("probe2", long("A1.Bad", 1), lambda s: replace_once(s, LINE, "compgen -e | sed 's/^/exported /'; exit 0\n"))
        tally.expect("and without I48's line also out", sorted(set(re.findall(r"^exported (\w+)$", probe[1], re.M)) & names_set(landed)) == sorted([*HARMLESS, "out"]))

        # The audit reads messages too: a root that Agda refuses at length is no evidence, and no pass.
        repo = Path(d) / "audit"
        repo.mkdir()
        mutants.baseline(repo, SMALL)
        c = Copy(repo / "agda")
        c.add("clients/CA99/Long.agda", long("CA99.Long", big))
        c.admit(("core-root", "clients/CA99/Long.agda", CORE))
        mutants.commit(repo)
        files = [Path(d) / f"roots-{n}.json" for n in shares.SHARES]
        script = repo / "agda/caf3/shares.py"
        codes = [ran([sys.executable, script, "collect", str(n), f])[0] for n, f in zip(shares.SHARES, files)]
        tally.expect("in the audit: one share has no evidence, and the others have theirs", sorted(codes) == [0, 0, 2], str(codes))
        expect("and there is no verdict", ran([sys.executable, script, "verdict", *files, "--base", "HEAD^1"]), 2, "the collector of evidence ended with exit code")
    return tally.end()


# --- The evidence of the real study -------------------------------------------------------------------------------------------------------

def evidence(place: Path) -> int:
    tally = Tally()
    given = [place / f"roots-{n}.json" for n in shares.SHARES]
    whole = [shares.read_collected(f) for f in given]
    commit = whole[0].commit
    with tempfile.TemporaryDirectory(prefix="caf24-") as d:
        at, repo = Path(d) / "files", Path(d) / "study"
        subprocess.run(["git", "clone", "-q", "--no-checkout", AGDA.parent, repo], check=True)
        subprocess.run(["git", "checkout", "-q", "--detach", commit], cwd=repo, check=True)

        def verdict(*made: shares.Collected | Path | None) -> tuple[int, str]:
            """What `agda-verdict` runs: always these three names. None is a file that didn't arrive."""
            shutil.rmtree(at, ignore_errors=True)
            at.mkdir()
            names = [at / f"roots-{n}.json" for n in shares.SHARES]
            for name, x in zip(names, made, strict=True):
                if isinstance(x, Path):
                    shutil.copy(x, name)
                elif x is not None:
                    name.write_text(x.text(), encoding="utf-8")
            return ran([sys.executable, repo / "agda/caf3/shares.py", "verdict", "--base", "HEAD^1", *names])

        def expect(name: str, got: tuple[int, str], code: int, says: str) -> None:
            ok = got[0] == code and says in got[1]
            tally.expect(f"exit {got[0]}  {name}: {says}", ok, "" if ok else got[1][-1500:])

        print(f"evidence for {' + '.join(str(len(w.roots)) for w in whole)} roots at {commit[:9]}")
        expect("as it was collected", verdict(*given), 0, "gate: passed")
        for i, n in enumerate(shares.SHARES):
            j = (i + 1) % len(given)

            def with_(x: shares.Collected | Path | None, place: int = i) -> list[shares.Collected | Path | None]:
                return [x if k == place else f for k, f in enumerate(given)]
            expect(f"share {n} is missing", verdict(*with_(None)), 2, f"there is no roots-{n}.json")
            twice = sorted([*shares.SHARES[:j], n, *shares.SHARES[j + 1:]])
            expect(f"share {n} also in the place of share {shares.SHARES[j]}", verdict(*with_(given[i], j)), 2, f"the results are those of the shares {twice}, not one of each")
            expect(f"share {n} under the number of share {shares.SHARES[j]}", verdict(*with_(replace(whole[i], share=shares.SHARES[j]), j)), 2, f"share {shares.SHARES[j]} was collected for other roots than this commit gives it")
            expect(f"share {n} from the commit before", verdict(*with_(replace(whole[i], commit=gate.git(repo, 'rev-parse', 'HEAD^1').strip()))), 2, f"share {n} was collected from another commit")
            expect(f"share {n} from another state of agda/", verdict(*with_(replace(whole[i], tree='0' * 40))), 2, f"share {n} was collected from another commit")
            expect(f"share {n} about a root less", verdict(*with_(replace(whole[i], roots=whole[i].roots[1:]))), 2, f"share {n} was collected for other roots than this commit gives it")
            expect(f"share {n} was stopped", verdict(*with_(replace(whole[i], code=137, out=''))), 2, f"share {n}: the collector of evidence ended with exit code 137")
        # All of it is stale: evidence of the commit before, when nothing under agda/ has changed since. A job that runs again on a new
        # test merge meets this. It is refused all the same.
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"]
        subprocess.run([*git, "commit", "-q", "--allow-empty", "-m", "x"], cwd=repo, check=True)
        expect("all shares from the commit before, with the same agda/", verdict(*given), 2, "share 1 was collected from another commit")
    return tally.end()


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="command", required=True)
    sub.add_parser("message")
    sub.add_parser("evidence").add_argument("place", type=Path)
    a = ap.parse_args()
    return message() if a.command == "message" else evidence(a.place)


if __name__ == "__main__":
    sys.exit(main())
