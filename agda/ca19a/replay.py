#!/usr/bin/env python3
"""Step CA19A: the solver with compiled keys against rows that are listed and filtered (doc/reports/REPORT-CA19A.md).
Run by hand; the study's check covers agda/clients/CA19A and agda/test/refused/CA19A only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca19a/replay.py'            both parts
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19a/replay.py replay'     the 13,662 cases, and two wrong clients on them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19a/replay.py mutants'    the modules with a wrong definition

The cases and the account are CA18D's (agda/ca18d/draws.py): all rows of positions, those that agree with the decisions and
give equal keys equal bits, then those that pass the guard. Agda runs CA19A's solver and must give the same rows, order and
status. It also computes the number of added guards. CA18D ran the search itself on the same cases.
Works on copies without the Cubical library. Needs `agda` of the study's pin on the PATH.
"""
import shutil
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE / "ca18d"))
sys.path.insert(0, str(HERE / "ca11e"))
from draws import TWO, Account, Guards, Row, State, Word, account, decided, guards_text, one_guard, outcome, passes, state_text, states, word_text  # noqa: E402
from prices import OPTIONS, agda, agda_list, equation  # noqa: E402

CASES: Final = 13662


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca19a: {message}")


def ensure(holds: bool, message: str) -> None:
    if not holds:
        fail(message)


def copy(root: Path) -> None:
    shutil.copytree(HERE / "src", root / "src", ignore=shutil.ignore_patterns("_build"))
    shutil.rmtree(root / "src" / "Univalence")
    (root / "src" / "Smoke.agda").unlink()
    for step in ("CA13H", "CA14C", "CA15A", "CA18D", "CA19A"):
        shutil.copytree(HERE / "clients" / step, root / "clients" / step, ignore=shutil.ignore_patterns("_build"))
    (root / "made").mkdir()
    (root / "ca19a.agda-lib").write_text("name: ca19a\ninclude: src clients made\nflags: --safe -W error\n")


# ---------------------------------------------------------------------------------------------------------------------
# The replay

HEAD: Final = OPTIONS + """

-- Written by agda/ca19a/replay.py.
module %s where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA14C.Contract using (≤-or-more ; at-fuel)
open import CA18D.Word using (need)
open import CA19A.Compile
open import CA19A.Client
open import CA19A.Controls using (whole ; by-length ; forgetful)

compiled : (f n : Nat) → Decisions → Keys n → Guards n → Outcome (Bits n)
compiled f n δ ks gs = outcome-at f n δ ks gs whole

no-repeats : (f n : Nat) → Decisions → Keys n → Guards n → Outcome (Bits n)
no-repeats f n δ ks gs = at-fuel {n = need n δ ks} {f} (≤-or-more (need n δ ks) f) (forgetful n δ ks gs)

"""


def first_only(word: Word, state: State) -> tuple[Row, ...]:
    """The rows that keep to the decisions at the first position of each key, and nothing else."""
    first = {word.index(key): decided(state)[key] for key in {*word} if key in decided(state)}
    return tuple(row for row in product((False, True), repeat=len(word)) if all(row[i] == b for i, b in first.items()))


@dataclass(frozen=True)
class Client:
    name: str                                            # in Agda
    account: Callable[[Word, State], Account]


CLIENTS: Final = (Client("compiled", account),
                  Client("by-length", lambda word, state: Account(account(word, state).rows, len(word))),
                  Client("no-repeats", lambda word, state: Account(first_only(word, state), account(word, state).need)))


def result(given: Account, guards: Guards, fuel: int) -> str:
    return outcome(tuple(row for row in given.rows if passes(row, guards)), given.need <= fuel)


def replayed(root: Path, client: Client) -> tuple[int, int]:
    """Agda must compute the client's own account. How many cases there are, and in how many that differs from the search's."""
    cases = different = 0
    module = f"Replay{CLIENTS.index(client)}"
    text = HEAD % module
    for size in range(5):
        guards = one_guard(size)
        text += f"guards{size} : List (Guards {size})\nguards{size} = {agda_list([guards_text(g) for g in guards])}\n"
        for word, state in product(product(TWO, repeat=size), states()):
            here, true = client.account(word, state), account(word, state)
            place = f"{size} {state_text(state)} {word_text(word)}"
            if client.name == "compiled":
                text += equation(f"size (added {place})", str(size - true.need))
            for fuel in range(3):
                results = [result(here, g, fuel) for g in guards]
                text += equation(f"map ({client.name} {fuel} {place}) guards{size}", agda_list(results))
                cases += len(guards)
                different += sum(found != result(true, g, fuel) for found, g in zip(results, guards, strict=True))
    (root / "made" / f"{module}.agda").write_text(text)
    accepted, said = agda(root, f"made/{module}.agda")
    ensure(accepted, f"{client.name}: Agda computes something else: {said[-3000:]}")
    return cases, different


def replay(root: Path) -> list[str]:
    said = []
    for client in CLIENTS:
        cases, different = replayed(root, client)
        ensure(cases == CASES, f"{cases} cases, not {CASES}")
        ensure((different == 0) == (client.name == "compiled"), f"{client.name}: {different} cases differ")
        said.append(f"{client.name}: {cases} cases computed by Agda, {different} differ from the search's outcome")
    # The comparison itself can fail: the client doesn't meet a wrong account.
    wrong = Client("compiled", CLIENTS[1].account)
    text = HEAD % "Wrong" + equation(f"compiled 1 2 [] {word_text((TWO[0], TWO[0]))} []", result(wrong.account((TWO[0], TWO[0]), ()), (), 1))
    (root / "made" / "Wrong.agda").write_text(text)
    accepted, out = agda(root, "made/Wrong.agda")
    ensure(not accepted and "[UnequalTerms]" in out, f"a wrong account is accepted: {out}")
    return [*said, "a wrong account is refused"]


# ---------------------------------------------------------------------------------------------------------------------
# Definitions that are wrong in one respect, on this copy. The proof about them must fail.
# Where a guard is left out, the proof looks for its part of the meaning and finds none.

MUTANTS: Final = {
    "the fuel is compared with the length of the word": (
        "Client", "outcome-at f n δ ks gs g = at-fuel {n = need n δ ks} {f} (≤-or-more (need n δ ks) f)", "outcome-at f n δ ks gs g = at-fuel {n = n} {f} (≤-or-more n f)", "UnequalTerms"),
    "a repeat adds no equality": (
        "Compile", "= (var first ≐ var (at (inl tt))) ∷ link _ m", "= link _ m", "SplitError.NotADatatype"),
    "the first position of a decided key has no constant": (
        "Compile", "= (var (at (inl tt)) ≐ bit b) ∷ link _ m", "= link _ m", "SplitError.NotADatatype"),
    "the added guards are left out": (
        "Client", "solved n δ ks gs = by-store n (added n δ ks ++ gs)", "solved n δ ks gs = by-store n gs", "UnequalTerms"),
}


def mutants(root: Path) -> list[str]:
    said = []
    for name, (module, old, new, error) in MUTANTS.items():
        file = root / "clients" / "CA19A" / f"{module}.agda"
        given = file.read_text()
        ensure(given.count(old) == 1, f"no place for the change: {name}")
        file.write_text(given.replace(old, new))
        accepted, out = agda(root, f"clients/CA19A/{module}.agda")
        ensure(not accepted and f"[{error}]" in out, f"not refused as expected: {name}: {out}")
        file.write_text(given)
        said.append(f"changed in {module}.agda, {name}: refused")
    return said


def main() -> None:
    parts: dict[str, Callable[[Path], list[str]]] = {"replay": replay, "mutants": mutants}
    asked = sys.argv[1:]
    if len(asked) > 1 or any(part not in parts for part in asked):
        fail("give nothing, `replay` or `mutants`")

    def isolated(part: str) -> list[str]:
        with tempfile.TemporaryDirectory() as name:
            copy(Path(name))
            return parts[part](Path(name))
    with ThreadPoolExecutor() as pool:
        for lines in pool.map(isolated, asked or parts):
            print("\n".join(lines), flush=True)
    print("ca19a: passed")


if __name__ == "__main__":
    main()
