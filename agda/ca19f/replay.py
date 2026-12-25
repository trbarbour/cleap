#!/usr/bin/env python3
"""Step CA19F: random queries through the producer, and faults that Agda must refuse (doc/reports/REPORT-CA19F.md). Run
by hand; the study's check covers agda/clients/CA19F and agda/test/refused/CA19F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca19f/replay.py compare'    random queries, by `refl`
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19f/replay.py fault'      the faults

`compare` writes source declarations. The repository's `certify` generates their programs, and `hand-over` their offers.
An account in Python says for each query whether there must be a package, and which answers it has: it evaluates the
source on demand, with a table of the draws that were made. It knows nothing of keys, supplies, sums or hints. It
doesn't model the order of the answers, so both sides are sorted. That the order is kept is a theorem.
Needs `agda` of the study's pin on the PATH.
"""
import random
import re
import shutil
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "ca11e"))
sys.dont_write_bytecode = True
from prices import OPTIONS, agda, agda_list, equation  # noqa: E402

SEED: Final = 19
SAMPLES: Final = 60
RUNS: Final = 4                      # closed runs of each query
FUEL: Final = 40
LARGEST: Final = 7                   # target; a draw below a draw below 11 is too much for Agda's evaluator


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca19f: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Source terms. A variable is its position in the list of all bindings, parameters first.

@dataclass(frozen=True)
class Var:
    at: int


@dataclass(frozen=True)
class Lit:
    value: int


@dataclass(frozen=True)
class Suc:
    of: "Term"


@dataclass(frozen=True)
class Call:
    name: str
    args: tuple["Term", ...]


@dataclass(frozen=True)
class Choice:
    left: "Term"
    right: "Term"


Term = Var | Lit | Suc | Call | Choice


@dataclass(frozen=True)
class Query:
    parameters: int
    draws: tuple[Term, ...]
    target: Term
    total: Term
    pair: tuple[Term, Term]
    test: str = "minus"              # or `monus`, which stops at zero


def show(t: Term) -> str:
    match t:
        case Var(at):
            return f"v{at}"
        case Lit(value):
            return str(value)
        case Suc(of):
            return f"(suc {show(of)})"
        case Call("+", (a, b)):
            return f"(fresh ({show(a)} + {show(b)}))"
        case Call("*", (a, b)):
            return f"(fresh ({show(a)} ×ⁿ {show(b)}))"
        case Call(name, args):
            return f"(fresh ({name} {' '.join(map(show, args))}))"
        case Choice(left, right):
            return f"({show(left)} ⁇ {show(right)})"


def declaration(name: str, q: Query) -> str:
    names = " ".join(f"v{i}" for i in range(q.parameters))
    text = f"settled ({q.test} {show(q.target)} {show(q.total)}) (pair {show(q.pair[0])} {show(q.pair[1])})"
    for i, draw in reversed([*enumerate(q.draws, q.parameters)]):
        text = f"(bind v{i} ⇐ {show(draw)} inn {text})"
    return f"{name} : {'Nat → ' * q.parameters}Pair\n{name} {names} = {text}\n"


# ---------------------------------------------------------------------------------------------------------------------
# The account: evaluation on demand

State = tuple[int | None, ...]


def values(q: Query, t: Term, s: State) -> Iterator[tuple[int, State]]:
    match t:
        case Var(at):
            known = s[at]
            if known is not None:
                yield known, s
                return
            for v, after in values(q, q.draws[at - q.parameters], s):
                yield v, after[:at] + (v,) + after[at + 1:]
        case Lit(value):
            yield value, s
        case Suc(of):
            yield from ((v + 1, after) for v, after in values(q, of, s))
        case Choice(left, right):
            yield from values(q, left, s)
            yield from values(q, right, s)
        case Call("upTo", (a,)):
            for v, after in values(q, a, s):
                yield from ((w, after) for w in range(v + 1))
        case Call("twice", (a,)):
            yield from ((2 * v, after) for v, after in values(q, a, s))
        case Call("never", _):
            return
        case Call("*", (a, b)):
            for v, after in values(q, a, s):
                if v == 0:
                    yield 0, after                       # the second factor isn't looked at
                else:
                    yield from ((v * w, last) for w, last in values(q, b, after))
        case Call(name, (a, b)):
            for v, after in values(q, a, s):
                yield from ((v + w if name == "+" else 1 + v + 2 * w, last) for w, last in values(q, b, after))
        case _:
            fail(f"no meaning: {t}")


def answers(q: Query, given: tuple[int, ...]) -> list[tuple[int, int]]:
    found = []
    for owed, s0 in values(q, q.target, given + (None,) * len(q.draws)):
        for paid, s1 in values(q, q.total, s0):
            if paid == owed or (q.test == "monus" and paid > owed):
                found += [(a, b) for a, s2 in values(q, q.pair[0], s1) for b, _ in values(q, q.pair[1], s2)]
    return sorted(found)


def is_sum(t: Term) -> bool:
    match t:
        case Var() | Lit():
            return True
        case Suc(of):
            return is_sum(of)
        case Call("+", (a, b)):
            return is_sum(a) and is_sum(b)
        case _:
            return False


def why_not(q: Query) -> str | None:
    """Whether the producer must refuse, and what for"""
    if any(not isinstance(d, Call) for d in q.draws):
        return "a draw that isn't a call"
    if any(not is_sum(a) for d in q.draws if isinstance(d, Call) for a in d.args):
        return "an argument that isn't a sum"
    if q.test != "minus":
        return "another subtraction"
    if not (isinstance(q.target, Var) and q.target.at < q.parameters):
        return "a target that isn't a parameter"
    if not is_sum(q.total):
        return "a total that isn't a sum"
    if not all(map(is_sum, q.pair)):
        return "a pair that isn't of sums"
    return None


# ---------------------------------------------------------------------------------------------------------------------
# Random queries

def drawn(r: random.Random) -> Query:
    parameters, count = r.randrange(2, 5), r.randrange(1, 4)

    def sum_over(size: int, depth: int) -> Term:
        kind = r.random()
        if depth == 0 or kind < 0.3:
            return Var(r.randrange(size)) if r.random() < 0.85 else Lit(r.randrange(3))
        return Suc(sum_over(size, depth - 1)) if kind < 0.45 else Call("+", (sum_over(size, depth - 1), sum_over(size, depth - 1)))

    def draw(size: int) -> Term:
        name = r.choices(("upTo", "twice", "weigh", "+", "never"), (12, 2, 3, 2, 1))[0]
        count_args = 2 if name in ("weigh", "+") else 1
        return Call(name, tuple(Var(r.randrange(size)) if r.random() < 0.7 else sum_over(size, 1) for _ in range(count_args)))
    draws = tuple(draw(parameters + i) for i in range(count))
    size = parameters + count
    newest = Var(size - 1)           # so that the last draw matters
    q = Query(parameters, draws, Var(r.randrange(parameters)), Call("+", (newest, sum_over(size, 2))), (sum_over(size, 1), sum_over(size, 1)))
    if r.random() < 0.6:
        return q
    a, b = Var(r.randrange(size)), Var(r.randrange(size))
    odd: Term = r.choice((Call("*", (a, b)), Call("upTo", (a,)), Choice(a, b)))
    match r.randrange(6):
        case 0:
            return Query(q.parameters, q.draws, q.target, Call("+", (newest, odd)), q.pair)
        case 1:
            return Query(q.parameters, q.draws, q.target, q.total, (odd, newest))
        case 2:
            return Query(q.parameters, q.draws, newest, q.total, q.pair)
        case 3:
            return Query(q.parameters, q.draws, q.target, q.total, q.pair, "monus")
        case 4:
            return Query(q.parameters, (Choice(Var(0), Var(1)), *q.draws[1:]), q.target, q.total, q.pair)
        case _:
            return Query(q.parameters, (Call("upTo", (Call("twice", (Var(0),)),)), *q.draws[1:]), q.target, q.total, q.pair)


HEAD: Final = OPTIONS + """

-- Written by agda/ca19f/replay.py.
module Compared where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime hiding (run)
open import Kics.Examples
open import Link.Certify
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled)
open import CA11H.Lenient using (monus; R-lenient)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA19F.Queries using (_×ⁿ_; never)
open import CA19F.Package
open import CA19F.HandOver

is-checked : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Bool
is-checked (checked _)  = true
is-checked (ordinary _) = false

before : Nat × Nat → Nat × Nat → Bool
before (zero , zero)   (zero , _)      = true
before (zero , suc b)  (zero , zero)   = false
before (zero , suc b)  (zero , suc d)  = before (zero , b) (zero , d)
before (zero , _)      (suc _ , _)     = true
before (suc _ , _)     (zero , _)      = false
before (suc a , b)     (suc c , d)     = before (a , b) (c , d)

put : Bool → Nat × Nat → Nat × Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
put true  x y ys rest = x ∷ y ∷ ys
put false x y ys rest = y ∷ rest

insert : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
insert x []       = x ∷ []
insert x (y ∷ ys) = put (before x y) x y ys (insert x ys)

sorted : List (Nat × Nat) → List (Nat × Nat)
sorted []       = []
sorted (x ∷ xs) = insert x (sorted xs)

-- The whole outcome, sorted, and the answers of the quick way
asked : {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Envᴸ Δ → (List (Nat × Nat) × Status) × List (Nat × Nat)
asked o γ = let r = ask 99 FUEL o [] γ in (sorted (answers r) , status r) , sorted (fst (ask-quick 99 FUEL o [] γ))

unquoteDecl ×ᴸ ×ᴱ R-× = certify R-lenient (quote _×ⁿ_) ×ᴸ ×ᴱ R-×
unquoteDecl neverᴸ neverᴱ R-0 = certify R-× (quote never) neverᴸ neverᴱ R-0

""".replace("FUEL", str(FUEL))


def pairs_text(found: list[tuple[int, int]]) -> str:
    return agda_list([f"({a} , {b})" for a, b in found])


def written(number: int, q: Query, r: random.Random) -> tuple[str, int, int]:
    """The declaration, its offer and its runs; how many runs have an answer, and how many answers there are twice"""
    n = number + 1
    text = declaration(f"q{n}", q)
    text += f"unquoteDecl q{n}ᴸ q{n}ᴱ R-{n} = certify R-0 (quote q{n}) q{n}ᴸ q{n}ᴱ R-{n}\n"
    text += f"unquoteDecl o{n} = hand-over R-{n} (quote q{n}) o{n}\n"
    text += equation(f"is-checked o{n}", "false" if why_not(q) else "true")
    paying = twice = 0
    for _ in range(RUNS):
        given = tuple(r.randrange(4) for _ in range(q.parameters))
        if isinstance(q.target, Var) and q.target.at < q.parameters:         # aim at a target that has an answer, if one has
            tried = [given[:q.target.at] + (t,) + given[q.target.at + 1:] for t in range(LARGEST + 1)]
            given = r.choice([g for g in tried if answers(q, g)] or tried)
        found = answers(q, given)
        paying += bool(found)
        twice += len(set(found)) < len(found)
        env = "tt"
        for value in given:
            env = f"({env} , numᴸ {value})"
        text += equation(f"asked o{n} {env}", f"(({pairs_text(found)} , exhausted) , {pairs_text(found)})")
    return text + "\n", paying, twice


def compare(root: Path) -> None:
    r = random.Random(SEED)
    queries = [drawn(r) for _ in range(SAMPLES)]
    reasons = [why_not(q) for q in queries]
    parts = [written(i, q, r) for i, q in enumerate(queries)]
    shapes = [
        ("a package", sum(w is None for w in reasons)),
        *((f"no package, for {w}", reasons.count(w)) for w in sorted({w for w in reasons if w})),
        ("a draw that depends on another draw", sum(any(uses(d, q.parameters) for d in q.draws) for q in queries)),
        ("a function of two arguments", sum(any(isinstance(d, Call) and len(d.args) == 2 for d in q.draws) for q in queries)),
        ("a draw that nothing reads", sum(idle(q) for q in queries)),
        ("an answer that comes twice", sum(bool(t) for _, _, t in parts)),
    ]
    for name, amount in shapes:
        if amount == 0:
            fail(f"no query has {name}")
        print(f"  queries with {name}: {amount}")
    if len({w for w in reasons if w}) != 6:
        fail("a kind of refusal is missing")
    print(f"  runs with an answer: {sum(p for _, p, _ in parts)} of {SAMPLES * RUNS}")
    (root / "Compared.agda").write_text(HEAD + "".join(text for text, _, _ in parts))
    accepted, said = agda(root, "Compared.agda")
    if not accepted:
        fail(f"the comparison is refused: {said[-3000:]}")
    print(f"compared: {len(queries)} queries, {sum(text.count(' = refl') for text, _, _ in parts)} equations")


def reads(t: Term) -> set[int]:
    match t:
        case Var(at):
            return {at}
        case Suc(of):
            return reads(of)
        case Call(_, args):
            return set().union(*map(reads, args))
        case Choice(left, right):
            return reads(left) | reads(right)
        case _:
            return set()


def uses(t: Term, first: int) -> bool:
    return any(at >= first for at in reads(t))


def idle(q: Query) -> bool:
    used = set().union(*map(reads, (q.target, q.total, *q.pair, *q.draws)))
    return any(i not in used for i in range(q.parameters, q.parameters + len(q.draws)))


# ---------------------------------------------------------------------------------------------------------------------
# Faults. In the producer and in the syntax, the equations of a package must refuse them. In what the user runs, the
# proof must. The place of an argument isn't among them: an argument is a sum, and generated addition makes no choice, so
# Agda finds the programs equal wherever its supply comes from.

FAULTS: Final = (
    ("producer: the target counts the draws around it", "HandOver", "outside d x else", "inr x else"),
    ("producer: the two sides of a sum change places", "HandOver", "made (quote _⊕_) (a′ ∷ b′ ∷ [])", "made (quote _⊕_) (b′ ∷ a′ ∷ [])"),
    ("producer: any function is taken for +", "HandOver", "plus (is (quote +ᴱ) f)", "plus true"),
    ("producer: any function is taken for the subtraction", "HandOver", "(k ==ⁿ quote call) && is (quote minusᴱ) f", "(k ==ⁿ quote call)"),
    ("producer: the pair is turned round", "HandOver", "made (quote test) (g′ ∷ x′ ∷ y′ ∷ [])", "made (quote test) (g′ ∷ y′ ∷ x′ ∷ [])"),
    ("producer: a successor is dropped", "HandOver", "inr (made (quote up) (a′ ∷ []))", "inr a′"),
    ("syntax: a draw has another place in the supply", "Program", "apply Φ (f (left (left s)))", "apply Φ (f (left s))"),
    ("syntax: the source term has the pair turned round", "Program", "pairᵉ (term a) (term b)", "pairᵉ (term b) (term a)"),
    ("user: a key that isn't known yet is dropped", "Program", "unless-there nothing  i ks = i ∷ ks", "unless-there nothing  i ks = ks"),
    ("user: the keys of earlier numbers are forgotten", "Program", "keysᴱ Γ γ ++ keysᴺ a", "keysᴺ a"),
    ("user: the target is read one too small", "Program", "suc-of (just n) = just (suc n)", "suc-of (just n) = just n"),
    ("user: an unknown target gets hints all the same", "Package", "route-for nothing  P = plain", "route-for nothing  P = hints-for 0 P"),
)


def fault(root: Path) -> None:
    def one(number: int, name: str, module: str, old: str, new: str) -> str:
        copy = root / str(number)
        shutil.copytree(HERE / "src", copy / "src", ignore=shutil.ignore_patterns("_build"))
        shutil.copytree(HERE / "clients", copy / "clients", ignore=shutil.ignore_patterns("_build"))
        library(copy)
        file = copy / "clients" / "CA19F" / f"{module}.agda"
        text = file.read_text()
        if old not in text:
            fail(f"the fault was not put in: {name}")
        file.write_text(text.replace(old, new))
        accepted, said = agda(copy, "clients/CA19F/Controls.agda")
        found = re.search(r"CA19F/(\w+)\.agda:(\d+)\.\S+ error: \[(\w+)", said)
        if accepted or not found:
            fail(f"not noticed: {name}\n{said[-800:]}")
        line = file.with_name(f"{found[1]}.agda").read_text().splitlines()[int(found[2]) - 1].strip()
        return f"{name}: {found[3]} in {found[1]}, `{line[:70]}`"
    with ThreadPoolExecutor(3) as pool:
        for line in pool.map(lambda numbered: one(numbered[0], *numbered[1]), enumerate(FAULTS)):
            print(line, flush=True)


# ---------------------------------------------------------------------------------------------------------------------

def library(root: Path) -> None:
    (root / "cleap-agda.agda-lib").write_text("name: ca19f\ninclude: src clients .\nflags: --safe -W error\n")


def main() -> None:
    match sys.argv[1:]:
        case ["compare" | "fault" as mode]:
            with tempfile.TemporaryDirectory() as name:
                root = Path(name)
                if mode == "fault":
                    fault(root)
                    return
                for part in ("src", "clients"):
                    shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build"))
                library(root)
                compare(root)
        case _:
            fail("give `compare` or `fault`")


if __name__ == "__main__":
    main()
