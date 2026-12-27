#!/usr/bin/env python3
"""Step CA30N: CA29N's client with places and work, compiled, checked against an account that shares no code with it, counted and
measured (doc/reports/REPORT-CA30N.md). Run by hand; the study's check covers agda/clients/CA30N and agda/test/refused/CA30N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30n/run.py check'                 replies and both accounts, small sizes
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30n/run.py count'                 keys compared in the compiled program (GHC's -fhpc)
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30n/run.py force'                 nodes that stop the program when they are looked at
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30n/run.py fault'                 wrong programs; the check must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30n/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30n/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca30n/run.py table <raw.csv>                                            the summary, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The ways of the
two trees are listed and joined as in CA29M's account. What happens to the two accounts is told here, from the list of successes.
"""
import csv
import importlib.util
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]


def landed(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
places: Final = landed("ca29m")                            # the ways, the pairs and the records of each scope
asking_once: Final = landed("ca29n")                       # the account of compared keys
Request = places.Request
BIG: Final = places.BIG
Note = tuple[str, int, int]                                # what happened, entries, visits


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30n: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

def told(successes: list[places.Success], keys: int, room: int, work: int, carried: bool) -> list[Note]:
    """The first success is searched, the second one pays for the keys, unless they are carried, and from then on each scope tries
    once to have a record. It is made at the scope's first success and released when the scope is over."""
    events: list[Note] = []
    if not carried:
        if len(successes) < 2:
            return []
        if keys > work:
            return [("=!", 0, work)]
        events, work, successes = [("=", 0, keys)], work - keys, successes[1:]
    tried: dict[tuple[object, ...], int] = {}              # the scopes that are open and have tried, with the entries that are alive
    free = room
    for s in [*successes, None]:
        open_now = [s.own[:k] for k in s.scopes] if s else []
        for scope in [x for x in reversed(tried) if x not in open_now]:
            if (alive := tried.pop(scope)) >= 0:
                events.append(("-", alive, 0))
                free += alive
        if s is None or open_now[-1] in tried or work == 0:
            continue
        taken = spent = 0
        how = "+"
        for answer in s.record:
            if spent == work:
                how = "?"
                break
            spent += 1
            if answer and taken == free:
                how = "!"
                break
            taken += answer
        events.append((how, taken, spent))
        work -= spent
        free -= taken if how == "+" else 0
        tried[open_now[-1]] = taken if how == "+" else -1  # given up, and not tried again
    if free != room:
        fail("the account doesn't come out even")
    return events


def sums(a: places.Account, room: int, work: int, carried: bool) -> tuple[int, int, int]:
    """The most entries at one time, all visits, and those before the first pair"""
    events = told(a.successes, a.keys, room, work, carried)
    live = most = 0
    for what, k, _ in events:
        most = max(most, live + (k if what != "-" else 0))
        live += {"+": k, "-": -k}.get(what, 0)
    return most, *(sum(c for _, _, c in part) for part in (events, told(a.successes[:a.first], a.keys, room, work, carried)))


def expected(r: Request) -> str:
    if r.engine not in "ncrx":
        return places.expected(r)
    a = places.account(r.query, r.p, r.n, r.before)
    if r.demand not in "toh":
        return places.expected(Request("f", *(getattr(r, x) for x in ("query", "p", "n", "room", "work", "before", "demand", "times"))))
    if r.engine == "c":
        return "not a request\n"
    match r.demand:
        case "o":
            return ("".join(places.written(note) + " " for note in told(a.successes, a.keys, r.room, r.work, r.engine == "r")) + "end\n") * r.times
        case "h":
            return "{} {} {}\n".format(*sums(a, r.room, r.work, r.engine == "r")) * r.times
    caller = "1" + (r.before if r.before != "n" and places.both(r.query, r.p)[0][0][0] else "")
    return ("".join(f"{x},{y}:{left}:{bits}{caller} " for x, y, left, bits in a.pairs) + a.status + "\n") * r.times


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def copy(root: Path) -> None:
    for part in ("src", "clients", "ca30n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded"))


def compiled(root: Path, *flags: str, main: str = "Main") -> Path:
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={x}" for x in flags), f"{main}.agda"]
    done = subprocess.run(command, cwd=root / "ca30n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / main


# Written by hand from the meaning of the requests, not from a run. In `n` with p = 1 the second tree has two groups of eight answers below
# one common key, which are 1 + 2 * 15 nodes. The first two successes are in different inner scopes or in the outer one: the first is
# searched, the keys cost 31 visits, each inner record has 8 entries for 16 visits, and the outer one 16 for all 31.
BY_HAND: Final = {
    "nnno 1 9 99 99 1": "=31 +8/16 -8 +8/16 -8 +16/31 -16 end\n", "nnno 1 9 23 77 1": "=31 +8/16 -8 +8/16 -8 ?6/14 end\n", "nnno 1 9 16 78 1": "=31 +8/16 -8 +8/16 -8 ?7/15 end\n",
    "rnno 1 9 99 99 1": "+16/31 +8/16 -8 +8/16 -8 -16 end\n", "xnno 1 9 99 99 1": "=31 +8/16 -8 +8/16 -8 +16/31 -16 end\n",
    "nnno 1 9 99 30 1": "=!30 end\n", "nnno 1 9 99 31 2": "=31 end\n" * 2, "nnnh 1 9 99 99 1": "16 94 0\n",
    "nyno 1 3 0 99 1": "=3 +0/3 -0 end\n", "ryno 1 3 0 99 1": "+0/3 -0 end\n", "nzno 1 9 0 99 1": "=7 +0/4 -0 +0/4 -0 end\n", "rzno 1 9 0 7 1": "+0/4 -0 ?0/3 end\n",
    "ncnl 1 2 0 0 1": "0,0 cut\n", "ccnl 1 2 0 0 1": "0,0 cut\n", "ncno 0 9 9 99 1": "end\n", "rcno 0 9 9 99 1": "+1/1 -1 end\n",
    "ndnt 1 2 1 9 1": "1,0:0:001 1,1:0:101 0,0:0:011 0,1:0:111 exhausted\n",
    "nxns 1 3 9 9 1": "not a request\n", "ncxs 1 3 9 9 1": "not a request\n", "ncnz 1 3 9 9 1": "not a request\n", "ccno 1 3 9 9 1": "not a request\n", "ncns 1 3 9 9": "not a request\n"}


def limits(query: str, p: int, n: int, before: str, carried: bool) -> list[tuple[int, int]]:
    """Places and work around what the accounts would take, and little of both"""
    a = places.account(query, p, n, before)
    entries, work, _ = sums(a, BIG, BIG, carried)
    return sorted({(max(room, 0), max(w, 0)) for room in (0, entries // 2, entries - 1, entries, BIG) for w in (0, a.keys - 1, a.keys, (a.keys + work) // 2, work - 1, work, BIG)})


@cache
def small(engines: str = "ncrx", befores: str = "n01") -> list[Request]:
    found: list[Request] = []
    for p, n in [*((p, n) for p in range(3) for n in (0, 1, 2, 4, 9)), (3, 7), (3, 9)]:
        for q in "lcterdnyoz" if p < 3 else "lcy":
            for before in befores:
                for e in engines if before != "0" else engines.replace("r", "").replace("x", ""):
                    for room, w in limits(q, p, n, before, e == "r") if e in "nr" else [(BIG, BIG), (2, 9), (0, 0)]:
                        plain = e == "n" and {room, w} <= {0, BIG}
                        demands = "sl1" if e == "c" else "tohs1l" if plain else "oh" if w == BIG else "ot"
                        found += [Request(e, q, p, n, room, w, before, demand, 2 if demand == "s" else 1) for demand in demands]
    return found


def wrong(program: Path, asked: list[Request]) -> list[str]:
    work = {r.text(): expected(r) for r in asked} | BY_HAND

    def differs(item: tuple[str, str]) -> str | None:
        sample = places.f.run(program, item[0])
        return None if sample is not None and sample.output == item[1] else f"'{item[0]}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {item[1][:200]!r}"
    with ThreadPoolExecutor(4) as pool:
        return [d for d in pool.map(differs, work.items()) if d]


def check(program: Path) -> None:
    if found := wrong(program, small()):
        fail(f"{len(found)} differ, first {found[0]}")
    by = {e: len({r.text() for r in small(e)}) for e in "ncrx"}
    print(f"compared: {by['n']} requests for this client, {by['r']} with keys carried from another call, {by['x']} offered the keys of another tree, {by['c']} for CA29N's; "
          f"{len(BY_HAND)} with results written by hand; none differs", flush=True)


Change = tuple[str, str, str]                              # the module, the part to change, and what comes instead
FAULTS: Final[tuple[tuple[str, tuple[Change, ...], bool], ...]] = (
    ("a released record gives no places back", (("Both", "next (k + free)", "next free"),), True),
    ("the visits of a record that is given up can be spent again", (("Both", "next q w′ free refused", "next q w free refused"),), True),
    ("the visits of a finished record can be spent again", (("Both", "next q w′ free′ (alive k r)", "next q w free′ (alive k r)"),), True),
    ("the visits for the keys can be spent again", (("Both", "x p left allowance waiting", "x p w allowance waiting"),), True),
    ("a record that is given up keeps its places", (("Both", "next q w′ free refused", "next q w′ 0 refused"),), True),
    ("a scope begins with the record outside it", (("Both", "((i , false) ∷ ε) t p w free waiting", "((i , false) ∷ ε) t p w free s"),), True),
    ("each key is taken for one that the second tree doesn't have", (("Both", "at-key (asked w s ks i)", "at-key false"),), True),
    ("the decisions made before the keys were found are taken for other keys", (("Both", "shareᴸ (ask-all ks own)", "shareᴸ (ask-all [] own)"),), True),
    ("a record is made with the fuel of the success that needs it", (("Both", "(begun-by own cs (Trace.spare x))", "(Trace.spare x)"),), True),
    ("the keys of another tree are used, because the name isn't compared", (
        ("Session", "same-part : part ≡ trimmed n δ u", "same-part : ⊤"), ("Session", "all-keys  : its-keys ≡ collected (trimmed n δ u) []", "all-keys  : ⊤"),
        ("Session", "(fst (bought-part b)) (snd (bought-part b))", "tt tt"),
        ("Session", "by (inr _) = nothing", "by (inr _) = just (known-keys (Known-keys.part k) (Known-keys.its-keys k) tt tt)")), True),
    ("the question is asked although nobody needs the answer: no reply changes", (("Both", "asked zero    waiting     ks i = true", "asked zero    waiting     ks i = known i ks"),), False))


def fault(root: Path, name: str, changes: tuple[Change, ...], seen: bool) -> str:
    for module, part, instead in changes:
        source = root / "clients" / "CA30N" / f"{module}.agda"
        text = source.read_text()
        if text.count(part) != 1:
            fail(f"the part to change isn't there once: {part}")
        source.write_text(text.replace(part, instead))
    found = wrong(compiled(root), small("nx", "n"))
    if bool(found) != seen:
        fail(f"not as it should be: {name}: {found[:1]}")
    return f"{name}: {len(found)} requests differ" + (f", first {found[0]}" if found else "")


def faults(directory: Path) -> None:
    right = directory / "right"
    copy(right)
    print(f"nothing is changed: {len(wrong(compiled(right), small('nx', 'n')))} requests differ", flush=True)
    # Copies with what was compiled already. The proofs aren't part of the program.
    roots = [shutil.copytree(right, directory / str(k)) for k in range(len(FAULTS))]
    with ThreadPoolExecutor(3) as pool:
        for line in pool.map(lambda x: fault(x[0], *x[1]), zip(roots, FAULTS, strict=True)):
            print(line, flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Counting the keys that are compared

COUNTED: Final = (("c", 12, 99), ("c", 40, 200), ("r", 3, 99), ("r", 5, 99), ("l", 12, 99), ("l", 40, 200), ("t", 12, 99), ("o", 3, 99), ("o", 5, 99))


def count(root: Path) -> None:
    program = compiled(root, "-fhpc")
    mix = (root / "ca30n" / ".hpc" / "MAlonzo.Code.CA13I.Keys.mix").read_text()
    boxes = re.findall(r"\(\d+:\d+-\d+:\d+,((?:TopLevelBox|LocalBox) \[[^\]]*\]|ExpBox \w+|BinBox \w+ \w+)\)", mix)
    known = next(k for k, box in enumerate(boxes) if re.fullmatch(r'TopLevelBox \["d_known_\d+"\]', box))

    def calls(r: Request) -> int:
        with tempfile.TemporaryDirectory(dir=root) as name:
            done = subprocess.run([str(program)], input=r.text() + "\n", cwd=name, capture_output=True, text=True, check=True)
            if done.stdout != expected(r):
                fail(f"'{r.text()}' differs")
            found = re.search(r'TixModule "MAlonzo\.Code\.CA13I\.Keys" \d+ \d+ \[([^\]]*)\]', (Path(name) / "Main.tix").read_text())
            return int(found[1].split(",")[known]) if found else 0

    def line(query: tuple[str, int, int]) -> str:
        q, p, n = query
        (finding, questions, number), more = asking_once.compared(q, p, n), asking_once.misses(q, p, n)
        finding, questions = finding + more[0], questions + more[1]
        b, c, k, mine, none, no_place = (calls(Request(e, q, p, n, l, w)) for e, l, w in (("b", 0, BIG), ("c", 0, BIG), ("k", BIG, BIG), ("n", BIG, BIG), ("n", BIG, 0), ("n", 0, BIG)))
        if mine != finding + questions:
            fail(f"{q} {p}: counted {mine}, but the account has {finding} and {questions}")
        return f"{q} {p} | {b} | {c} | {k} | {mine} | {finding} | {questions} | {number} | {none} | {no_place}"
    print("calls of `known`, one for each key compared and one at the end of a list; enough places and work unless it says otherwise")
    print("query | CA28M, work | CA29N, work | CA29M, both limits | this step, both limits | of these for finding the keys | for questions | questions | this step without work | without places")
    with ThreadPoolExecutor(4) as pool:
        for text in pool.map(line, COUNTED):
            print(text, flush=True)


# ---------------------------------------------------------------------------------------------------------------------
# Is a node paid for before it is looked at? In a driver of its own the second tree has one node that stops the program. The notes come
# out one by one, so what was printed before the stop is known.

FORCE: Final = '''{-# OPTIONS --cubical-compatible #-}
module Force where

open import Agda.Builtin.IO
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)
open import Agda.Builtin.Unit using () renaming (⊤ to Unit)
open import Kics.Base
open import Kics.Runtime
import CA27M.Live
open import Asking using (number ; last)
open import CA23R.Routes using (tracing)
open import CA28M.Work using (visits ; Paid)
open import CA13A.Stream using (Stream ; yield ; done)
open import CA29M.Scoped using (Event ; found ; has-keys ; no-keys ; made ; no-place ; no-work ; released)
open import CA30N.Both
open import CA30N.Session

{-# FOREIGN GHC import System.IO #-}
postulate
  interact : (List Char → List Char) → IO Unit
  stop     : {A : Set} → A
{-# COMPILE GHC interact = \\ f -> hSetBuffering stdout NoBuffering >> getContents >>= mapM_ putChar . f #-}
{-# COMPILE GHC stop = \\ _ -> error "looked at" #-}

-- As CA29M's program writes them, but as a lazy list, so that a note is printed before the rest is known
infixr 5 _then_
_then_ : List Char → List Char → List Char
[]       then ds = ds
(c ∷ cs) then ds = c ∷ (cs then ds)

noted : {V : Set} → Stream (Event V) → List Char
noted (done p)    = primStringToList "end"
noted (yield e s) = note e then noted s
  where
  words : String → List Char → List Char
  words w cs = primStringToList w then cs
  of-both : String → Nat → Nat → List Char
  of-both w k c = words w (primStringToList (primShowNat k) then words "/" (primStringToList (primShowNat c) then words " " []))
  note : Event _ → List Char
  note (found _)      = []
  note (has-keys c)   = words "=" (primStringToList (primShowNat c) then words " " [])
  note (no-keys c)    = words "=!" (primStringToList (primShowNat c) then words " " [])
  note (made k c)     = of-both "+" k c
  note (no-place k c) = of-both "!" k c
  note (no-work k c)  = of-both "?" k c
  note (released k)   = words "-" (primStringToList (primShowNat k) then words " " [])

is : List ID
is = (true ∷ []) ∷ (true ∷ true ∷ []) ∷ (true ∷ true ∷ true ∷ []) ∷ []

whole : List ID → Nat → Tree Nat
whole []       v = ret v
whole (i ∷ js) v = choice i (whole js (v + v)) (whole js (suc (v + v)))

-- Node number k of this tree, counted from 0 in the order of a walk, stops the program.
with-stop : Nat → Tree Nat → Tree Nat
with-stop zero    t              = stop
with-stop (suc k) (choice i l r) = by (k <′ visits 99 [] l)
  where
  _<′_ : Nat → Nat → Bool
  a     <′ zero  = false
  zero  <′ suc b = true
  suc a <′ suc b = a <′ b
  less : Nat → Nat → Nat
  less a       zero    = a
  less zero    (suc b) = zero
  less (suc a) (suc b) = less a b
  by : Bool → Tree Nat
  by true  = choice i (with-stop k l) r
  by false = choice i l (with-stop (less k (visits 99 [] l)) r)
with-stop (suc k) t              = t

-- The first success looks at the left half only, and the second one pays for all keys.
halves : Tree Nat
halves = choice (true ∷ []) (ret 1) (ret 2)

keys-first : (k w : Nat) → List Char
keys-first k w = noted (Limited.limited tracing 99 w 99 [] halves (with-stop k (whole is 0)))

-- The keys are known, and the first success pays for a record.
record-first : (k w : Nat) → List Char
record-first k w = noted (Limited.Run.run-from tracing 99 99 [] (with-stop k (whole is 0)) (ready (with-stop k (whole is 0)) is tt w 99 CA27M.Live.waiting) (ret 1))

main : IO Unit
main = interact read
  where
  read : List Char → List Char
  read (c ∷ ' ' ∷ cs) = by (number cs)
    where
    go : Char → Nat → Nat → List Char
    go 'k' = keys-first
    go _   = record-first
    then-last : Nat → Maybe Nat → List Char
    then-last k (just w) = go c k w
    then-last k nothing  = []
    by : Maybe (Nat × List Char) → List Char
    by (just (k , ' ' ∷ ds)) = then-last k (last ds)
    by _                     = []
  read _ = []
'''


def force(root: Path) -> None:
    (root / "ca30n" / "Force.agda").write_text(FORCE)
    program = compiled(root, main="Force")
    nodes = 15
    print("the second tree has 15 nodes; one of them stops the program. In each of the lines: all places k of that node and all work w up to 16")
    for what, letter in (("the keys", "k"), ("a record", "r")):
        before = after = 0
        for k in range(8 if letter == "k" else 0, nodes):      # the first success has looked at the left half
            for w in range(17):
                done = subprocess.run([str(program)], input=f"{letter} {k} {w}", capture_output=True, text=True)
                stopped = "looked at" in done.stderr
                refusal = f"=!{w} " if letter == "k" else f"?{sum(node in ANSWERS for node in range(w))}/{w} " if w else ""
                if w <= k:                                   # node k is the (k + 1)st, and it isn't paid
                    if not done.stdout.startswith(refusal) or not stopped:
                        fail(f"{letter} {k} {w}: {done.stdout!r}, {done.stderr!r}")
                    before += 1
                else:
                    if done.stdout or not stopped:
                        fail(f"{letter} {k} {w}: {done.stdout!r}, {done.stderr!r}")
                    after += 1
        print(f"{what}: with too little work for the node the refusal is printed, and only the search after it stops: {before} cases; with enough work it stops before the note: {after} cases", flush=True)


ANSWERS: Final = {3, 4, 6, 7, 10, 11, 13, 14}              # the leaves of the tree of three keys, in the order of a walk


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

R = Request


def asking(query: str, p: int, n: int, first: int, every: int) -> list[Request]:
    """The first pair, `first` times, and all pairs, `every` times"""
    entries, work, _ = sums(places.account(query, p, n, "n"), BIG, BIG, False)
    enough = [("a", 0, 0), ("c", 0, BIG), ("k", BIG, BIG), ("m", BIG, BIG), ("n", BIG, BIG), ("r", BIG, BIG)]
    little = [("n", max(entries - 1, 0), BIG), ("n", entries // 2, BIG), ("n", BIG, work // 2), ("n", 0, BIG), ("n", BIG, 0)]
    return [*(R(e, query, p, n, room, w, demand="1", times=first) for e, room, w in enough), *(R(e, query, p, n, room, w, times=every) for e, room, w in [*enough, *little])]


PLAN: Final = [
    R("a", "n", 0, 0),                    # hardly more than the start of the program
    *asking("c", 40, 200, 20, 2),         # 41 records, one after the other
    *asking("l", 40, 200, 20, 2),         # one record of 861 entries for all
    *asking("n", 40, 200, 20, 2),         # 40 records in each other
    *asking("t", 60, 200, 4, 4),          # no record is used twice
    *asking("r", 5, 99, 20, 2),           # nor here, and the common keys come last
    *asking("o", 6, 99, 20, 2)]           # an outer record that is found again behind inner ones
MEMORY: Final = [r for q, p, n in (("c", 40, 200), ("n", 40, 200), ("l", 40, 200), ("r", 5, 99)) for r in asking(q, p, n, 1, 1) if r.demand == "s"]


def named(r: Request) -> str:
    if r.engine not in "nr":
        return {"a": "search", "c": "CA29N, work", "k": "CA29M, both", "m": "CA29M, both, early release"}[r.engine]
    entries, work, _ = sums(places.account(r.query, r.p, r.n, r.before), BIG, BIG, r.engine == "r")
    part = lambda x, whole: "enough" if x == BIG else "one too few" if whole and x == whole - 1 else str(x)
    return f"this step{', keys found in an earlier call of the same run' if r.engine == 'r' else ''}, places {part(r.room, entries)}, work {part(r.work, work)}"


def measure(program: Path, samples: int, raw: Path) -> None:
    wanted = {r: expected(r) for r in PLAN}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "elapsed s", "cpu s", "allocated MB", "held MB"])
        for turn in range(samples + 1):                  # the first round is a warm-up
            for r in PLAN if turn % 2 else reversed(PLAN):
                sample = places.f.run(program, r.text())
                if sample is None or sample.output != wanted[r]:
                    fail(f"'{r.text()}' prints {sample.output[:200] if sample else 'nothing'!r}; expected {wanted[r]!r}")
                if turn:
                    table.writerow([turn, r.text(), f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", f"{sample.held:.1f}"])
    print(f"measured: {len(PLAN)} requests, one warm-up and {samples} rounds, every output compared; none stopped or skipped")
    table_of(raw)


def table_of(raw: Path) -> None:
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    start = statistics.median(1000 * float(row["elapsed s"]) for row in groups[PLAN[0].text()])
    print("request | client | elapsed ms, median (range) | without the start, for one time | allocated MB")
    for r in PLAN:
        times = [1000 * float(row["elapsed s"]) for row in groups[r.text()]]
        print(f"{r.text()} | {named(r)} | {places.b.spread(times)} | {(statistics.median(times) - start) / r.times:.2f} | {statistics.median(float(row['allocated MB']) for row in groups[r.text()]):.1f}")


def memory(program: Path) -> None:
    print("request | client | entries at one time | live MB, sampled | collections in that run")
    for r in MEMORY:
        _, seen = places.b.peak(program, r.text(), expected(r), "-G1", "-A256k", "-F0.1")
        entries = sums(places.account(r.query, r.p, r.n, r.before), r.room, r.work, r.engine == "r")[0] if r.engine in "nr" else "-"
        print(f"{r.text()} | {named(r)} | {entries} | {float(seen['max_bytes_used']) / 1e6:.2f} | {seen['num_GCs']}", flush=True)


def main() -> None:
    match sys.argv[1:]:
        case ["table", raw]:
            table_of(Path(raw))
            return
        case ["check" | "memory" | "count" | "fault" | "force"] | ["measure", _, _]:
            pass
        case _:
            fail("check, count, force, fault, memory, measure <rounds> <raw.csv> or table <raw.csv>")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        if sys.argv[1] == "fault":
            faults(root)
            return
        copy(root)
        match sys.argv[1:]:
            case ["count"]:
                count(root)
            case ["force"]:
                force(root)
            case ["check"]:
                check(compiled(root))
            case ["memory"]:
                memory(compiled(root))
            case ["measure", rounds, raw]:
                measure(compiled(root), int(rounds), Path(raw).resolve())


if __name__ == "__main__":
    main()
