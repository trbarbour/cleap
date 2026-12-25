import Cleap.Source.Trace
import Std.Data.HashMap

/-!
A bounded search for counterexamples to the claims of step REP18 (doc/TASK-LEAN-PARALLEL-501.md; results in
doc/reports/REPORT-REP18.md). By hand, after `lake build`, from the repository's root:

    lake env lean --run scripts/rep18/enumerate.lean [bound for bits] [bound for pairs]

The bounds are 6 and 6 if none are given, which takes about five minutes. It imports the source language only,
so what it finds doesn't rest on the proofs. The sample: every piece with one free shared bit `x` up to `bound` nodes
(a coin or a name counts one), from both literals, `x`, `false <|> true` at place 1, names of bits, `let y := bit; _`,
`if`, and pairs. Two pieces are compared by the trees of their tests: which place is asked for next, and what each
alternative leads to, down to the results.

* **fixed closure**: for each environment `d` of `closures`, the tests put `x` anywhere among the bits of the result.
  Pieces that agree in all of them must agree under the `clients`: with the piece shared, and with the piece run at
  each use and only `x` shared.
* **all environments**: the environment is `false <|> true` at place 9, which no piece uses, and the tests look at the
  result only. Pieces that agree must agree under every client in every environment of `closures`.
* for each test of a fixed closure, the first pair of pieces that only this test tells apart.
-/

open Cleap.Trace

namespace Cleap.Rep18.Enumerate

abbrev Bit : Ty := .bit
abbrev Bits : Ty := .pair .bit .bit
def coin {Γ : Ctx} (place : Nat := 1) : Tm Γ Bit := .choice place (.lit false) (.lit true)

/-! ## The pieces, by size -/

/-- The context with `n` shared bits, and its names. -/
def ctx : Nat → Ctx
  | 0 => []
  | n + 1 => .shared .bit :: ctx n
def names : (n : Nat) → List (Var (ctx n) (.shared .bit))
  | 0 => []
  | n + 1 => .here :: (names n).map .there

/-- The ways to split `n` nodes in two parts, neither empty. -/
def parts (n : Nat) : List (Nat × Nat) := (List.range n).filterMap fun i => if i = 0 then none else some (i, n - i)

/-- Bits of exactly `size` nodes. The fuel is the size. -/
def bitsOf : (fuel : Nat) → (n size : Nat) → List (Tm (ctx n) Bit)
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | _ + 1, n, 1 => [.lit false, .lit true, coin 1] ++ (names n).map .var
  | f + 1, n, size + 2 =>
    ((parts (size + 1)).flatMap fun (i, j) =>
      (bitsOf f n i).flatMap fun e => (bitsOf f (n + 1) j).map fun t => .letS e t) ++
    (parts (size + 1)).flatMap fun (i, r) => (parts r).flatMap fun (j, k) =>
      (bitsOf f n i).flatMap fun c => (bitsOf f n j).flatMap fun a => (bitsOf f n k).map fun b => .ite c a b

/-- Pairs of exactly `size` nodes. -/
def pairsOf : (fuel : Nat) → (n size : Nat) → List (Tm (ctx n) Bits)
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | f + 1, n, size + 1 =>
    ((parts size).flatMap fun (i, j) =>
      (bitsOf size n i).flatMap fun a => (bitsOf size n j).map fun b => .pair a b) ++
    ((parts size).flatMap fun (i, j) =>
      (bitsOf size n i).flatMap fun e => (pairsOf f (n + 1) j).map fun t => .letS e t)

def upTo {α : Type} (bound : Nat) (exactly : Nat → List α) : List α := (List.range (bound + 1)).flatMap exactly

/-! ## The environments -/

/-- Closed bits, with their names: two values, and six that wait, one of them for a value that is known before. -/
def closures : List (String × Tm [] Bit) :=
  [("true", .lit true), ("false", .lit false), ("coin at 1", coin 1), ("coin at 2", coin 2),
    ("coin at 1, true either way", .choice 1 (.lit true) (.lit true)),
    ("not (coin at 1)", .ite (coin 1) (.lit true) (.lit false)),
    ("two coins at 1, the second one", .ite (coin 1) (coin 1) (coin 1)),
    ("two coins at 1, whether they differ", .ite (coin 1) (coin 1) (.ite (coin 1) (.lit true) (.lit false)))]

/-! ## Trees -/

def text : (a : Ty) → Val a → String
  | .bit, (b : Bool) => if b then "1" else "0"
  | .pair a b, (v, w) => text a v ++ text b w

/-- All runs of a program, as text. A run asks for no more than `fuel` alternatives. -/
def tree {a : Ty} (e : Tm [] a) : (fuel : Nat) → List Bool → String
  | 0, _ => "too deep"
  | fuel + 1, ks => match run e ks with
    | .ok v _ => text a v
    | .need i => s!"{i}({tree e fuel (ks ++ [false])},{tree e fuel (ks ++ [true])})"
    | .stuck => "stuck"

/-- A kind of piece: its tests and its clients in the scope of `x`. -/
structure Kind (a : Ty) where
  /-- Tests that use the result (index 0) and `x` (index 1). -/
  tests : List (String × (b : Ty) × Tm [.shared a, .shared .bit] b)
  /-- Tests that use the result only. -/
  alone : List ((b : Ty) × Tm [.shared a] b)
  shared : List ((b : Ty) × Tm [.shared a, .shared .bit] b)
  /-- Clients that run the piece at each use. -/
  code : List ((b : Ty) × Tm [.code a, .shared .bit] b)

def bitKind : Kind .bit :=
  let y : Tm [.shared Bit, .shared Bit] Bit := .var .here
  let x : Tm [.shared Bit, .shared Bit] Bit := .var (.there .here)
  let r {Γ : Ctx} : Tm (.code Bit :: Γ) Bit := .call .here
  let x' : Tm [.code Bit, .shared Bit] Bit := .var (.there .here)
  { tests := [("y", ⟨_, y⟩), ("(x, y)", ⟨_, .pair x y⟩), ("(y, x)", ⟨_, .pair y x⟩)]
    alone := [⟨_, .var .here⟩]
    shared := [⟨_, .ite y (.pair x y) (.pair y x)⟩, ⟨_, .ite x (.pair y x) y'⟩, ⟨_, .ite x (.lit true) y⟩]
    code := [⟨_, .pair r r⟩, ⟨_, .pair r (.pair r x')⟩, ⟨_, .pair r (.pair x' r)⟩, ⟨_, .pair x' (.pair r r)⟩,
      ⟨_, .ite r (.pair r x') (.pair x' (.ite r r (.lit true)))⟩,
      ⟨_, .letS r (.letS (.call (.there .here)) (.pair (.var .here) (.pair (.var (.there .here))
        (.pair (.call (.there (.there .here))) (.var (.there (.there (.there .here))))))))⟩] }
where y' : Tm [.shared Bit, .shared Bit] Bits := .pair (.var .here) (.var .here)

def pairKind : Kind Bits :=
  let p : Tm [.shared Bits, .shared Bit] Bits := .var .here
  let a : Tm [.shared Bits, .shared Bit] Bit := .fst p
  let b : Tm [.shared Bits, .shared Bit] Bit := .snd p
  let x : Tm [.shared Bits, .shared Bit] Bit := .var (.there .here)
  let q : Tm [.shared Bits] Bits := .var .here
  let two (t : Tm [.shared Bits, .shared Bits, .code Bits, .shared Bit] Bits) :
      (b : Ty) × Tm [.code Bits, .shared Bit] b := ⟨_, .letS (.call .here) (.letS (.call (.there .here)) t)⟩
  let u : Tm [.shared Bits, .shared Bits, .code Bits, .shared Bit] Bits := .var .here
  let v : Tm [.shared Bits, .shared Bits, .code Bits, .shared Bit] Bits := .var (.there .here)
  let z : Tm [.shared Bits, .shared Bits, .code Bits, .shared Bit] Bit := .var (.there (.there (.there .here)))
  { tests := [("a", ⟨_, a⟩), ("b", ⟨_, b⟩), ("(a, b)", ⟨_, .pair a b⟩), ("(b, a)", ⟨_, .pair b a⟩),
      ("(x, a)", ⟨_, .pair x a⟩), ("(x, b)", ⟨_, .pair x b⟩), ("(a, x)", ⟨_, .pair a x⟩), ("(b, x)", ⟨_, .pair b x⟩),
      ("(x, a, b)", ⟨_, .pair x (.pair a b)⟩), ("(x, b, a)", ⟨_, .pair x (.pair b a)⟩),
      ("(a, x, b)", ⟨_, .pair a (.pair x b)⟩), ("(b, x, a)", ⟨_, .pair b (.pair x a)⟩),
      ("(a, b, x)", ⟨_, .pair a (.pair b x)⟩), ("(b, a, x)", ⟨_, .pair b (.pair a x)⟩)]
    alone := [⟨_, .fst q⟩, ⟨_, .snd q⟩, ⟨_, q⟩, ⟨_, .pair (.snd q) (.fst q)⟩]
    shared := [⟨_, .ite a (.pair x b) (.pair b x)⟩, ⟨_, .ite x (.pair a b) (.pair b a)⟩]
    code := [two (.pair (.fst u) (.ite (.snd v) (.snd u) (.fst v))), two (.pair (.fst u) (.ite z (.snd u) (.fst v))),
      two (.ite (.fst u) (.pair (.snd v) (.fst v)) (.pair (.snd u) z)),
      two (.pair (.ite (.snd u) (.fst v) (.snd v)) (.ite (.fst u) (.snd v) z))] }

/-! ## The search -/

def varIx : {Γ : Ctx} → {b : Bind} → Var Γ b → Nat
  | _, _, .here => 0
  | _, _, .there x => varIx x + 1

/-- A program as text; a name is its number, counted from the innermost `let`. -/
def write : {Γ : Ctx} → {a : Ty} → Tm Γ a → String
  | _, _, .lit b => if b then "true" else "false"
  | _, _, .choice i a b => s!"({write a} <{i}> {write b})"
  | _, _, .ite c a b => s!"(if {write c} then {write b} else {write a})"
  | _, _, .pair a b => s!"({write a}, {write b})"
  | _, _, .fst e => s!"{write e}.1"
  | _, _, .snd e => s!"{write e}.2"
  | _, _, .var x => s!"#{varIx x}"
  | _, _, .call x => s!"run #{varIx x}"
  | _, _, .letS e t => s!"let {write e}; {write t}"
  | _, _, .letN e t => s!"let code {write e}; {write t}"

variable {a : Ty}

def depth : Nat := 24

def inShared (d : Tm [] Bit) (e : Tm [.shared .bit] a) (t : (b : Ty) × Tm [.shared a, .shared .bit] b) : String :=
  tree (.letS d (.letS e t.2)) depth []
def inCode (d : Tm [] Bit) (e : Tm [.shared .bit] a) (t : (b : Ty) × Tm [.code a, .shared .bit] b) : String :=
  tree (.letS d (.letN e t.2)) depth []

def Kind.clients (K : Kind a) (d : Tm [] Bit) (e : Tm [.shared .bit] a) : List String :=
  K.shared.map (inShared d e) ++ K.code.map (inCode d e)

/-- Pieces in one class of `key` must have equal `image`s. -/
def classes (es : List (Tm [.shared .bit] a)) (key image : Tm [.shared .bit] a → List String) :
    IO (Nat × Nat × Nat) := do
  let mut found : Std.HashMap (List String) (Tm [.shared .bit] a × List String) := {}
  let mut joined := 0
  let mut wrong := 0
  for e in es do
    match found[key e]? with
    | none => found := found.insert (key e) (e, image e)
    | some (e', cs) =>
      joined := joined + 1
      if image e != cs then
        wrong := wrong + 1
        if wrong ≤ 3 then IO.println s!"  COUNTEREXAMPLE: {write e'}   and   {write e}"
  return (found.size, joined, wrong)

/-- The first two pieces that agree in all tests but the one with number `i`. -/
def onlyBy (es : List (Tm [.shared .bit] a)) (keys : Tm [.shared .bit] a → List String) (i : Nat) :
    Option String := Id.run do
  let mut seen : Std.HashMap (List String) (String × Tm [.shared .bit] a) := {}
  for e in es do
    let k := keys e
    match seen[k.eraseIdx i]? with
    | none => seen := seen.insert (k.eraseIdx i) (k[i]!, e)
    | some (t, e') => if t != k[i]! then return some s!"{write e'}   and   {write e}"
  return none

def search (name : String) (K : Kind a) (es : List (Tm [.shared .bit] a)) : IO UInt32 := do
  IO.println s!"{name}: {es.length} pieces"
  let mut wrong := 0
  for (n, d) in closures do
    let keys := fun e => K.tests.map fun t => inShared d e t.2
    let (c, j, w) ← classes es keys (K.clients d)
    IO.println s!" x := {n}: {c} classes, {j} comparisons with the clients, {w} counterexamples"
    wrong := wrong + w
    for (t, i) in K.tests.zipIdx do
      IO.println s!"    only {t.1} tells: {(onlyBy es keys i).getD "none"}"
  let (c, j, w) ← classes es (fun e => K.alone.map fun t => tree (.letS (.letS (coin 9) e) t.2) depth [])
    (fun e => closures.flatMap fun d => K.clients d.2 e)
  IO.println s!" x := coin at a place of its own, result only: {c} classes, {j} comparisons in all environments, \
    {w} counterexamples"
  return if wrong + w = 0 then 0 else 1

end Cleap.Rep18.Enumerate

open Cleap.Rep18.Enumerate in
def main (args : List String) : IO UInt32 := do
  let bits := (args[0]?.bind String.toNat?).getD 6
  let pairs := (args[1]?.bind String.toNat?).getD 6
  let a ← search s!"bits up to {bits} nodes" bitKind (upTo bits fun n => bitsOf n 1 n)
  let b ← search s!"pairs up to {pairs} nodes" pairKind (upTo pairs fun n => pairsOf n 1 n)
  return a + b
