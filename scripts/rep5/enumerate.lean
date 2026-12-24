import Cleap.Source.Trace
import Std.Data.HashMap

/-!
A bounded search for counterexamples to `bits_iff` (doc/TASK-REP5.md, REP5.3; results in doc/reports/REPORT-REP5.md).
By hand, after `lake build`, from the repository's root:

    lake env lean --run scripts/rep5/enumerate.lean

It imports the source language only, so what it finds doesn't rest on the proof. Samples of closed programs for a
pair of bits, each in the order of its size (nodes of the term, a coin or a name counts one), and for equal sizes in the
order in which the constructors are written below:

* **all**: every program up to `bound` nodes, from both literals, `false <|> true` at place 1, names of bits,
  `let x := bit; _`, `if`, pairs, and `_ <|> _` between pairs, also at place 1;
* **coins**: `let x := coin; let y := coin; (s, t)` with `s` and `t` up to `width` nodes, from literals, `x`, `y`, `if`.
  Once with both coins at place 1, and once with `y` at place 2, where a place says which choice was met.

For each program its **tree** in each of the four tests is computed: which place is asked for next, and what each
alternative leads to, down to the results. So two trees are equal exactly if all runs have the same outcome. Then:

* two programs with four equal trees must have equal trees for each of the `clients`, which share the pair or run it
  twice, with interleaved demands. A difference would be a counterexample;
* for each test, the first program in the order for which an earlier one agrees in the other three tests and not in
  this one. That is the criterion for a smallest witness: the later of the two programs comes as early as possible.
-/

open Cleap.Trace

namespace Cleap.Rep5.Enumerate

abbrev Bit : Ty := .bit
abbrev Bits : Ty := .pair .bit .bit
def coin {Γ : Ctx} (place : Nat := 1) : Tm Γ Bit := .choice place (.lit false) (.lit true)

/-! ## The programs, by size -/

/-- The context with `n` shared bits, and its names. -/
def ctx : Nat → Ctx
  | 0 => []
  | n + 1 => .shared .bit :: ctx n
def names : (n : Nat) → List (Var (ctx n) (.shared .bit))
  | 0 => []
  | n + 1 => .here :: (names n).map .there

/-- The ways to split `n` nodes in two parts, neither empty. -/
def parts (n : Nat) : List (Nat × Nat) := (List.range n).filterMap fun i => if i = 0 then none else some (i, n - i)

/-- Bits of exactly `size` nodes. `coins` is false in the second sample. The fuel is the size. -/
def bitsOf (coins : Bool) : (fuel : Nat) → (n size : Nat) → List (Tm (ctx n) Bit)
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | _ + 1, n, 1 => [.lit false, .lit true] ++ (if coins then [coin 1] else []) ++ (names n).map .var
  | f + 1, n, size + 2 =>
    (if coins then (parts (size + 1)).flatMap fun (i, j) =>
      (bitsOf coins f n i).flatMap fun e => (bitsOf coins f (n + 1) j).map fun t => .letS e t else []) ++
    (parts (size + 1)).flatMap fun (i, r) => (parts r).flatMap fun (j, k) =>
      (bitsOf coins f n i).flatMap fun c => (bitsOf coins f n j).flatMap fun a => (bitsOf coins f n k).map fun b =>
        .ite c a b

/-- Pairs of exactly `size` nodes. -/
def pairsOf : (fuel : Nat) → (n size : Nat) → List (Tm (ctx n) Bits)
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | f + 1, n, size + 1 =>
    ((parts size).flatMap fun (i, j) =>
      (bitsOf true size n i).flatMap fun a => (bitsOf true size n j).map fun b => .pair a b) ++
    ((parts size).flatMap fun (i, j) =>
      (bitsOf true size n i).flatMap fun e => (pairsOf f (n + 1) j).map fun t => .letS e t) ++
    ((parts size).flatMap fun (i, j) =>
      (pairsOf f n i).flatMap fun a => (pairsOf f n j).map fun b => .choice 1 a b) ++
    (parts size).flatMap fun (i, r) => (parts r).flatMap fun (j, k) =>
      (bitsOf true size n i).flatMap fun c => (pairsOf f n j).flatMap fun a => (pairsOf f n k).map fun b => .ite c a b

def upTo (bound : Nat) : List (Nat × Tm [] Bits) :=
  (List.range (bound + 1)).flatMap fun size => (pairsOf size 0 size).map (size, ·)

def twoCoins (place width : Nat) : List (Nat × Tm [] Bits) :=
  (List.range (2 * width + 1)).flatMap fun size => (parts size).flatMap fun (i, j) =>
    if i ≤ width && j ≤ width then
      (bitsOf false i 2 i).flatMap fun s => (bitsOf false j 2 j).map fun t =>
        (size + 5, .letS coin (.letS (coin place) (.pair s t)))
    else []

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

abbrev p : Tm [.shared Bits] Bits := .var .here
def four (e : Tm [] Bits) : List String :=
  [tree e 9 [], tree (.fst e) 9 [], tree (.snd e) 9 [], tree (.letS e (.pair (.snd p) (.fst p))) 9 []]
def testNames : List String := ["whole pair", "p.1", "p.2", "second bit first"]

/-- Clients that use the pair several times. -/
def clients (e : Tm [] Bits) : List String :=
  let u : Tm [.shared Bits, .shared Bits, .code Bits] Bits := .var .here
  let v : Tm [.shared Bits, .shared Bits, .code Bits] Bits := .var (.there .here)
  let twice : Tm [.shared Bits, .shared Bits, .code Bits] Bits → Tm [] Bits := fun t =>
    .letN e (.letS (.call .here) (.letS (.call (.there .here)) t))
  [tree (.letS e (.ite (.snd p) (.pair (.fst p) (.snd p)) (.pair (.snd p) (.fst p)))) 17 [],
    tree (twice (.pair (.ite (.snd u) (.fst v) (.snd v)) (.ite (.fst u) (.snd v) (.fst v)))) 17 [],
    tree (twice (.ite (.fst u) (.pair (.snd v) (.fst v)) (.pair (.snd u) (.snd v)))) 17 []]

/-! ## The search -/

def varIx : {Γ : Ctx} → {b : Bind} → Var Γ b → Nat
  | _, _, .here => 0
  | _, _, .there x => varIx x + 1

/-- A program as text; a name is its number, counted from the innermost `let`. -/
def write : {Γ : Ctx} → {a : Ty} → Tm Γ a → String
  | _, _, .lit b => if b then "true" else "false"
  | _, _, .choice _ a b => s!"({write a} <|> {write b})"
  | _, _, .ite c a b => s!"(if {write c} then {write b} else {write a})"
  | _, _, .pair a b => s!"({write a}, {write b})"
  | _, _, .fst e => s!"{write e}.1"
  | _, _, .snd e => s!"{write e}.2"
  | _, _, .var x => s!"#{varIx x}"
  | _, _, .call x => s!"run #{varIx x}"
  | _, _, .letS e t => s!"let {write e}; {write t}"
  | _, _, .letN e t => s!"let code {write e}; {write t}"

def search (name : String) (ts : List (Nat × Tm [] Bits)) : IO UInt32 := do
  let mut classes : Std.HashMap (List String) (Tm [] Bits × List String) := {}
  let mut others : Array (Std.HashMap (List String) (String × Nat × Tm [] Bits)) := Array.replicate 4 {}
  let mut found : Array (Option String) := Array.replicate 4 none
  let mut joined := 0
  let mut wrong := 0
  for (size, e) in ts do
    let k := four e
    for i in [0:4] do
      if found[i]!.isNone then
        match others[i]![k.eraseIdx i]? with
        | none => others := others.modify i (·.insert (k.eraseIdx i) (k[i]!, size, e))
        | some (t, size', e') =>
          if t != k[i]! then
            found := found.set! i (some s!"{size'} and {size} nodes: {write e'}   and   {write e}")
    match classes[k]? with
    | none => classes := classes.insert k (e, clients e)
    | some (e', cs) =>
      joined := joined + 1
      if clients e != cs then
        wrong := wrong + 1
        IO.println s!"COUNTEREXAMPLE: {write e'}   and   {write e}"
  IO.println s!"{name}: {ts.length} programs, {classes.size} classes"
  IO.println s!"  {joined} comparisons with the clients, {wrong} counterexamples"
  for i in [0:4] do
    IO.println s!"  only `{testNames[i]!}` tells: {found[i]!.getD "none"}"
  return if wrong = 0 then 0 else 1

end Cleap.Rep5.Enumerate

open Cleap.Rep5.Enumerate in
def main (args : List String) : IO UInt32 := do
  let bound := (args[0]?.bind String.toNat?).getD 9
  let width := (args[1]?.bind String.toNat?).getD 4
  let a ← search s!"all, up to {bound} nodes" (upTo bound)
  let b ← search s!"coins at one place, fields up to {width} nodes" (twoCoins 1 width)
  let c ← search s!"coins at two places, fields up to {width} nodes" (twoCoins 2 width)
  return a + b + c
