import Cleap.Bridge.REP16Nested
import Std.Data.HashMap

/-!
The tests for nested products, counted, and a bounded search for counterexamples to `tight_iff`
(doc/TASK-LEAN-PARALLEL-501.md, REP16; results in doc/reports/REPORT-REP16.md). By hand, after `lake build`, from the
repository's root:

    lake env lean --run scripts/rep16/enumerate.lean
    lake env lean --run scripts/rep16/enumerate.lean 7

**Counts.** For some types: the sequences of positions without repetitions, those that `pair_tests_iff` keeps, and the
tight ones. The first two are formulas. The tight ones are listed by a search that stops at the first constructor that
can be deleted. Up to seven positions the list is compared with the filter `tightSeqs`, which the theorems use.

**Search.** All closed programs for a bit beside a pair of bits up to `bound` nodes, from both literals,
`false <|> true` at place 1, names of bits, `let x := bit; _`, `if`, pairs, and `_ <|> _` at place 1 between pairs of both
types. A node is a literal, a name, a coin or a form. For each program its **tree** in every test is computed by the
evaluator `srun`: which place is asked for next, and what each alternative leads to, down to the results. Two trees are
equal exactly if all runs have the same outcome. Then:

* two programs with equal trees in the 23 tight tests must have equal trees in all 325. A difference would be a
  counterexample. The search uses no theorem;
* for each tight test with the inner constructor `C`, the first program in the order for which an earlier one agrees when
  `C` is left out of the test and differs in the test. So the larger of the two programs is as small as possible. These
  are the deletions that fail.
-/

open Cleap.Trace Cleap.Trace.Seen Cleap.Trace.Obs

namespace Cleap.Rep16.Enumerate

abbrev Bit : Ty := .bit
abbrev Bits : Ty := .pair .bit .bit
abbrev Three : Ty := .pair .bit Bits

/-! ## Counts -/

/-- All tight sequences, the empty one included. `h` is what has been demanded, and `last` the end of it. -/
def tightList {a : Ty} (ps : List (Pos a)) : (fuel : Nat) → (h : List (Pos a)) → (last : Option (Pos a)) → List (List (Pos a))
  | 0, _, _ => [[]]
  | f + 1, h, last => [] :: ps.flatMap fun p =>
    if h.contains p || h.any p.over || last.any (·.over p) then []
    else (tightList ps f (p :: h) (some p)).map (p :: ·)

/-- The number of nonempty sequences without repetitions of `n` things. -/
def sequences (n : Nat) : Nat := (List.range n).foldr (fun k s => (n - k) * (s + 1)) 0

/-- A sequence of length `k` from `n` things: `n (1 + (n - 1) (1 + …))`. -/
example : (sequences 3, sequences 5) = (15, 325) := by decide

def count (name : String) (a : Ty) : IO Bool := do
  let n := (Pos.all a).length
  let tight := ((tightList (Pos.all a) n [] none).filter (!·.isEmpty))
  let kept := if n = 1 then 1 else 1 + sequences (n - 1)
  let same := n > 7 || tight == tightSeqs a
  IO.println s!"{name}: {n} positions, {sequences n} sequences, {kept} without the outer constructor, {tight.length} tight{if n ≤ 7 then if same then ", the same list as tightSeqs" else ", NOT tightSeqs" else ""}"
  return same

/-! ## The programs, by size -/

/-- The context with `n` shared bits, and its names. -/
def ctx : Nat → Ctx
  | 0 => []
  | n + 1 => .shared .bit :: ctx n
def names : (n : Nat) → List (Var (ctx n) (.shared .bit))
  | 0 => []
  | n + 1 => .here :: (names n).map .there

def coin {Γ : Ctx} : STm Γ Bit := .choice 1 (.lit false) (.lit true)

/-- The ways to split `n` nodes in two parts, neither empty. -/
def parts (n : Nat) : List (Nat × Nat) := (List.range n).filterMap fun i => if i = 0 then none else some (i, n - i)

/-- Bits of exactly `size` nodes. The fuel is the size. -/
def bitsOf : (fuel : Nat) → (n size : Nat) → List (STm (ctx n) Bit)
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | _ + 1, n, 1 => [.lit false, .lit true, coin] ++ (names n).map .var
  | f + 1, n, size + 2 =>
    ((parts (size + 1)).flatMap fun (i, j) =>
      (bitsOf f n i).flatMap fun e => (bitsOf f (n + 1) j).map fun t => .letS e t) ++
    (parts (size + 1)).flatMap fun (i, r) => (parts r).flatMap fun (j, k) =>
      (bitsOf f n i).flatMap fun c => (bitsOf f n j).flatMap fun a => (bitsOf f n k).map fun b => .ite c a b

/-- Pairs of exactly `size` nodes with a bit in front, when `rest` lists the second fields. -/
def pairsOf {a : Ty} (rest : (n size : Nat) → List (STm (ctx n) a)) :
    (fuel : Nat) → (n size : Nat) → List (STm (ctx n) (.pair .bit a))
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | f + 1, n, size + 1 =>
    ((parts size).flatMap fun (i, j) => (bitsOf size n i).flatMap fun a => (rest n j).map fun b => .pair a b) ++
    ((parts size).flatMap fun (i, j) =>
      (bitsOf size n i).flatMap fun e => (pairsOf rest f (n + 1) j).map fun t => .letS e t) ++
    ((parts size).flatMap fun (i, j) =>
      (pairsOf rest f n i).flatMap fun a => (pairsOf rest f n j).map fun b => .choice 1 a b) ++
    (parts size).flatMap fun (i, r) => (parts r).flatMap fun (j, k) =>
      (bitsOf size n i).flatMap fun c => (pairsOf rest f n j).flatMap fun a => (pairsOf rest f n k).map fun b => .ite c a b

def upTo (bound : Nat) : List (Nat × STm [] Three) := (List.range (bound + 1)).flatMap fun size =>
  (pairsOf (pairsOf (fun n size => bitsOf size n size) bound) size 0 size).map (size, ·)

/-! ## Trees -/

def text : (a : Ty) → Val a → String
  | .bit, (b : Bool) => if b then "1" else "0"
  | .pair a b, (v, w) => text a v ++ text b w

/-- All runs of a program, as text. A run asks for no more than `fuel` alternatives. -/
def tree {a : Ty} (e : STm [] a) : (fuel : Nat) → List Bool → String
  | 0, _ => "too deep"
  | fuel + 1, ks => match srun e ks with
    | .ok v _ => text a v
    | .need i => s!"{i}({tree e fuel (ks ++ [false])},{tree e fuel (ks ++ [true])})"
    | .stuck => "stuck"

def treeOf (e : STm [] Three) : List (Pos Three) → String
  | [] => ""
  | l :: ls => tree (.letS e (stup l ls)) 12 []

/-! ## The search -/

def letter : Pos Three → String
  | .con => "O"
  | .fst _ => "B"
  | .snd .con => "C"
  | .snd (.fst _) => "X"
  | .snd (.snd _) => "Y"
def name (g : List (Pos Three)) : String := String.join (g.map letter)

def varIx : {Γ : Ctx} → {b : Bind} → Var Γ b → Nat
  | _, _, .here => 0
  | _, _, .there x => varIx x + 1

/-- A program as text; a name is its number, counted from the innermost `let`. All coins are at the place 1. -/
def write : {Γ : Ctx} → {a : Ty} → STm Γ a → String
  | _, _, .lit b => if b then "true" else "false"
  | _, _, .choice _ (.lit _) (.lit _) => "coin"
  | _, _, .choice _ a b => s!"({write a} <|> {write b})"
  | _, _, .ite c a b => s!"(if {write c} then {write b} else {write a})"
  | _, _, .pair a b => s!"({write a}, {write b})"
  | _, _, .fst e => s!"{write e}.1"
  | _, _, .snd e => s!"{write e}.2"
  | _, _, .seen e => s!"seen {write e}"
  | _, _, .var x => s!"#{varIx x}"
  | _, _, .call x => s!"run #{varIx x}"
  | _, _, .letS e t => s!"let {write e}; {write t}"
  | _, _, .letN e t => s!"let code {write e}; {write t}"

def search (bound : Nat) : IO Bool := do
  let programs := upTo bound
  let all := (seqs (Pos.all Three) 5).tail
  let tight := tightSeqs Three
  let other := all.filter fun g => !tight.contains g
  let c : Pos Three := .snd .con
  let failed := (tight.filter fun g => g.contains c && g.length > 1).map fun g => (g, g.filter (· != c))
  let mut classes : Std.HashMap String (STm [] Three × String) := {}
  let mut first : Std.HashMap (Nat × String) (String × Nat × STm [] Three) := {}
  let mut found : Array (Option String) := Array.replicate failed.length none
  let mut joined := 0
  let mut wrong := 0
  for (size, e) in programs do
    let k := " ".intercalate (tight.map (treeOf e))
    let rest := toString (hash (other.map (treeOf e)))
    match classes[k]? with
    | none => classes := classes.insert k (e, rest)
    | some (e', rest') =>
      joined := joined + 1
      if rest != rest' then
        wrong := wrong + 1
        IO.println s!"COUNTEREXAMPLE: {write e'}   and   {write e}"
    for (g, g') in failed, i in [0:failed.length] do
      if found[i]!.isNone then
        let t := treeOf e g
        match first[(i, treeOf e g')]? with
        | none => first := first.insert (i, treeOf e g') (t, size, e)
        | some (t', size', e') =>
          if t != t' then found := found.set! i (some s!"{size'} and {size} nodes: {write e'}   and   {write e}")
  IO.println s!"{programs.length} programs up to {bound} nodes, {classes.size} classes under {tight.length} tests"
  IO.println s!"  {joined} comparisons in the other {other.length} tests, {wrong} counterexamples"
  for (g, g') in failed, i in [0:failed.length] do
    IO.println s!"  {name g} differs and {name g'} doesn't: {found[i]!.getD "none"}"
  return wrong = 0

end Cleap.Rep16.Enumerate

open Cleap.Rep16.Enumerate in
def main (args : List String) : IO UInt32 := do
  let bound := (args[0]?.bind String.toNat?).getD 9
  let types : List (String × Ty) := [("bit", .bit), ("bit × bit", Bits), ("bit × (bit × bit)", Three),
    ("(bit × bit) × (bit × bit)", .pair Bits Bits), ("bit × (bit × (bit × bit))", .pair .bit Three),
    ("(bit × bit) × (bit × (bit × bit))", .pair Bits Three),
    ("bit × (bit × (bit × (bit × bit)))", .pair .bit (.pair .bit Three))]
  let counted ← types.mapM fun (name, a) => count name a
  let found ← search bound
  return if counted.all id && found then 0 else 1
