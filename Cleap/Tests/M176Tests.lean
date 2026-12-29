import Cleap.Bridge.M121Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M98Client
import Cleap.Bridge.M159Confirm
import Cleap.Bridge.M176Read

/-!
# Cleap.Tests.M176Tests: evidence read from its syntax, and a derivation without its zeros (step M176)

doc/TASK-LEAN-AFTER-1314.md M176; doc/reports/REPORT-M176.md. `written%` has to give Lean's own term for whatever it reads, and to leave the rest to Lean. `sparse%` has to give the term of the same derivation with its zeros, and to refuse what doesn't fit. Lines and positions are counted from 0.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation Line Rule Src Row)
open Cleap.Bridge.M150Sparse (packed)
open Cleap.Bridge.M176Compact
open Cleap.Bridge.M121Client Cleap.Bridge.M13Client Cleap.Bridge.M98Client
open Lean Meta Elab Command

namespace Cleap.Tests.M176Tests

/-! ## The expansion, by the kernel -/

/-- In any order. A number 0 may be written. No unknowns, and no pairs. -/
example : rowOf 4 [(0, 2), (3, -1)] = .ok [2, 0, 0, -1] := rfl
example : rowOf 4 [(3, -1), (0, 2), (1, 0)] = .ok [2, 0, 0, -1] := rfl
example : rowOf 0 [] = .ok [] := rfl
example : rowOf 3 [] = .ok [0, 0, 0] := rfl
/-- **A position from the width on, and one that is named twice**, also with the same number or with 0. The first flaw from the left is named. -/
example : rowOf 4 [(4, 1)] = .error (.outside 4) := rfl
example : rowOf 0 [(0, 0)] = .error (.outside 0) := rfl
example : rowOf 4 [(1, 2), (0, 1), (1, 2)] = .error (.twice 1) := rfl
example : rowOf 4 [(1, 0), (1, 0), (9, 1)] = .error (.twice 1) := rfl
example : rowOf 4 [(9, 0), (1, 0), (1, 1)] = .error (.outside 9) := rfl
/-- The first line with a flaw. -/
example : derivationOf 2 ⟨[⟨.div 1 (.row 0), [(0, 1)], 1⟩, ⟨.div 1 (.row 0), [(2, 1)], 1⟩, ⟨.div 1 (.row 0), [(0, 1), (0, 1)], 1⟩], .line 0⟩ = .error ⟨1, .outside 2⟩ := rfl

/-- **All rows of at most four pairs** over the positions 0 to 3 and a width of 3, with the numbers -1, 0 and 2: refused just where a position is 3 or comes twice, and otherwise the row has its numbers where they belong. -/
def lists : Nat → List (List (Nat × Int))
  | 0 => [[]]
  | k + 1 => [] :: ([0, 1, 2, 3].flatMap fun i => [-1, 0, 2].map fun c => (i, c)).flatMap fun t => (lists k).map (t :: ·)
def exact (ts : List (Nat × Int)) : Bool :=
  let fits := ts.all (·.1 < 3) && (List.range 3).all fun i => (ts.filter (·.1 == i)).length ≤ 1
  match rowOf 3 ts with
  | .ok cs => fits && cs == (List.range 3).map fun i => ((ts.find? (·.1 == i)).map (·.2)).getD 0
  | .error _ => !fits
/-- info: (22621, true) -/
#guard_msgs in
#eval let all := lists 4; (all.length, all.all exact)

/-! ## `written%`: the same term as Lean's

`#reads w` elaborates `w` by Lean and by `written%`, and compares the terms and what they look like. It says whether the evidence was read, or left to Lean. -/

/-- The term, or the messages. -/
def term (w : Term) : CommandElabM (Except String Expr) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let e? ← liftTermElabM do
    try
      let e ← Term.withoutErrToSorry do
        let e ← Term.elabTermEnsuringType w (mkConst ``Evidence)
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      return Except.ok e
    catch x => return .error (← x.toMessageData.toString)
  set s
  return e?

def compare (w other : Term) : CommandElabM Expr := do
  match ← term w, ← term other with
  | .ok a, .ok b =>
    unless a == b do throwError "another term:\n{a}\n{b}"
    let shown (e : Expr) := liftTermElabM do return (← ppExpr e).pretty
    unless (← shown a) == (← shown b) do throwError "shown in another way:\n{a}\n{b}"
    return a
  | .error a, .error b => throwError (if a == b then m!"both: {a}" else m!"other messages:\n{a}\n{b}")
  | .ok a, .error b => throwError "only by Lean: {a}\n{b}"
  | .error a, .ok b => throwError "not by Lean: {b}\n{a}"

elab "#reads " w:term:max : command => do
  discard <| compare w (← `(written% $w))
  logInfo (if (M176Written.evidence? w).isSome then "read" else "left to Lean")

/-- info: read -/
#guard_msgs in
#reads (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩)
/- A negative multiplier and constant, an unknown, parentheses, other digits, no parts, no lines, and an equation of a value. -/
/-- info: read -/
#guard_msgs in
#reads (.value ⟨[⟨(.sum [((-1), (.unknown 0)), (0x10, .row 1_0)]), ([(-3), 0b1], -12)⟩, ⟨.sum [], ([], 0)⟩], (.line 0)⟩)
/-- info: read -/
#guard_msgs in
#reads (.guards ⟨[], .row 0⟩)

/-- A line with `n` numbers, and a sum with `n` parts. -/
def long (n : Nat) : CommandElabM Term := do
  let numbers ← (Array.range n).mapM fun i => if i % 3 = 0 then `(0) else if i % 3 = 1 then `($(quote i)) else `(-$(quote i))
  let parts ← (Array.range n).mapM fun i => `(($(quote (i + 1)), .row $(quote i)))
  `((.guards ⟨[⟨.sum [$parts,*], ([$numbers,*], 1)⟩], .line 0⟩))
/- **Lean builds a list of more than 32 entries in parts that are bound by `let`**, halves of halves until fewer than 8 are left. The same for the lines. -/
/--
info: [(0, false),
 (1, false),
 (7, false),
 (8, false),
 (31, false),
 (32, false),
 (33, true),
 (56, true),
 (64, true),
 (65, true),
 (91, true)]
-/
#guard_msgs in
run_cmd do
  let all ← [0, 1, 7, 8, 31, 32, 33, 56, 64, 65, 91].mapM fun n => do
    let w ← long n
    unless (M176Written.evidence? w).isSome do throwError "not read"
    let e ← compare w (← `(written% $w))
    return (n, (e.find? (·.isLet)).isSome)
  logInfo m!"{all}"
/-- info: [32, 33, 70] -/
#guard_msgs in
run_cmd do
  for n in [32, 33, 70] do
    let ls ← (Array.range n).mapM fun i => `(⟨.div 2 (.row $(quote i)), ([$(quote i), 0], 1)⟩)
    let w ← `((.guards ⟨[$ls,*], .line 3⟩))
    unless (M176Written.evidence? w).isSome do throwError "not read"
    discard <| compare w (← `(written% $w))
  logInfo m!"{[32, 33, 70]}"

/-- **A number is what Lean makes of it here**, also where an instance gives it another meaning. -/
local instance odd : OfNat Int 7 := ⟨3⟩
/-- info: read -/
#guard_msgs in
#reads (.guards ⟨[⟨.div 7 (.row 7), ([7, -7], 7)⟩], .line 0⟩)
example : (written% (.guards ⟨[⟨.div 7 (.row 7), ([7, -7], 7)⟩], .line 0⟩)) = .guards ⟨[⟨.div 7 (.row 7), ([Int.ofNat 3, -(Int.ofNat 3)], Int.ofNat 3)⟩], .line 0⟩ := rfl

/-- **The instance may be a local variable** (found by the review of PR 1420): also in a list that is bound in parts, and in the short form. -/
example [i : OfNat Int 8] : (written% (.guards ⟨[⟨.div 8 (.row 8), ([8, -8], 8)⟩], .line 0⟩)) = .guards ⟨[⟨.div 8 (.row 8), ([i.1, -i.1], i.1)⟩], .line 0⟩ := rfl
example [i : OfNat Int 8] : (.guards (sparse% 2 ⟨[⟨.div 8 (.row 8), ([(1, 8)], 8)⟩], .line 0⟩)) = Evidence.guards ⟨[⟨.div 8 (.row 8), ([0, i.1], i.1)⟩], .line 0⟩ := rfl
run_cmd do
  let numbers := Array.replicate 40 (← `(8))
  let w ← `((.guards ⟨[⟨.div 8 (.row 8), ([$numbers,*], 8)⟩], .line 0⟩))
  elabCommand (← `(example [OfNat Int 8] : (written% $w) = $w := by with_reducible rfl))
/- **Where Lean can't make a number, its own message is shown**, as without `written%`. -/
section
attribute [-instance] instOfNat Lean.Grind.Semiring.ofNat
/--
error: failed to synthesize instance of type class
  OfNat Int 9
numerals are polymorphic in Lean, but the numeral `9` cannot be used in a context where the expected type is
  Int
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
---
error: failed to synthesize instance of type class
  OfNat Int 1
numerals are polymorphic in Lean, but the numeral `1` cannot be used in a context where the expected type is
  Int
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Evidence := .guards ⟨[⟨.div 9 (.row 9), ([9], 1)⟩], .line 0⟩
/--
error: failed to synthesize instance of type class
  OfNat Int 9
numerals are polymorphic in Lean, but the numeral `9` cannot be used in a context where the expected type is
  Int
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
---
error: failed to synthesize instance of type class
  OfNat Int 1
numerals are polymorphic in Lean, but the numeral `1` cannot be used in a context where the expected type is
  Int
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Evidence := written% (.guards ⟨[⟨.div 9 (.row 9), ([9], 1)⟩], .line 0⟩)
end

/-! ### What is left to Lean

Whatever isn't written out: a number, a row or a derivation bound by `let`, a name, a call, a hole that Lean fills, `-0`, a type ascription, and evidence of the other two kinds. -/

def one : Derivation := ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩
opaque dark : Derivation := one
def say (k : Int) : Row := ([0, 0, 0], k)
/-- info: left to Lean -/
#guard_msgs in
#reads (let z : Int := 0; .guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([z, z, z], 1)⟩], .line 1⟩)
/-- info: left to Lean -/
#guard_msgs in
#reads (let none : List Int := [0, 0, 0]; .guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], (none, 1)⟩], .line 1⟩)
/-- info: left to Lean -/
#guard_msgs in
#reads (.guards one)
/-- info: left to Lean -/
#guard_msgs in
#reads (.guards dark)
/-- info: left to Lean -/
#guard_msgs in
#reads (.guards ⟨[⟨.div 2 (.row 1), say 3⟩], .line 0⟩)
/-- info: left to Lean -/
#guard_msgs in
#reads (.guards ⟨[⟨.div 2 (.row (0 + 1)), ([0], -0)⟩], .line 0⟩)
/-- info: left to Lean -/
#guard_msgs in
#reads (.guards (⟨[⟨.div 2 (.row 1), ([0], 1)⟩], .line 0⟩ : Derivation))
/-- info: left to Lean -/
#guard_msgs in
#reads (.sum [1, 0, 2])
/-- info: left to Lean -/
#guard_msgs in
#reads (.rule (.inl (.freeN 4 [1, 1, 1])))
/- **The messages for what doesn't make sense are Lean's.** -/
/--
error: both: failed to synthesize instance of type class
  Neg Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#reads (.guards ⟨[⟨.div (-2) (.row 1), ([0], 1)⟩], .line 0⟩)
/--
error: both: Unknown constant `Cleap.Bridge.M23Round.Src.rows`

Note: Inferred this name from the expected resulting type of `.rows`:
  Cleap.Bridge.M23Round.Src
-/
#guard_msgs in
#reads (.guards ⟨[⟨.div 2 (.rows 1), ([0], 1)⟩], .line 0⟩)
/- A hole stays one, and the command refuses it. -/
/-- info: left to Lean -/
#guard_msgs in
#reads (.guards ⟨[⟨.div 2 (.row 1), ([0], _)⟩], .line 0⟩)

/-! ## `sparse%`: the same term as with the zeros -/

/-- `#expands s to w`: `s` gives Lean's term for `w`. -/
elab "#expands " s:term:max " to " w:term:max : command => do discard <| compare w s
#expands (.guards (sparse% 3 ⟨[⟨.div 2000 (.row 1), ([(0, 1), (1, 1), (2, -1)], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([], 1)⟩], .line 1⟩))
  to (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩)
/- In any order, a written 0, a negative constant, no lines. -/
#expands (.value (sparse% 4 ⟨[⟨.sum [(-1, .unknown 3)], ([(3, 0), (2, -5), ((0), (4))], -12)⟩], .line 0⟩)) to (.value ⟨[⟨.sum [(-1, .unknown 3)], ([4, 0, -5, 0], -12)⟩], .line 0⟩)
#expands (.guards (sparse% 0 ⟨[], .row 0⟩)) to (.guards ⟨[], .row 0⟩)
/- **Bound by `let`, or behind a name**: it is a term like any other. -/
#expands (let D := sparse% 1 ⟨[⟨.div 2 (.row 1), ([], 1)⟩], .line 0⟩; .guards D) to (let D : Derivation := ⟨[⟨.div 2 (.row 1), ([0], 1)⟩], .line 0⟩; .guards D)
def oneSparse : Derivation := sparse% 3 ⟨[⟨.div 2000 (.row 1), ([(0, 1), (1, 1), (2, -1)], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([], 1)⟩], .line 1⟩
example : oneSparse = one := rfl
example : derivationOf 3 (packed one) = .ok oneSparse := rfl

/- Over 40 unknowns, where Lean binds parts of each row by `let`. -/
run_cmd do
  let numbers (i : Nat) : CommandElabM Term := do
    let cs ← (Array.range 40).mapM fun j => if j = i then `(-1) else if j = 39 then `(5) else `(0)
    `([$cs,*])
  let full ← (Array.range 35).mapM fun i => do `(⟨.div 12 (.row $(quote i)), ($(← numbers i), 4)⟩)
  let short ← (Array.range 35).mapM fun i => `(⟨.div 12 (.row $(quote i)), ([($(quote i), -1), (39, 5)], 4)⟩)
  discard <| compare (← `((.guards ⟨[$full,*], .line 34⟩))) (← `((.guards (sparse% 40 ⟨[$short,*], .line 34⟩))))

/-! ### What is refused, and where

Each error is at the pair or the part that is wrong. -/

/-- The message of `sparse%`, and the text that it is about. -/
elab "#refused " s:term:max : command => do
  let s0 ← get
  let (said, at_) ← liftTermElabM do
    try
      discard <| Term.withoutErrToSorry <| Term.elabTerm s (mkConst ``Derivation)
      throwError "it is accepted"
    catch x => return (← x.toMessageData.toString, x.getRef)
  set s0
  logInfo m!"{at_}: {said}"
/-- info: (3, 2): line 1: there is no unknown 3: the derivation is over 3, counted from 0 -/
#guard_msgs in
#refused (sparse% 3 ⟨[⟨.div 2 (.row 1), ([(0, 1)], 1)⟩, ⟨.div 2 (.row 1), ([(0, 1), (3, 2)], 1)⟩], .line 0⟩)
/-- info: (2, 6): line 0: unknown 2 already has a number in this row -/
#guard_msgs in
#refused (sparse% 3 ⟨[⟨.div 2 (.row 1), ([(2, 1), (0, 5), (2, 6), (0, 7)], 1)⟩], .line 0⟩)
/-- info: (0, 0): line 0: there is no unknown 0: the derivation is over 0, counted from 0 -/
#guard_msgs in
#refused (sparse% 0 ⟨[⟨.div 2 (.row 1), ([(0, 0)], 1)⟩], .line 0⟩)
/-- info: z: the number has to be written out here -/
#guard_msgs in
#refused (let z := 0; sparse% 3 ⟨[⟨.div 2 (.row 1), ([(0, z)], 1)⟩], .line 0⟩)
/-- info: -1: the position has to be written out here -/
#guard_msgs in
#refused (sparse% 3 ⟨[⟨.div 2 (.row 1), ([(-1, 1)], 1)⟩], .line 0⟩)
/-- info: 0: this has to be a pair (position, number) -/
#guard_msgs in
#refused (sparse% 3 ⟨[⟨.div 2 (.row 1), ([0, 1, 0], 1)⟩], .line 0⟩)
/-- info: ⟨.div 2 (.row 1), (say 1)⟩: the line has to be written out here, as ⟨rule, (pairs, constant)⟩ -/
#guard_msgs in
#refused (sparse% 3 ⟨[⟨.div 2 (.row 1), (say 1)⟩], .line 0⟩)
/-- info: one: the derivation has to be written out here, as ⟨[lines], end⟩ -/
#guard_msgs in
#refused (sparse% 3 one)
/-- info: .line (1 + 1): the end has to be written out here -/
#guard_msgs in
#refused (sparse% 3 ⟨[], .line (1 + 1)⟩)
/-- info: .half (.row 1): the rule has to be written out here -/
#guard_msgs in
#refused (sparse% 3 ⟨[⟨.half (.row 1), ([], 1)⟩], .line 0⟩)

/-! ## In the public command

`#same` gives the evidence to the command as it was until step M176A (`#m176_before`), and to `#logic_neg_confirm` as it is written, by `written%` and by `sparse%`: the same words, theorem and axioms. -/

/-- What one command leaves: its messages, the statement with its axioms, and whether a refusal leaves nothing. -/
def left (query : Name) (ans w : Term) (before := false) : CommandElabM (String × Option Expr × List Name × Bool) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let count (env : Environment) : Nat := env.constants.map₂.foldl (fun n _ _ => n + 1) 0
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) do
    elabCommand (← if before then `(#m176_before $ans by $w as $(mkIdent `m176)) else `(#logic_neg_confirm $ans by $w as $(mkIdent `m176)))
  let said := "\n".intercalate (← (← get).messages.toList.mapM fun m => return (← m.data.toString).replace "#m176_before" "#logic_neg_confirm")
  let env ← getEnv
  let name := query ++ `m176
  let out ← match env.find? name with
    | some i => return (said, some i.type, (← liftCoreM (collectAxioms name)).toList.mergeSort (·.toString ≤ ·.toString), true)
    | none => pure (said, none, [], count env == count s.env)
  set s
  return out

elab "#same " q:ident ans:term:max ws:("|" term:max)+ : command => do
  let query ← liftCoreM (realizeGlobalConstNoOverload (mkIdentFrom q (q.getId ++ `negQuery)))
  let ws := ws.raw.map fun w => (⟨w[1]⟩ : Term)
  let s ← get
  let mut all := [← left query.getPrefix ans ws[0]! (before := true)]
  set s
  for w in #[ws[0]!, ← `((written% $(ws[0]!)))] ++ ws.extract 1 ws.size do
    all := all ++ [← left query.getPrefix ans w]
    set s
  let some one := all.head? | return
  unless all.all (· == one) do throwError "not the same:\n{"\n".intercalate (all.map (·.1))}"
  unless one.2.2.2 do throwError "something is left behind"
  logInfo (if one.2.1.isSome then s!"accepted, by {one.2.2.1}" else (one.1.splitOn "\n").head!)

/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩)
  | (.guards (sparse% 3 ⟨[⟨.div 2000 (.row 1), ([(0, 1), (1, 1), (2, -1)], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([], 1)⟩], .line 1⟩))
/- The first line wrong, and the second. -/
/-- info: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1 -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 2)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩)
  | (.guards (sparse% 3 ⟨[⟨.div 2000 (.row 1), ([(0, 1), (1, 1), (2, -1)], 2)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([], 1)⟩], .line 1⟩))
/-- info: #logic_neg_confirm: this evidence is refused: line 1 is the first that doesn't follow: what follows is another row: [0, 0, 0] with the constant 1 -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 4, 0], 1)⟩], .line 1⟩)
  | (.guards (sparse% 3 ⟨[⟨.div 2000 (.row 1), ([(0, 1), (1, 1), (2, -1)], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([(1, 4)], 1)⟩], .line 1⟩))
/- **A width that isn't the request's** makes rows of that width, and the command refuses them as it does today. -/
/-- info: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1 -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1, 0], 1)⟩], .line 0⟩) | (.guards (sparse% 4 ⟨[⟨.div 2000 (.row 1), ([(0, 1), (1, 1), (2, -1)], 1)⟩], .line 0⟩))
/- About one value, with its equation. -/
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
#same oddSame (oddSame.reply (Request.make oddSame.input (.ofNat 2)) runSame)
  | (.value ⟨[⟨.sum [(1, .row 0), (1, .row 3)], ([2, 2, 0], -5)⟩, ⟨.div 2 (.line 0), ([1, 1, 0], -2)⟩, ⟨.sum [(1, .row 1), (1, .row 2)], ([-2, -2, 0], 5)⟩, ⟨.sum [(2, .line 1), (1, .line 2)], ([0, 0, 0], 1)⟩], .line 3⟩)
  | (.value (sparse% 3 ⟨[⟨.sum [(1, .row 0), (1, .row 3)], ([(0, 2), (1, 2)], -5)⟩, ⟨.div 2 (.line 0), ([(0, 1), (1, 1)], -2)⟩, ⟨.sum [(1, .row 1), (1, .row 2)], ([(0, -2), (1, -2)], 5)⟩, ⟨.sum [(2, .line 1), (1, .line 2)], ([], 1)⟩], .line 3⟩))
/- **What isn't written out goes to Lean in the command too**: a number bound by `let`, a name, and evidence that is no evidence, with Lean's message. -/
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (let z : Int := 0; .guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([z, z, z], 1)⟩], .line 1⟩)
/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards one)
/-- info: Application type mismatch: The argument -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, true, -1], 1)⟩], .line 0⟩)
/-- info: #logic_neg_confirm: the evidence isn't fully determined: Evidence.guards -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, _, -1], 1)⟩], .line 0⟩)
/- Where an instance gives the number 7 another meaning, the kernel sees that meaning. -/
/-- info: #logic_neg_confirm: this evidence is refused: line 1 is the first that doesn't follow: what follows is another row: [0, 0, 0] with the constant 1 -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 7)⟩], .line 1⟩)
/- Of the wrong scope; behind an opaque name; and a stopped check, right and wrong. -/
/-- info: #logic_neg_confirm: this evidence is refused: it is about one value, and the request is about every value -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.value ⟨[], .row 0⟩) | (.value (sparse% 3 ⟨[], .row 0⟩))
/-- info: (kernel) declaration type mismatch, '_private.Cleap.Tests.M176Tests.0._proof_179' has type -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards dark)
/-- info: #logic_neg_confirm: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided. -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 500001)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1000000001)⟩], .line 1⟩)
  | (.guards (sparse% 3 ⟨[⟨.div 2000 (.row 1), ([(2, -1), (1, 1), (0, 1)], 500001)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([], 1000000001)⟩], .line 1⟩))
/-- info: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 500001 -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1000000001)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩], .line 0⟩) | (.guards (sparse% 3 ⟨[⟨.div 2000 (.row 1), ([(2, -1), (1, 1), (0, 1)], 1)⟩], .line 0⟩))

/-! ### Notation that a client redefines

Lean's term follows a client's `macro_rules` or `elab_rules` for lists, pairs or brackets. So such evidence is left to Lean. `#read_here w` says whether the reader takes `w` here. -/

elab "#read_here " w:term:max : command => do
  logInfo (if (← liftTermElabM (M176Written.read? w)).isSome then "read" else "left to Lean")

/-- info: read -/
#guard_msgs in
#read_here (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩], .line 0⟩)

section
/- A list of three is written backwards, and accepted. -/
local macro_rules | `([$x, $y, $z]) => `(List.cons $z [$y, $x])

/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([-1, 1, 1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩)
end

section
/- 7 stands for 1 at the end of a pair. -/
local macro_rules | `(($x, 7)) => `(($x, 1))

/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 7)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 7)⟩], .line 1⟩)
end

section
local elab_rules : term | `(⟨$_,*⟩) => throwUnsupportedSyntax

/-- info: left to Lean -/
#guard_msgs in
#read_here (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩], .line 0⟩)
end

section
/- Another meaning of a number may depend on how it is written: here `0x7` is 1, and 7 stays 7. -/
local macro_rules | `(0x7) => `(1)

/-- info: accepted, by [Quot.sound, propext] -/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 0x7)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 0x7)⟩], .line 1⟩)
end

section
local macro_rules | `(-$n:num) => `(Int.negSucc ($n - 1))

/-- info: left to Lean -/
#guard_msgs in
#read_here (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩], .line 0⟩)
end

/-! ## What an editor shows

`#hovers w`: at each place in the evidence `w`, an editor has to show the same for the command as it was and as it is, and find the same definition for a bracket. It counts the places where something other than an empty line is shown, and the different texts. -/

/-- The text for each place, with the part that it is about and, for a bracket, the macro. It is found as Lean's server finds it. -/
def shown (cmd : Syntax) (w : Syntax) : CommandElabM (List (Option (String × Option Syntax.Range × Option Name))) := do
  let s ← get
  modifyInfoState fun i => { i with trees := {}, enabled := true }
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) do elabCommand cmd
  let trees := (← getInfoState).trees.toList
  let said := (← get).messages.hasErrors
  let env ← getEnv
  set s
  if said then throwError "the evidence is refused"
  let some range := w.getRange? | throwError "no range"
  (List.range (range.stop.byteIdx - range.start.byteIdx)).mapM fun i => do
    let place : String.Pos.Raw := ⟨range.start.byteIdx + i⟩
    let some found := trees.findSome? fun t => t.hoverableInfoAtM? (m := Id) place | return none
    let some text ← found.info.fmtHover? found.ctx | return none
    let isMacro := !(macroAttribute.getEntries env found.info.stx.getKind).isEmpty
    return some (toString text.fmt, found.info.range?, if isMacro then (found.info.toElabInfo?.map (·.elaborator)) else none)

elab "#hovers " w:term:max : command => do
  unless (M176Written.evidence? w).isSome do throwError "it is left to Lean"
  let ans ← `((boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes))
  let before ← shown (← `(#m176_before $ans by $w as hovers)) w
  let now ← shown (← `(#logic_neg_confirm $ans by $w as hovers)) w
  for (b, n) in before.zip now, i in [0:before.length] do
    unless b == n do throwError "at {i}: {repr (n.map (·.1))} in place of {repr (b.map (·.1))}; {n.map (·.2.2)}, {b.map (·.2.2)}"
  let texts := before.filterMap (·.map (·.1))
  logInfo m!"{texts.length} places, {texts.eraseDups.length} texts"

/-- info: 127 places, 25 texts -/
#guard_msgs in
#hovers (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩)
/- More brackets, and a list that is bound in parts. -/
/-- info: 563 places, 29 texts -/
#guard_msgs in
#hovers ((.guards ⟨[⟨(.div 2000 ((.row 1))), ([(1), 0x1, (-1)], (1))⟩, ⟨.sum [((2000), (.line 0)), (1, .row 2), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0), (0, .row 0)], ([0, 0, 0], 1)⟩], (.line 1)⟩))

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M176Compact.rowOf_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rowOf_ok
/-- info: 'Cleap.Bridge.M176Compact.derivationOf_packed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms derivationOf_packed
/-- info: 'Cleap.Bridge.M176Compact.derivationOf_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms derivationOf_ok
/-- info: 'Cleap.Bridge.M176Compact.derivationOf_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms derivationOf_error

end Cleap.Tests.M176Tests
