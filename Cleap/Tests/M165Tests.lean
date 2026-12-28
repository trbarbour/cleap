import Cleap.Bridge.M121Client
import Cleap.Bridge.M121Long
import Cleap.Bridge.M165Limits
import Cleap.Bridge.M98Client

/-!
# Cleap.Tests.M165Tests: the look at the evidence apart from the check, under Lean's ordinary limits (step M165)

doc/TASK-LEAN-AFTER-1258.md M165; doc/reports/REPORT-M165.md. Everything runs under Lean's ordinary limits unless an option says otherwise. The smallest limits themselves are measured in `scripts/m165`, since a few objects more or less move them.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation Line)
open Cleap.Bridge.M121Client Cleap.Bridge.M98Client
open Cleap.Bridge.M121Long (baked)
open Cleap.Bridge.M165Limits (Look counted uncounted)
open Lean Meta Elab Command

namespace Cleap.Tests.M165Tests

/-! ## The user's theorem -/

/-- Step M121's demand in `bakery`, the innermost unknown first. -/
def ten : List Nat := [40, 50, 61, 37, 71, 47, 52, 66, 43, 58]

/--
info: #m165_selected Cleap.Bridge.M121Client.bakery: Cleap.Bridge.M121Client.bakery.selected: there is no result at this input
evidence: Evidence.guards (baked 12 ten 48)
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#m165_selected (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (baked 12 ten 48)) as selected
/--
info: #m165_uncounted Cleap.Bridge.M121Client.bakery: Cleap.Bridge.M121Client.bakery.uncounted: there is no result at this input
evidence: Evidence.guards (baked 12 ten 48)
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#m165_uncounted (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (baked 12 ten 48)) as uncounted
#guard_msgs (drop info) in
#logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (baked 12 ten 48)) as unchanged
/-- **It is the same theorem.** -/
example : type_of% bakery.unchanged := bakery.selected
example : type_of% bakery.unchanged := bakery.uncounted
/-- info: 'Cleap.Bridge.M121Client.bakery.selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bakery.selected
/-- info: 'Cleap.Bridge.M121Client.bakery.uncounted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bakery.uncounted

/-! ## The same words, theorem and axioms -/

/-- What one command leaves: its messages, the statement and the axioms, and whether a refusal leaves the environment as it was. -/
def left (cmd : Name) (query : Name) (stx : Syntax) : CommandElabM (String × Option Expr × List Name × Bool) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let count (env : Environment) : Nat := env.constants.map₂.foldl (fun n _ _ => n + 1) 0
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) do elabCommand stx
  let said := "\n".intercalate (← (← get).messages.toList.mapM fun m => return (← m.data.toString).replace cmd.toString "#")
  let env ← getEnv
  let name := query ++ `m165
  let out ← match env.find? name with
    | some i => return (said, some i.type, (← liftCoreM (collectAxioms name)).toList.mergeSort (·.toString ≤ ·.toString), true)
    | none => pure (said, none, [], count env == count s.env)
  set s
  return out

/-- Gives today's command and three others this evidence. The answer is today's, if all are the same. -/
def same (query : Name) (ans w : Term) : CommandElabM String := do
  let t := mkIdent `m165
  let s ← get
  let mut all := []
  for (cmd, stx) in [(`«#logic_neg_confirm», ← `(#logic_neg_confirm $ans by $w as $t)), (`«#m165_selected», ← `(#m165_selected $ans by $w as $t)),
      (`«#m159_picked», ← `(#m159_picked $ans by $w as $t)), (`«#m165_uncounted», ← `(#m165_uncounted $ans by $w as $t))] do
    all := all ++ [← left cmd query stx]
    set s
  let some one := all.head? | return ""
  for other in all do
    unless one == other do throwError "not the same:\n{one.1}\n{other.1}"
  unless one.2.2.2 do throwError "something is left behind"
  return if one.2.1.isSome then s!"accepted, by {one.2.2.1}" else (one.1.splitOn "\n").head!

/-- `same`, for each piece of evidence. -/
elab "#same " q:ident ans:term:max ws:("|" term)* : command => do
  let query ← liftCoreM (realizeGlobalConstNoOverload (mkIdentFrom q (q.getId ++ `negQuery)))
  logInfo ("\n".intercalate (← (ws.raw.map fun w => (⟨w[1]⟩ : Term)).toList.mapM fun w => same query.getPrefix ans w))

/-- Right evidence for `boxes` where the public number divided by 2,000, upwards, is `c`. -/
def by_ (c : Int) : Derivation := ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩

/-! ### Written in other ways -/

/- As numbers, which is packed; with the zeros and the rows bound by `let`; and with one number of the wrong line hidden in a `let`. -/
/--
info: accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
#: this evidence is refused: line 1 is the first that doesn't follow: what follows is another row: [0, 0, 0] with the constant 1
-/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes)
  | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 1⟩)
  | (let z : Int := 0; .guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([z, z, z], 1)⟩], .line 1⟩)
  | (let none : List Int := [0, 0, 0]; .guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], (none, 1)⟩], .line 1⟩)
  | (let z : Int := 1; .guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([z, 0, 0], 1)⟩], .line 1⟩)

def boxed : Derivation := by_ 1
@[irreducible] def shut : Derivation := by_ 1
opaque dark : Derivation := ⟨[], .row 0⟩

/- **Evidence behind a name.** The kernel unfolds a definition, irreducible or not. It can't unfold an opaque constant, and then every command shows the kernel's error, as today. -/
/--
info: accepted, by [Quot.sound, propext]
accepted, by [Quot.sound, propext]
(kernel) declaration type mismatch, '_private.Cleap.Tests.M165Tests.0._proof_52' has type
-/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 1)) runBoxes) | (.guards boxed) | (.guards shut) | (.guards dark)

/-! ### Limits -/

/- **The public number is counted.** At 2,001 the kernel finishes, at 5,001 it stops: right evidence stays undecided, and a wrong line is named. Written numbers, so that the look packs. -/
/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 2
-/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes)
  | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 2)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2001)⟩], .line 1⟩)
  | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 3)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2001)⟩], .line 1⟩)
/--
info: #: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 3
-/
#guard_msgs in
#same boxes (boxes.replyAny (Request.any (boxes.input 5 5001)) runBoxes)
  | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 3)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 4001)⟩], .line 1⟩)
  | (.guards ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], 4)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 4001)⟩], .line 1⟩)

/-! ## What the look takes -/

/-- The heartbeats of a hundred looks, and what the last one says. -/
def taken (look : Look) (w : Expr) : MetaM (Nat × Bool) := do
  let mut packed ← look w
  let before ← IO.getNumHeartbeats
  for _ in [0:100] do packed ← look w
  return ((← IO.getNumHeartbeats) - before, packed)

/- **`uncounted` says what `counted` says and takes no heartbeats.** Reading the count takes a few, so the bounds are far apart. -/
/--
info: numbers 0: packed true, true; counted takes at least one a look: true; uncounted takes less than one in ten: true
---
info: numbers 1: packed false, false; counted takes at least one a look: true; uncounted takes less than one in ten: true
-/
#guard_msgs in
run_meta do
  for n in [0, 1] do
    let w ← mkListLit (mkConst ``Int) (List.replicate 200 (toExpr (n : Int)))
    let (some_, a) ← taken counted w
    let (none_, b) ← taken uncounted w
    logInfo m!"numbers {n}: packed {a}, {b}; counted takes at least one a look: {decide (100 ≤ some_)}; uncounted takes less than one in ten: {decide (none_ < 10)}"

end Cleap.Tests.M165Tests
