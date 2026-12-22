import Cleap.Bridge.V20Tests
import Cleap.Bridge.V22CallRead
import Cleap.Bridge.V22Fixtures
import Cleap.Bridge.V22Lams
import Cleap.Bridge.V22Twin
import Cleap.Tests.Boundaries

/-!
# Cleap.Bridge.V22Tests: the tests of step V22 (T1–T4)

doc/TASK-V22.md.

* **T1**: the identities of the functions that calls return.
* **T2**: `List.zipWith` on empty and failing lists, by the order of inspection the matcher has, and
  a choice in both lists.
* **T3**: the levels of `Cleap.Bridge.V22Twin` through the reader, the validator and the comparison.
* **T4**: a change of the table of operations that keeps the occurrences.
* **T5** is the census, in `Audit/pins/records`.
-/

namespace Cleap.Bridge.V22Tests

open Lean Meta Elab Command Term
open Cleap.Bridge.V22Zip
open Cleap.Meta.PairGen (Verdict validateBody findRecord recordOfRun)
open Cleap.Tests

/-! ## Axioms (acceptance criterion 2) -/

/-- info: 'Cleap.Bridge.V22Calls.eval_forward' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V22Calls.eval_forward

/-- info: 'Cleap.Bridge.V22Calls.one_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V22Calls.one_origin

/-- info: 'Cleap.Bridge.V22Calls.inst_two_calls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V22Calls.inst_two_calls

/--
info: 'Cleap.Bridge.V22Zip.Executed.disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms V22Zip.Executed.disjoint

/-- info: 'Cleap.Bridge.V22Zip.zip_adequate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V22Zip.zip_adequate

/-- info: 'Cleap.Bridge.V22Zip.zipObl_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V22Zip.zipObl_of

/-- info: 'Cleap.Bridge.V22Twin.swapped_not_zipWith' does not depend on any axioms -/
#guard_msgs in
#print axioms V22Twin.swapped_not_zipWith

/-- info: 'Cleap.Bridge.V22Twin.sharedRec_obl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms V22Twin.sharedRec_obl

/-- info: 'Cleap.Bridge.V22Twin.twoRecs_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms V22Twin.twoRecs_fails

/-! ## T1: a returned function is identified by its call -/

-- Two calls of `pass`, given one function: one identity, the argument's, though the calls differ.
/--
info: [1]: made at [0] of `oneArgument.L`, arrow 0
[2]: made at [0] of `oneArgument.L`, arrow 0
-/
#guard_msgs in
#call_identities Cleap.Bridge.V22Lams.oneArgument.L

-- Given two functions: two identities. The validator's name for both is `pass.L`.
/--
info: [2]: made at [0] of `twoArguments.L`, arrow 0
[3]: made at [1, 0] of `twoArguments.L`, arrow 0
-/
#guard_msgs in
#call_identities Cleap.Bridge.V22Lams.twoArguments.L

-- One call's result used twice is one function; two calls whose callee makes a closure give two. The
-- closures are written at one place, and told apart by the call.
/--
info: [1]: made at [1] of `keep.L`, called at [0], arrow 0
[2]: made at [1] of `keep.L`, called at [0], arrow 0
-/
#guard_msgs in
#call_identities Cleap.Bridge.V22Lams.oneResult.L

/--
info: [1]: made at [1] of `keep.L`, called at [2], arrow 0
[3]: made at [1] of `keep.L`, called at [3], arrow 0
-/
#guard_msgs in
#call_identities Cleap.Bridge.V22Lams.twoClosures.L

-- An under-applied call is one function, with its argument captured, whichever call returns it.
/--
info: [0]: made at [0] of `prefixed.L`, arrow 0
[1]: made at [0] of `prefixed.L`, arrow 0
-/
#guard_msgs in
#call_identities Cleap.Bridge.V22Lams.prefixed.L

-- Through a chain of calls, given the unit's own function and its parameter.
/--
info: [1]: made at [0] of `chained.L`, arrow 0
[2]: argument 2, arrow 0
-/
#guard_msgs in
#call_identities Cleap.Bridge.V22Lams.chained.L

-- `forward h .zero`: the first arrow is consumed once, by the call, and the second twice.
/--
info: [0]: made at [0, 1] of `sharedForward.L`, arrow 0
[1]: made at [0, 1] of `sharedForward.L`, arrow 1
[2]: made at [0, 1] of `sharedForward.L`, arrow 1
-/
#guard_msgs in
#call_identities Cleap.Tests.Boundaries.sharedForward.L

/--
info: [0]: made at [2, 1] of `separateForward.L`, arrow 0
[1]: made at [2, 1] of `separateForward.L`, arrow 1
[2]: made at [3, 1] of `separateForward.L`, arrow 0
[3]: made at [3, 1] of `separateForward.L`, arrow 1
-/
#guard_msgs in
#call_identities Cleap.Tests.Boundaries.separateForward.L

-- What the identities mean for the answers: a choice inside a closure made by a call is drawn once
-- for the call.
#guard answersAre (V22Lams.oneResult.L 4 [] (.succ .zero)) [(n 1, n 1), (n 0, n 0)]
#guard answersAre (V22Lams.twoClosures.L 4 [] (.succ .zero))
  [(n 1, n 1), (n 1, n 0), (n 0, n 1), (n 0, n 0)]

-- H2 on a value of two arrows whose body allocates at its last, and one that allocates at its first:
-- the two calls instantiate by their own argument. The name `pass.L` would give them one summary.
open Cleap.Bridge.V22Calls in
/-- The summaries of two functions, written at two places. -/
def sums : V22Calls.Origin → V20Arrows.ArrowSum
  | .made _ _ [0] => [[], [⟨[0], [0], .alloc⟩]]
  | .made _ _ _ => [[⟨[0], [7], .alloc⟩], []]
  | .input _ => []

open Cleap.Bridge.V22Calls in
/-- Two calls of `pass`, at places `[2]` and `[3]`, given the functions made at `[0]` and `[1]`. -/
def twoCalls : Prog :=
  [("u", ⟨[⟨[2], "pass", [some ⟨.made [0], 0⟩]⟩, ⟨[3], "pass", [some ⟨.made [1], 0⟩]⟩], none⟩),
   ("pass", ⟨[], some ⟨.param 0, 0⟩⟩)]

open Cleap.Bridge.V22Calls in
/-- What a site at `[9]`, handed to arrow `j` of the call at `p`, becomes. -/
def instAt (p : Place) (j : Nat) : Except String (List (List Nat × String)) :=
  match eval twoCalls 4 [] "u" [] ⟨.ret p, 0⟩ with
  | none => .error "unknown"
  | some v => V20Tests.shape (instVal sums "f" v j ⟨[0], [9], .alloc⟩)

/--
info: [Except.ok [([9], "resolved `f`")],
 Except.ok [([9], "resolved `f`"), ([0, 9], "allocation")],
 Except.ok [([9], "resolved `f`"), ([7, 9], "allocation")],
 Except.ok [([9], "resolved `f`")]]
-/
#guard_msgs in
#eval return [instAt [2] 0, instAt [2] 1, instAt [3] 0, instAt [3] 1]

/-! ## T2: the order of inspection (W3) -/

section Inspection

open KicsLean (Supply NonDet)

variable {α β γ : Type} [NonDet α] [NonDet β] [NonDet γ]

-- An empty first list: the second isn't inspected, so one that fails is no failure.
example (n : Nat) (s : Supply) (f : HeadFn α β γ) (y : _root_.List.L β) :
    List.zipWith.L n s f .nil y = .nil :=
  zip_nil List.zipWith.nestedObl.levels.1 List.zipWith.nestedObl.levels.2 n s f y

-- A first list that isn't empty: the second is inspected, so an empty one gives the empty list,
-- whatever the head's function does, and one that fails is a failure.
example (n : Nat) (s : Supply) (f : HeadFn α β γ) (h : α) (t : _root_.List.L α) :
    List.zipWith.L n s f (.cons h t) .nil = .nil ∧
      List.zipWith.L n s f (.cons h t) .fail = NonDet.fail :=
  have o := List.zipWith.nestedObl (α := α) (β := β) (γ := γ)
  zip_cons o.levels.1 o.erases o.matcher n s f h t

-- The judgement says the same: with an empty second list no call is executed, the head's included.
example (n : Nat) (s : Supply) (h : α) (t : _root_.List.L α) {π : List Nat} {Q : List (List Nat)}
    {h' : α} {t' : _root_.List.L α} {o : Option (β × _root_.List.L β)} {c : V22Zip.Call}
    {s' : Supply} :
    ¬ Executed List.zipWith.nestedStep n s (.nil : _root_.List.L β) (.cons h t) π Q h' t' o c s' := by
  rintro ⟨π₀, π₁, Q₀, m, s₀, y₀, r, hs, hc, -⟩
  cases r with
  | here => cases hs; cases hc
  | deeper hs' => cases hs'

end Inspection

-- On lists of numbers: the head's function fails, and is applied only where both lists have a head.
/-- A head's function that fails. -/
def failing : HeadFn Cleap.Std.N.L Cleap.Std.N.L Cleap.Std.N.L := fun _ _ _ _ => .fail

#guard answersAre (List.zipWith.L 4 [] failing .nil .fail) [([] : List Cleap.Std.N)]
#guard answersAre (List.zipWith.L 4 [] failing (.cons .zero .nil) .nil) [([] : List Cleap.Std.N)]

-- A choice in both lists. Shared, it is one choice, and the lists have one length: `[0]`, or two
-- elements. Separate, there are four pairs, and two of them have different lengths.
/-- The number of answers, by length. -/
def lengths (t : _root_.List.L Cleap.Std.N.L) : List Nat :=
  ((answers (β := List Cleap.Std.N) 32 t).filterMap (·.map (·.length))).mergeSort

/-- info: [1, 1, 2, 2, 2, 2] -/
#guard_msgs in
#eval lengths (V22Lams.zipShared.L 6 [])

/-- info: [1, 1, 1, 1, 1, 1, 2, 2, 2, 2] -/
#guard_msgs in
#eval lengths (V22Lams.zipSeparate.L 6 [])

section Shared

open KicsLean (Supply NonDet ID)

/-- A choice of a list of one element and one of two. -/
def oneChoice (i : ID) : _root_.List.L Cleap.Std.N.L :=
  .choice i [0, 0] fun | 0 => .cons .zero .nil | _ => .cons .zero (.cons .zero .nil)

-- The judgement's paths are the alternatives taken, first list then second. With one choice in both
-- lists it gives the head's two supplies on `[0, 1]` too: alternative `0` of the choice in the first
-- list and `1` of the same choice in the second, a path no search takes.
example (i : ID) (n : Nat) (s : Supply) :
    (∃ Q h t o c, Executed List.zipWith.nestedStep n s (oneChoice i) (oneChoice i) [0, 1] Q h t o c
        (Cleap.Supply.site 0 s)) ∧
      ∃ Q h t o c, Executed List.zipWith.nestedStep n s (oneChoice i) (oneChoice i) [0, 1] Q h t o c
        (Cleap.Supply.site 1 s) :=
  ⟨⟨_, _, _, _, ⟨[0, 0], 0, .arrow 0 0 1⟩, [0], [1], [], n, s, _, .alt .here, .alt .cons,
      by decide, rfl, rfl, rfl⟩,
    ⟨_, _, _, _, ⟨[0, 1], 1, .arrow 1 0 1⟩, [0], [1], [], n, s, _, .alt .here, .alt .cons,
      by decide, rfl, rfl, rfl⟩⟩

end Shared

/-! ## T3: levels with one difference -/

/-- The check on the occurrences of a level, or the refusal's first line. -/
def checked (n : Name) : MetaM String := do
  let u := `Cleap.Bridge.V22Twin ++ n
  try
    let r ← V22Read.readStep (u ++ `G)
    return s!"{n}: once per path: {r.step.linear}"
  catch e =>
    let msg := (← e.toMessageData.toString).replace "Cleap.Bridge.V22Twin." ""
    return s!"{n}: {((msg.splitOn "cannot be read: ").getLast!.splitOn "\n").head!}"

/--
info: swapped: once per path: true
---
info: oneSupply: once per path: false
---
info: arrowAndRec: once per path: false
---
info: twoRecs: once per path: false
---
info: headTwice: once per path: false
---
info: sharedRec: once per path: true
---
info: otherOp: once per path: true
-/
#guard_msgs in
#eval show MetaM Unit from do
  for n in [`swapped, `oneSupply, `arrowAndRec, `twoRecs, `headTwice, `sharedRec, `otherOp] do
    logInfo (← checked n)

/--
info: wholeList: a recursive call that is not the level's, at its fuel and function, on the two tails: `wholeList.G
---
info: nilCall: a call where the second list is empty: `nilCall.G
---
info: heldSupply: a bound value containing a call that is neither a result nor a delayed one: `f
---
info: guardAgain: `guardAgain.G k n s f y
---
info: selectAgain: its matcher `again.L` may run a continuation otherwise than once: `again.G
-/
#guard_msgs in
#eval show MetaM Unit from do
  for n in [`wholeList, `nilCall, `heldSupply, `guardAgain, `selectAgain] do
    logInfo (← checked n)

/--
info: `V22Twin.fuelAgain.L (n + 1) s f x
  y` is `have _r := V22Twin.fuelAgain.G (fun s f y x => V22Twin.fuelAgain.L n s f x y) (n + 1) s f y x;
V22Twin.fuelAgain.G (fun s f y x => V22Twin.fuelAgain.L n s f x y) (n + 1) s f y
  x`, not `V22Twin.fuelAgain.G (fun s f y x => V22Twin.fuelAgain.L n s f x y) (n + 1) s f y x` as written
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo m!"{(← V22Read.fuelFault `Cleap.Bridge.V22Twin.fuelAgain).getD "one call"}"

/-- The validator's verdict on a hand-written level against `List.zipWith`'s record. -/
def againstZip (G : Name) : MetaM Verdict := do
  let .ok (k, rec) ← findRecord ``List.zipWith.G | return .noRecord .noKey
  let .ok r := recordOfRun k.unit rec | return .noRecord .noKey
  validateBody G r rec.consumers

-- **T3**: the exchanged supplies are refused by the validator, against `List.zipWith`'s record; by
-- the kernel, for `List.zipWith`'s data (`V22Twin.swapped_not_zipWith`); and by the comparison, which
-- finds that neither the data nor the theorem consulted is this unit's.
/--
info: refuses (the occurrences of the unit's body do not match its record one to one: record [[0] parameter `f`, [1] function value { base := Cleap.Bridge.Regions.FnBase.param "f", arrow := 1 }, [2] the level], body [[1] parameter `f`, [0] function value { base := Cleap.Bridge.Regions.FnBase.param "f", arrow := 1 }, [2] the level])
-/
#guard_msgs in
#eval show MetaM Unit from do
  logInfo (V18Tests.verdictLine (← againstZip ``V22Twin.swapped.G))

/--
info: Cleap.Bridge.V22Twin.swapped.G: the validator refuses; production refuses (G3)
---
info: Cleap.Bridge.V22Twin.twoRecs.G: the validator refuses; production refuses (G3)
---
info: Cleap.Bridge.V22Twin.sharedRec.G: the validator accepts; production refuses (G3); no obligation: its occurrences are not the class's; production's verdict stands
---
info: Cleap.Bridge.V22Twin.swapped.G: the validator accepts; production refuses (G3); no obligation: `Cleap.Bridge.V22Twin.swapped.nestedStep` is not the occurrences of `Cleap.Bridge.V22Twin.swapped.G`; production's verdict stands
-/
#guard_msgs in
#eval show TermElabM Unit from do
  for G in [``V22Twin.swapped.G, ``V22Twin.twoRecs.G, ``V22Twin.sharedRec.G] do
    logInfo (← V22Class.compareWith G (← againstZip G) ``List.zipWith.nestedObl)
  logInfo (← V22Class.compareWith ``V22Twin.swapped.G .accept ``List.zipWith.nestedObl)

-- `List.zipWith` itself; consulting a theorem of another type; and a unit that isn't of the class.
/--
info: List.zipWith.G: the validator accepts; production refuses (G3); the obligation of G3 proved on its occurrences before inlining (H1 of step V22: `List.zipWith.nestedObl`), so this refusal isn't needed for this unit; production's verdict stands
---
info: List.zipWith.G: the validator accepts; production refuses (G3); no obligation: `List.zipWith.M1.listCase` has another type than this unit's; production's verdict stands
-/
#guard_msgs in
#eval show TermElabM Unit from do
  logInfo (← V22Class.compareWith ``List.zipWith.G .accept ``List.zipWith.nestedObl)
  logInfo (← V22Class.compareWith ``List.zipWith.G .accept ``List.zipWith.M1.listCase)

/--
info: List.zipWith.G: the validator accepts; production refuses (G3); the obligation of G3 proved on its occurrences before inlining (H1 of step V22: `List.zipWith.nestedObl`), so this refusal isn't needed for this unit; production's verdict stands
-/
#guard_msgs in
#nested_compare List.zipWith.G

/--
info: List.filter.G: the validator accepts; production refuses (G3); no obligation: its occurrences are not the class's; production's verdict stands
-/
#guard_msgs in
#nested_compare List.filter.G

/-! ## T4: another table of operations, the same occurrences -/

/-- The comparison on `otherOp`, whose occurrences are `List.zipWith`'s, with its obligation generated
from its own reading after `change`. Nothing is kept. -/
def withOps (change : Expr → MetaM Expr) : TermElabM String := withoutModifyingEnv do
  -- the kernel's answer is awaited, not reported later
  withOptions (Lean.Elab.async.set · false) do
  let u := `Cleap.Bridge.V22Twin.otherOp
  let .ok rd ← V22Class.readUnit u | return "not in the class"
  try V22Class.emitObl u { rd with opsCons := ← change rd.opsCons }
  catch _ => return "the kernel refuses the erasure"
  V22Class.compareWith (u ++ `G) .accept (V22Class.oblName u)

-- As read; another table with the same meaning, which the comparison reports and doesn't refuse;
-- and `List.zipWith`'s table, with which the data doesn't mean the unit.
/--
info: Cleap.Bridge.V22Twin.otherOp.G: the validator accepts; production refuses (G3); the obligation of G3 proved on its occurrences before inlining (H1 of step V22: `Cleap.Bridge.V22Twin.otherOp.nestedObl`), so this refusal isn't needed for this unit; production's verdict stands
---
info: Cleap.Bridge.V22Twin.otherOp.G: the validator accepts; production refuses (G3); the obligation of G3 proved on its occurrences before inlining (H1 of step V22: `Cleap.Bridge.V22Twin.otherOp.nestedObl`), so this refusal isn't needed for this unit; its operations are not the ones read now; production's verdict stands
---
info: the kernel refuses the erasure
-/
#guard_msgs in
#eval show TermElabM Unit from do
  logInfo (← withOps pure)
  logInfo (← withOps fun e => do
    let ty ← inferType e
    return mkApp2 (mkConst ``id [2]) ty e)
  logInfo (← withOps fun _ => do
    let some (.defnInfo ci) := (← getEnv).find? ``List.zipWith.nestedOpsCons | throwError "none"
    return ci.value)

end Cleap.Bridge.V22Tests
