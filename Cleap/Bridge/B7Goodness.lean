import Cleap.Bridge.B7Names
import Cleap.Bridge.PairIterates

/-!
# Cleap.Bridge.B7Goodness: goodness on the split interface (step B7, B7.4)

doc/TASK-B7.md Y4, H5, O9. `KicsLean.Capability.GoodAtEveryFuel` and every generated `q.good` are
stated at `Simulates.Good []`, the goodness of the claim theorems. For each flat type a stated lemma
bridges to the untyped goodness `Completes.Good` that the search theorems of step 2c assume:

* **H5** the reference numbers and bits (`KicsLean.N.L.good_untyped`, `KicsLean.Bool.L.good_untyped`,
  in `KicsLean.Capability`), the lifted numbers and bits (`N.L.good_untyped`, `Bool.L.good_untyped`)
  and a generated flat type of a test (`Cleap.Bridge.Bit.L.good_untyped`), each emitted by the
  connection (`Cleap.Meta.Connect`) through its reference's;
* **O9** no claim statement and no claim proof of a generated query names the untyped goodness; the
  only places it appears are the bridges and the search theorems that assume it.
-/

open Lean Elab Command Meta
open Cleap.Std (N)

namespace Cleap.Bridge.B7Goodness

/-! ## H5: the bridges -/

example (t : KicsLean.N.L) : KicsLean.Simulates.Good [] t ↔ KicsLean.Completes.Good t :=
  KicsLean.N.L.good_untyped t
example (t : KicsLean.Bool.L) : KicsLean.Simulates.Good [] t ↔ KicsLean.Completes.Good t :=
  KicsLean.Bool.L.good_untyped t
example (t : N.L) : KicsLean.Simulates.Good [] t ↔ KicsLean.Completes.Good t := N.L.good_untyped t
example (t : Bool.L) : KicsLean.Simulates.Good [] t ↔ KicsLean.Completes.Good t :=
  Bool.L.good_untyped t
example (t : Cleap.Bridge.Bit.L) : KicsLean.Simulates.Good [] t ↔ KicsLean.Completes.Good t :=
  Cleap.Bridge.Bit.L.good_untyped t

/-- info: 'KicsLean.N.L.good_untyped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.N.L.good_untyped
/-- info: 'KicsLean.Bool.L.good_untyped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.Bool.L.good_untyped
/-- info: 'Cleap.Std.N.L.good_untyped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.N.L.good_untyped
/-- info: 'Cleap.Bridge.Bit.L.good_untyped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.Bit.L.good_untyped

/-- The generated goodness of a query is stated at the split interface. -/
example : KicsLean.Capability.GoodAtEveryFuel Cleap.Bridge.B7Base.b7q.L =
    ∀ n, KicsLean.Simulates.Good [] (Cleap.Bridge.B7Base.b7q.L n KicsLean.Supply.root) := rfl

/-! ## O9: no claim names the untyped goodness -/

/-- `#no_untyped_goodness d₁ d₂ …`: none of the declarations mentions `KicsLean.Completes.Good`, in
its statement or in its proof. -/
elab "#no_untyped_goodness " ds:ident* : command => do
  let mut bad : Array Name := #[]
  for d in ds do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
    let ci ← getConstInfo n
    let uses := ci.type.getUsedConstants ++ ((Cleap.Meta.valueOrProof? ci).map (·.getUsedConstants)).getD #[]
    if uses.contains ``KicsLean.Completes.Good then bad := bad.push n
  if bad.isEmpty then logInfo m!"no claim names the untyped goodness ({ds.size} declarations)"
  else logError m!"the untyped goodness is named by {bad}"

/-- info: no claim names the untyped goodness (13 declarations) -/
#guard_msgs in
#no_untyped_goodness Cleap.Bridge.B7Base.b7q.certified Cleap.Bridge.B7Base.b7q.sound
  Cleap.Bridge.B7Base.b7q.covered_at.Cleap.Bridge.B7FastA.fast
  Cleap.Bridge.B7Base.b7q.correct_at.Cleap.Bridge.B7FastA.fast
  Cleap.Bridge.LetFuelCall.call5.certified Cleap.Bridge.LetFuelCall.call5.sound
  Cleap.Bridge.LetFuelCall.call5.covered Cleap.Bridge.LetFuelCall.call5.correct
  Cleap.Bridge.B6Tests.b6n.covered_at.Cleap.Bridge.ClaimsTests.unknownSched
  Cleap.Bridge.B6Tests.b6n.noAtom
  Cleap.Bridge.PairRoute.covered_of_pairing_at Cleap.Bridge.PairRoute.covered_of_pairing_noAtom
  Cleap.Bridge.Certified.of_good_typed

-- The statement of a generated goodness doesn't either; its proof reaches the untyped goodness
-- only through the stated bridge.
/-- info: no claim names the untyped goodness (2 declarations) -/
#guard_msgs in
#no_untyped_goodness Cleap.Bridge.B7Base.b7q.R Cleap.Bridge.PairTypingTests.linkedFree.R

-- The instrument is not vacuous: the search theorem that assumes the untyped goodness is named.
/-- error: the untyped goodness is named by [KicsLean.Capability.exact_of] -/
#guard_msgs in
#no_untyped_goodness KicsLean.Capability.exact_of

end Cleap.Bridge.B7Goodness
