import Cleap.Bridge.B7Names

/-!
# Cleap.Bridge.B7Owners: ownership where a query selects its runtime instances (step B7, B7.6)

doc/TASK-B7.md Y7, O7. `#logic_instances q` runs the check that generation and registration of a
claim run (`Cleap.Meta.checkSelectedInstances`): it records the declarations the six claim
instances of `q`'s result type are built from, checks that the bound proof `q.bbranching` is about
the probe the search uses, and that an owned lift's instances are its owner's.

* `b7q` passes (the generated query of `Cleap.Bridge.B7Base`).
* **O7** `b7fake` has `b7q`'s program and a bound proof stated for another probe, a `BranchTerm`
  instance declared here with the same fields: refused.
* An instance of the owned bits declared here is a local experiment until a claim selects it:
  `b7bits` selects it and is refused, naming the owner.

The import check (O8) is `scripts/check-owner-imports.sh`.
-/

open Cleap.Std (N)

namespace Cleap.Bridge.B7Owners

/--
info: Cleap.Bridge.B7Base.b7q: the claim instances select 56 declarations; the bound proof's probe is the search's; no owned lift outside its owner
-/
#guard_msgs in
#logic_instances Cleap.Bridge.B7Base.b7q

/-! ## O7: a bound proof about another probe -/

/-- The program of `b7q`, under another name. -/
def b7fake.L : Nat → KicsLean.Supply → N.L := Cleap.Bridge.B7Base.b7q.L

/-- Another `BranchTerm` declaration for the numbers, with the same fields. -/
@[instance_reducible] def otherTerm : KicsLean.BranchTerm N.L N := { (inferInstance : KicsLean.BranchTerm N.L N) with }

/-- A bound proved for the other probe. -/
theorem b7fake.bbranching : ∀ n, @KicsLean.BBranching N.L N _ _ _ _ _ otherTerm
    Cleap.Bridge.B7Base.b7q.ctx (b7fake.L n KicsLean.Supply.root) 2 :=
  Cleap.Bridge.B7Base.b7q.bbranching

/--
error: logic: the bound proof `Cleap.Bridge.B7Owners.b7fake.bbranching` is stated for the probe
  otherTerm
but the search of `Cleap.Bridge.B7Owners.b7fake`'s claims uses the probe
  N.L.instBranchTerm
so the bound is not about the search (Y7 of doc/TASK-B7.md)
-/
#guard_msgs in
#logic_instances b7fake

/-! ## An instance of an owned lift, declared outside its owner -/

/-- A local experiment: the owner's `Simulates` for the bits, redeclared here. Declaring it is
allowed. Local to this module (step E5.2): exported, the owner scan would flag it (J4 of
doc/TASK-E5.md), as a client importing this module could select it. -/
local instance (priority := high) localBits : KicsLean.Simulates Bool.L Bool :=
  { (Bool.L.instSimulates : KicsLean.Simulates Bool.L Bool) with }

/-- A query of the bits. -/
def b7bits.L : Nat → KicsLean.Supply → Bool.L := fun _ _ => Bool.L.true

/--
error: logic: the claims of `Cleap.Bridge.B7Owners.b7bits` select the `KicsLean.Simulates` instance `Cleap.Bridge.B7Owners.localBits` of the owned lift `Bool.L` from this module, outside its owner's modules ([Cleap.Std.Bool]); a local experiment may declare it, a claim may not use it (Y7 of doc/TASK-B7.md)
-/
#guard_msgs in
#logic_instances b7bits

end Cleap.Bridge.B7Owners
