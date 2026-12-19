import Cleap.Bridge.B5Tests

/-!
# Cleap.Bridge.E5Roles: the role table finished (step E5.4, C9)

doc/TASK-E5.md J10. The facts of a supplied view and the raw route's typing proof are read by binder
name (`Cleap.Meta.viewFactFamilies`, `Cleap.Meta.rawRouteFamily`, version 1 of each). Three tests:

* **a renamed role** is refused by name: a head whose binder `eRd` is called `eRead` is not read;
* **an unknown version** is refused by name: there is no version 2 of `LossAt`'s roles;
* **interchanged roles of one type** are not detected by the decoder, and can't be: a binder name is a
  position of the head, so `LossAt t₂ t₁ out w` is read as eSup `t₂`, eRd `t₁`, which is what that
  proposition says. They are detected where the roles also come from elsewhere: a fact is rebuilt
  from the registered laws' `eSup` and `eRd`, and the interchanged statement is not definitionally
  that one unless `t₁ ≡ t₂`, when the interchange is harmless (the same proposition).
-/

namespace Cleap.Bridge.E5Roles

open Lean Meta Cleap.Meta
open Cleap.Source (Tm Val Ty)

/-- A copy of `LossAt` whose second binder is renamed (`eRd ↦ eRead`). -/
def LossAtRenamed {a c : Ty} (eSup : Tm [] c) (eRead : Tm [] a) (out : Val c → Val a) (w : Val a) :
    Prop :=
  Cleap.Bridge.LossAt eSup eRead out w

/-- Two closed terms of one type, and the identity projection. -/
def t1 : Tm [] .nat := .nzero
def t2 : Tm [] .nat := .succ .nzero

/--
error: logic: `Cleap.Bridge.E5Roles.LossAtRenamed` has no binder named `eRd`, a role of the statement interface (version 1, roles eSup, eRd, out, w): the role was renamed or removed, so the statement is not read (Y6 of doc/TASK-B7.md)
-/
#guard_msgs in
run_meta do
  let fam ← familyAt viewFactFamilies `Cleap.Bridge.LossAt 1
  let ty ← mkAppM ``LossAtRenamed #[mkConst ``t1, mkConst ``t2, ← mkAppOptM ``id #[mkConst ``Cleap.Source.Val |>.app (mkConst ``Ty.nat)], ← mkAppM ``Val.ofNat #[mkNatLit 0]]
  discard <| decodeStatement { fam with head := ``LossAtRenamed } ty

/--
error: logic: the family `Cleap.Bridge.LossAt` has no version 2 of its roles (known: [1]); a statement of an unknown version is not read (J10 of doc/TASK-E5.md)
-/
#guard_msgs in
run_meta discard <| familyAt viewFactFamilies `Cleap.Bridge.LossAt 2

/-- info: decoded eSup t2, eRd t1; rebuilt from the laws' roles: equal false; with t1 for both: equal true -/
#guard_msgs in
run_meta do
  let fam ← familyAt viewFactFamilies `Cleap.Bridge.LossAt 1
  let out ← mkAppOptM ``id #[mkConst ``Cleap.Source.Val |>.app (mkConst ``Ty.nat)]
  let w ← mkAppM ``Val.ofNat #[mkNatLit 0]
  -- The registered laws say eSup = t1, eRd = t2; the theorem states them interchanged.
  let swapped ← mkAppM ``Cleap.Bridge.LossAt #[mkConst ``t2, mkConst ``t1, out, w]
  let r ← decodeStatement fam swapped
  let expected ← mkAppM ``Cleap.Bridge.LossAt #[mkConst ``t1, mkConst ``t2, out, r.get! `w]
  let same ← mkAppM ``Cleap.Bridge.LossAt #[mkConst ``t1, mkConst ``t1, out, w]
  let expectedSame ← mkAppM ``Cleap.Bridge.LossAt #[mkConst ``t1, mkConst ``t1, out, w]
  logInfo m!"decoded eSup {r.get! `eSup}, eRd {r.get! `eRd}; rebuilt from the laws' roles: equal {← isDefEq swapped expected}; with t1 for both: equal {← isDefEq same expectedSame}"

/-! The raw route: a source theorem proved by `SourceLevel.of_raw` lists its conservation theorem,
read from the binder `hS` (pinned in the claim records of the queries that use it). -/

/-- info: [hS, h] -/
#guard_msgs in
run_meta logInfo m!"{rawRouteFamily.roles.map (·.name)}"

end Cleap.Bridge.E5Roles
