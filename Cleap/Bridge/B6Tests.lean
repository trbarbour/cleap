import Cleap.Bridge.PairGenReg
import Cleap.Bridge.V5Client
import Cleap.Bridge.ClaimsTests
import Cleap.Bridge.PathRun

/-!
# Cleap.Bridge.B6Tests: one interface for claims (step B6)

doc/TASK-B6.md. Both the inspecting command (`#logic_claims`, `Cleap.Meta.Capability`) and the
generating one (`#logic_derive_claims`, `Cleap.Meta.PairGen`) are imported here.

* **O1** inspection changes nothing; **H2** the record's assembled claim and `q.correct` agree;
* **O2–O4** claims that grow, collisions, a failed registration rolled back;
* **O6** a registration replaced after `q.correct`; **O7** both origins; **O8** a schedule without
  evidence; **H3** coverage at a second schedule; **H4** resource growth alone for a program
  without atoms. **O5** is in `Cleap/Bridge/B6View*.lean`, **H1** in `Cleap/Bridge/PathRun.lean`,
  **O9** in the records of `call5` (`Cleap/Bridge/PairGenReg.lean`) and of the client
  (`Cleap/Bridge/V5Client.lean`), **O10** in `Cleap/Bridge/Slot*.lean` and
  `Cleap/Bridge/LawsDiamond.lean`.
-/

open Lean Elab Command Meta Cleap.Meta
open Cleap.Tests (N)
open Cleap.Tests.N

namespace Cleap.Bridge.B6Tests

/-! ## Instruments -/

/-- What an inspection must not change: the declarations of this module and every entry of the
registries (Y2). -/
def fingerprint : CommandElabM (List Name × List (Name × Name) × List (Name × Name) ×
    List (Name × Name) × List (Name × Name)) := do
  let env ← getEnv
  let decls := env.constants.map₂.toList.map (·.1)
  return (decls, capabilityExt.getEntries env, replacedExt.getEntries env,
    regOriginExt.getEntries env, declOriginExt.getEntries env)

/-- `#pure_check cmd`: runs `cmd` and says whether the environment and the registries are as before. -/
elab "#pure_check " c:command : command => do
  let f₀ ← fingerprint
  elabCommand c
  let f₁ ← fingerprint
  logInfo m!"unchanged: {f₀ == f₁}"

/-! ## O1: inspect, inspect, generate, inspect, inspect -/

@[logic] def b6i : N := let x : N := free; N.succ x

/--
info: Cleap.Bridge.B6Tests.b6i.cmpF: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
-/
#guard_msgs in
#pure_check #logic_claims b6i

#guard_msgs in
#pure_check #logic_claims b6i

#guard_msgs in
#logic_pairing b6i

#guard_msgs in
#pure_check #logic_claims b6i

#guard_msgs in
#pure_check #logic_claims b6i

#guard_msgs in
#logic_derive_claims b6i

#guard_msgs in
#pure_check #logic_claims b6i

#guard_msgs in
#pure_check #logic_claims b6i

/-! ## H2: the record's assembled claim and `q.correct` (Y3)

For the four queries of step V5 and the fresh client: the reader's relation the record assembles
from the registered claims, and the generated `q.correct`, have definitionally equal types; the
axioms of each are audited apart. Equality of the proof terms is not the test. -/

/-- The axioms of a list of constants, together. -/
def axiomsOfAll (cs : Array Name) : CoreM (List Name) := do
  let mut out : Array Name := #[]
  for c in cs do
    for a in ← collectAxioms c do
      unless out.contains a do out := out.push a
  return (out.qsort (·.toString < ·.toString)).toList

/--
info: [(Cleap.Bridge.LetFuelCall.call5, true, [propext, Quot.sound], [propext, Quot.sound]),
 (Cleap.Bridge.S5Guard.call6, true, [propext, Quot.sound], [propext, Quot.sound]),
 (Cleap.Bridge.S5Guard.call6U, true, [propext, Quot.sound], [propext, Quot.sound]),
 (Cleap.Tests.S5Evidence.predQ, true, [propext, Quot.sound], [propext, Quot.sound]),
 (Cleap.Bridge.V5Client.sixFree, true, [propext, Quot.sound], [propext, Quot.sound])]
-/
#guard_msgs in
run_meta do
  let mut out : List (Name × Bool × List Name × List Name) := []
  for q in [`Cleap.Bridge.LetFuelCall.call5, `Cleap.Bridge.S5Guard.call6,
      `Cleap.Bridge.S5Guard.call6U, `Cleap.Tests.S5Evidence.predQ, `Cleap.Bridge.V5Client.sixFree] do
    let a ← assembleCorrect q none .reader
    let same ← isDefEq a.type (← getConstInfo (q ++ `correct)).type
    out := out ++ [(q, same, ← axiomsOfAll a.consts, ← axiomsOfAll #[q ++ `correct])]
  logInfo m!"{out}"

/-! ## O2: claims that grow -/

@[logic] def b6s : N := let x : N := free; N.succ x

#guard_msgs in
#logic_pairing_snd b6s

#guard_msgs in
#logic_derive_claims b6s

-- The completeness half later, a second request: coverage and correctness are added; `q.sound`
-- and `q.certified` are the declarations of the first request.
#guard_msgs in
run_cmd do
  let env₀ ← getEnv
  let v (env : Environment) (n : Name) : Option Expr := (env.find? (`Cleap.Bridge.B6Tests.b6s ++ n)).bind (·.value?)
  elabCommand (← `(#logic_pairing_cmpF $(mkIdent `Cleap.Bridge.B6Tests.b6s)))
  elabCommand (← `(#logic_derive_claims $(mkIdent `Cleap.Bridge.B6Tests.b6s)))
  let env₁ ← getEnv
  logInfo m!"sound kept: {v env₀ `sound == v env₁ `sound && (v env₀ `sound).isSome}; certified kept: {v env₀ `certified == v env₁ `certified && (v env₀ `certified).isSome}; covered added: {(v env₀ `covered).isNone && (v env₁ `covered).isSome}; correct added: {(v env₀ `correct).isNone && (v env₁ `correct).isSome}"

-- A third request adds nothing and reuses everything.
#guard_msgs in
#logic_derive_claims b6s

/-! ## O3: a hand theorem holds a claim's name -/

@[logic] def b6h : N := let x : N := free; N.succ x

#guard_msgs in
#logic_pairing b6h

theorem b6h.sound : True := trivial

#guard_msgs in
#logic_derive_claims b6h

-- Nothing was added.
#guard_msgs in
run_meta do
  let env ← getEnv
  logInfo m!"{[`certified, `natOnly, `covered, `correct].map fun n => (n, env.contains (`Cleap.Bridge.B6Tests.b6h ++ n))}"

/-! ## O4: a registration that fails, after an unrelated error -/

@[logic] def b6f : N := let x : N := free; N.succ x

#guard_msgs in
#logic_pairing b6f

/-- A hand registration fills the certification slot, so the generator's registration fails. -/
@[logic_capability b6f certified]
theorem b6f_cert : Cleap.Bridge.Certified b6f.ctx b6f.L :=
  Cleap.Bridge.Certified.of_good_typed b6f.good b6f.typed

#guard_msgs in
run_cmd do
  logError "an unrelated earlier error"
  elabCommand (← `(#logic_derive_claims $(mkIdent `Cleap.Bridge.B6Tests.b6f)))
  let env ← getEnv
  logInfo m!"rolled back: {[`certified, `sound, `natOnly, `covered, `correct].all fun n => !env.contains (`Cleap.Bridge.B6Tests.b6f ++ n)}; slot: {slotFind env (Capability.certified.key `Cleap.Bridge.B6Tests.b6f)}"

/-! ## O6: a registration replaced after `q.correct` -/

@[logic] def b6r : N := let x : N := free; N.succ x

#guard_msgs in
#logic_pairing b6r

#guard_msgs in
#logic_derive_claims b6r

/-- A hand coverage theorem replaces the generated one in its slot. -/
@[logic_capability b6r covered replaces b6r.covered]
theorem b6r_covered' : Cleap.Bridge.Covered b6r.ctx Cleap.Bridge.defaultSchedule (source% b6r)
    Cleap.Bridge.scalarView b6r.L := b6r.covered

-- `q.correct` is about fixed arguments: its statement is unchanged, and it still applies the
-- generated coverage; the record's assembled claim names the new evidence.
#guard_msgs in
run_meta do
  let c ← getConstInfo `Cleap.Bridge.B6Tests.b6r.correct
  let a ← assembleCorrect `Cleap.Bridge.B6Tests.b6r none .reader
  logInfo m!"same type: {← isDefEq c.type a.type}; correct uses: {c.value!.getUsedConstants.filter (·.getPrefix == `Cleap.Bridge.B6Tests.b6r)}; record uses: {a.proof.getUsedConstants.filter fun n => n.getPrefix == `Cleap.Bridge.B6Tests.b6r || n == ``b6r_covered'}"

#guard_msgs in
#logic_record b6r

-- A later request does not reuse a coverage that is no longer the active registration.
#guard_msgs in
#logic_derive_claims b6r

/-! ## O7: both origins -/

@[logic] def b6g : N := let x : N := free; N.succ x

-- A generated proof registered by hand: the lifter's goodness, by an attribute.
attribute [logic_capability b6g good] b6g.good

/-- A small generator: registers a theorem it is given, recording itself as the origin. -/
elab "#b6_register " thm:ident q:ident cap:ident : command => liftTermElabM do
  let t ← realizeGlobalConstNoOverloadWithInfo thm
  let l ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom q (q.getId ++ `L))
  let some c := Capability.ofName? cap.getId.toString | throwError "unknown capability"
  registerCapability t l.getPrefix c none (origin := some (.mkSimple "#b6_register"))

/-- A hand proof, registered by that generator. -/
theorem b6g_cert : Cleap.Bridge.Certified b6g.ctx b6g.L :=
  Cleap.Bridge.Certified.of_good_typed b6g.good b6g.typed

#b6_register b6g_cert b6g certified

#guard_msgs in
#logic_record b6g

/-! ## O8: coverage at a schedule with no evidence registered

`w1q`'s stated schedule `unknownSched` (stages `2 ^ j`, a solver that always answers unknown) has
no evidence registered yet. -/

#guard_msgs in
#logic_claims Cleap.Bridge.ClaimsTests.w1q

/-! ## H3: `call5` at a second schedule, from that schedule's evidence -/

/-- The reference schedule with every stage doubled. -/
def doubledSchedule : KicsLean.ISchedule :=
  ⟨fun j => ⟨2 * (Cleap.Bridge.defaultSchedule.stage j).fuel,
    2 * (Cleap.Bridge.defaultSchedule.stage j).nodes,
    2 * (Cleap.Bridge.defaultSchedule.stage j).credit⟩, Cleap.Bridge.defaultSchedule.solver⟩

@[logic_schedule_fact]
theorem doubledSchedule_resource : Cleap.Bridge.ResourceProgress doubledSchedule := by
  intro n₀ w
  obtain ⟨J, hJ⟩ := Cleap.Bridge.defaultSchedule_resource n₀ w
  exact ⟨J, fun j hj => by
    obtain ⟨h1, h2⟩ := hJ j hj
    exact ⟨Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (by decide)),
      Nat.le_trans h2 (Nat.le_mul_of_pos_left _ (by decide))⟩⟩

@[logic_schedule_fact]
theorem doubledSchedule_leaf : Cleap.Bridge.LeafProgress doubledSchedule := by
  intro A d slice Γ hA hΓ hm
  obtain ⟨J, hJ⟩ := Cleap.Bridge.defaultSchedule_leaf A d slice Γ hA hΓ hm
  refine ⟨J, fun j hj f hf => hJ j hj f (Nat.le_trans ?_ hf)⟩
  simp only [Cleap.Bridge.leafAllowance, doubledSchedule]
  exact Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.le_mul_of_pos_left _ (by decide))) _

#guard_msgs in
#logic_derive_claims Cleap.Bridge.LetFuelCall.call5 at doubledSchedule

/-- Both coverages, side by side; correctness at each. -/
example : Cleap.Bridge.Covered Cleap.Bridge.LetFuelCall.call5.ctx doubledSchedule
    (source% Cleap.Bridge.LetFuelCall.call5) Cleap.Bridge.scalarView Cleap.Bridge.LetFuelCall.call5.L :=
  Cleap.Bridge.LetFuelCall.call5.covered_at_doubledSchedule

example : Cleap.Bridge.Correct Cleap.Bridge.LetFuelCall.call5.ctx doubledSchedule
    (source% Cleap.Bridge.LetFuelCall.call5) Cleap.Bridge.scalarView Cleap.Bridge.LetFuelCall.call5.L :=
  logic_correct_reader% Cleap.Bridge.LetFuelCall.call5 at doubledSchedule

#guard_msgs in
#logic_claims Cleap.Bridge.LetFuelCall.call5

/-! ## H4: resource growth alone, for a program without atoms -/

/-- `unknownSched` grows its resources (its stages are the reference stages); its solver never
finds a model, so it has no leaf progress. -/
@[logic_schedule_fact]
theorem unknownSched_resource : Cleap.Bridge.ResourceProgress Cleap.Bridge.ClaimsTests.unknownSched :=
  Cleap.Bridge.ResourceProgress.ref KicsLean.Linear.intervalCloser

theorem unknownSched_no_leaf : ¬ Cleap.Bridge.LeafProgress Cleap.Bridge.ClaimsTests.unknownSched := by
  intro h
  obtain ⟨J, hJ⟩ := h 1 0 0 _ (by decide) (by simp) Cleap.Bridge.trivial_store
  obtain ⟨m, hm⟩ := hJ J (Nat.le_refl _) _ (Nat.le_refl _)
  simp [Cleap.Bridge.ClaimsTests.unknownSched, KicsLean.Linear.solve, KicsLean.solveW_unknown,
    List.findSome?, KicsLean.Linear.Leaf.modelOf] at hm

@[logic] def b6n : N := let x : N := free; N.succ x

#guard_msgs in
#logic_pairing b6n

-- Without `q.noAtom`, the generator says what the schedule lacks.
#guard_msgs in
#logic_derive_claims b6n at Cleap.Bridge.ClaimsTests.unknownSched

/-- The program has no atom at any fuel. -/
theorem b6n.noAtom : ∀ n, KicsLean.BranchTerm.NoAtom (b6n.R.run n KicsLean.Supply.root) :=
  fun _ => KicsLean.N.L.NoAtom.succ KicsLean.N.L.NoAtom.hole

#guard_msgs in
#logic_derive_claims b6n at Cleap.Bridge.ClaimsTests.unknownSched

example : Cleap.Bridge.Covered b6n.ctx Cleap.Bridge.ClaimsTests.unknownSched (source% b6n)
    Cleap.Bridge.scalarView b6n.L := b6n.covered_at_unknownSched

/-- info: 'Cleap.Bridge.B6Tests.b6n.covered_at_unknownSched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms b6n.covered_at_unknownSched

end Cleap.Bridge.B6Tests
