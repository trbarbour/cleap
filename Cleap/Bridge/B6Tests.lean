import Cleap.Bridge.PairGenReg
import Cleap.Bridge.V5Client
import Cleap.Bridge.ClaimsTests
import Cleap.Bridge.PathRun
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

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
open Cleap.Std (N)
open Cleap.Std.N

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
info: Cleap.Bridge.B6Tests.b6i:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.B6Tests.b6i.good, Cleap.Bridge.B6Tests.b6i.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.B6Tests.b6i.typed`, generated)
  covered: unsupported: no coverage theorem registered at `Cleap.Bridge.defaultSchedule`; the schedule's evidence is registered, so a derivation gives one (`#logic_derive_claims` for a generated query; `Cleap.Bridge.coversObs_of_run` for each observation)
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
---
info: unchanged: true
-/
#guard_msgs in
#pure_check #logic_claims b6i

/--
info: Cleap.Bridge.B6Tests.b6i:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.B6Tests.b6i.good, Cleap.Bridge.B6Tests.b6i.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.B6Tests.b6i.typed`, generated)
  covered: unsupported: no coverage theorem registered at `Cleap.Bridge.defaultSchedule`; the schedule's evidence is registered, so a derivation gives one (`#logic_derive_claims` for a generated query; `Cleap.Bridge.coversObs_of_run` for each observation)
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
---
info: unchanged: true
-/
#guard_msgs in
#pure_check #logic_claims b6i

/--
info: Cleap.Bridge.B6Tests.b6i.cmpF: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.B6Tests.b6i.snd: 4 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing b6i

/--
info: Cleap.Bridge.B6Tests.b6i:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.B6Tests.b6i.good, Cleap.Bridge.B6Tests.b6i.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.B6Tests.b6i.typed`, generated)
  covered: unsupported: no coverage theorem registered at `Cleap.Bridge.defaultSchedule`; the schedule's evidence is registered, so a derivation gives one (`#logic_derive_claims` for a generated query; `Cleap.Bridge.coversObs_of_run` for each observation)
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
---
info: unchanged: true
-/
#guard_msgs in
#pure_check #logic_claims b6i

/--
info: Cleap.Bridge.B6Tests.b6i:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.B6Tests.b6i.good, Cleap.Bridge.B6Tests.b6i.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.B6Tests.b6i.typed`, generated)
  covered: unsupported: no coverage theorem registered at `Cleap.Bridge.defaultSchedule`; the schedule's evidence is registered, so a derivation gives one (`#logic_derive_claims` for a generated query; `Cleap.Bridge.coversObs_of_run` for each observation)
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
---
info: unchanged: true
-/
#guard_msgs in
#pure_check #logic_claims b6i

/--
info: #logic_derive_claims Cleap.Bridge.B6Tests.b6i at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.B6Tests.b6i.certified: added, registered as `certified`
  Cleap.Bridge.B6Tests.b6i.sound: added, registered as `sound`
  Cleap.Bridge.B6Tests.b6i.covered: added, registered as `covered`
  Cleap.Bridge.B6Tests.b6i.correct: added
-/
#guard_msgs in
#logic_derive_claims b6i

/--
info: Cleap.Bridge.B6Tests.b6i:
  certified: proved by Cleap.Bridge.B6Tests.b6i.certified (registered); typed certification: the conjunction with typing (`Cleap.Bridge.B6Tests.b6i.typed`, generated)
  covered: proved by Cleap.Bridge.B6Tests.b6i.covered (registered); schedule: Cleap.Bridge.defaultSchedule; specification: the reader's; every observation; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: proved by Cleap.Bridge.B6Tests.b6i.sound (registered); every schedule; specification: the reader's
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation
  correct: correct for the reader's relation (`source% Cleap.Bridge.B6Tests.b6i` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule
---
info: unchanged: true
-/
#guard_msgs in
#pure_check #logic_claims b6i

/--
info: Cleap.Bridge.B6Tests.b6i:
  certified: proved by Cleap.Bridge.B6Tests.b6i.certified (registered); typed certification: the conjunction with typing (`Cleap.Bridge.B6Tests.b6i.typed`, generated)
  covered: proved by Cleap.Bridge.B6Tests.b6i.covered (registered); schedule: Cleap.Bridge.defaultSchedule; specification: the reader's; every observation; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: proved by Cleap.Bridge.B6Tests.b6i.sound (registered); every schedule; specification: the reader's
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation
  correct: correct for the reader's relation (`source% Cleap.Bridge.B6Tests.b6i` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule
---
info: unchanged: true
-/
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
info: [(Cleap.Bridge.LetFuelCall.call5, (true, ([Quot.sound, propext], [Quot.sound, propext]))),
 (Cleap.Bridge.S5Guard.call6, (true, ([Quot.sound, propext], [Quot.sound, propext]))),
 (Cleap.Bridge.S5Guard.call6U, (true, ([Quot.sound, propext], [Quot.sound, propext]))),
 (Cleap.Tests.S5Evidence.predQ, (true, ([Quot.sound, propext], [Quot.sound, propext]))),
 (Cleap.Bridge.V5Client.sixFree, (true, ([Quot.sound, propext], [Quot.sound, propext])))]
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

/--
info: Cleap.Bridge.B6Tests.b6s.snd: 4 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing_snd b6s

/--
info: #logic_derive_claims Cleap.Bridge.B6Tests.b6s at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.B6Tests.b6s.certified: added, registered as `certified`
  Cleap.Bridge.B6Tests.b6s.sound: added, registered as `sound`
  Cleap.Bridge.B6Tests.b6s.covered: absent (missing [Cleap.Bridge.B6Tests.b6s.cmpF]; the completeness half is available but not requested)
  Cleap.Bridge.B6Tests.b6s.correct: absent (needs all three claims)
-/
#guard_msgs in
#logic_derive_claims b6s

-- The completeness half later, a second request: coverage and correctness are added; `q.sound`
-- and `q.certified` are the declarations of the first request.
/--
info: Cleap.Bridge.B6Tests.b6s.cmpF: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
reference forms: []
---
info: #logic_derive_claims Cleap.Bridge.B6Tests.b6s at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.B6Tests.b6s.certified: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.B6Tests.b6s.sound: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.B6Tests.b6s.covered: added, registered as `covered`
  Cleap.Bridge.B6Tests.b6s.correct: added
---
info: sound kept: true; certified kept: true; covered added: true; correct added: true
-/
#guard_msgs in
run_cmd do
  let env₀ ← getEnv
  let v (env : Environment) (n : Name) : Option Expr := (env.find? (`Cleap.Bridge.B6Tests.b6s ++ n)).bind Cleap.Meta.valueOrProof?
  elabCommand (← `(#logic_pairing_cmpF $(mkIdent `Cleap.Bridge.B6Tests.b6s)))
  elabCommand (← `(#logic_derive_claims $(mkIdent `Cleap.Bridge.B6Tests.b6s)))
  let env₁ ← getEnv
  logInfo m!"sound kept: {v env₀ `sound == v env₁ `sound && (v env₀ `sound).isSome}; certified kept: {v env₀ `certified == v env₁ `certified && (v env₀ `certified).isSome}; covered added: {(v env₀ `covered).isNone && (v env₁ `covered).isSome}; correct added: {(v env₀ `correct).isNone && (v env₁ `correct).isSome}"

-- A third request adds nothing and reuses everything.
/--
info: #logic_derive_claims Cleap.Bridge.B6Tests.b6s at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.B6Tests.b6s.certified: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.B6Tests.b6s.sound: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.B6Tests.b6s.covered: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.B6Tests.b6s.correct: reused (generated by this command earlier, same statement, still registered)
-/
#guard_msgs in
#logic_derive_claims b6s

/-! ## O3: a hand theorem holds a claim's name -/

@[logic] def b6h : N := let x : N := free; N.succ x

/--
info: Cleap.Bridge.B6Tests.b6h.cmpF: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.B6Tests.b6h.snd: 4 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing b6h

theorem b6h.sound : True := trivial

/--
error: #logic_derive_claims: `Cleap.Bridge.B6Tests.b6h.sound` already exists and was not generated by `#logic_derive_claims` (by hand): a collision; nothing is added (Y4 of doc/TASK-B6.md)
-/
#guard_msgs in
#logic_derive_claims b6h

-- Nothing was added.
/--
info: [(certified, false), (natOnly, false), (covered, false), (correct, false)]
-/
#guard_msgs in
run_meta do
  let env ← getEnv
  logInfo m!"{[`certified, `natOnly, `covered, `correct].map fun n => (n, env.contains (`Cleap.Bridge.B6Tests.b6h ++ n))}"

/-! ## O4: a registration that fails, after an unrelated error -/

@[logic] def b6f : N := let x : N := free; N.succ x

/--
info: Cleap.Bridge.B6Tests.b6f.cmpF: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.B6Tests.b6f.snd: 4 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing b6f

/-- A hand registration fills the certification slot, so the generator's registration fails. -/
@[logic_capability b6f certified]
theorem b6f_cert : Cleap.Bridge.Certified b6f.ctx b6f.L :=
  Cleap.Bridge.Certified.of_good_typed b6f.good b6f.typed

/--
error: an unrelated earlier error
---
error: #logic_derive_claims: `Cleap.Bridge.B6Tests.b6f.certified` fails validation, so the request adds nothing: logic: the slot `certified` of `Cleap.Bridge.B6Tests.b6f` is already filled by `Cleap.Bridge.B6Tests.b6f_cert`; a second registration must say which it replaces (`replaces Cleap.Bridge.B6Tests.b6f_cert`, Y6 of doc/TASK-B5.md)
---
info: rolled back: true; slot: some (Cleap.Bridge.B6Tests.b6f_cert)
-/
#guard_msgs in
run_cmd do
  logError "an unrelated earlier error"
  elabCommand (← `(#logic_derive_claims $(mkIdent `Cleap.Bridge.B6Tests.b6f)))
  let env ← getEnv
  logInfo m!"rolled back: {[`certified, `sound, `natOnly, `covered, `correct].all fun n => !env.contains (`Cleap.Bridge.B6Tests.b6f ++ n)}; slot: {slotFind env (Capability.certified.key `Cleap.Bridge.B6Tests.b6f)}"

/-! ## O6: a registration replaced after `q.correct` -/

@[logic] def b6r : N := let x : N := free; N.succ x

/--
info: Cleap.Bridge.B6Tests.b6r.cmpF: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.B6Tests.b6r.snd: 4 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing b6r

/--
info: #logic_derive_claims Cleap.Bridge.B6Tests.b6r at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.B6Tests.b6r.certified: added, registered as `certified`
  Cleap.Bridge.B6Tests.b6r.sound: added, registered as `sound`
  Cleap.Bridge.B6Tests.b6r.covered: added, registered as `covered`
  Cleap.Bridge.B6Tests.b6r.correct: added
-/
#guard_msgs in
#logic_derive_claims b6r

/-- A hand coverage theorem replaces the generated one in its slot. -/
@[logic_capability b6r covered replaces b6r.covered]
theorem b6r_covered' : Cleap.Bridge.Covered b6r.ctx Cleap.Bridge.defaultSchedule (source% b6r)
    Cleap.Bridge.scalarView b6r.L := b6r.covered

-- `q.correct` is about fixed arguments: its statement is unchanged, and it still applies the
-- generated coverage; the record's assembled claim names the new evidence.
/--
info: same type: true; correct uses: [Cleap.Bridge.B6Tests.b6r.ctx,
 Cleap.Bridge.B6Tests.b6r.L,
 Cleap.Bridge.B6Tests.b6r.certified,
 Cleap.Bridge.B6Tests.b6r.sound,
 Cleap.Bridge.B6Tests.b6r.covered]; record uses: [Cleap.Bridge.B6Tests.b6r.ctx,
 Cleap.Bridge.B6Tests.b6r.L,
 Cleap.Bridge.B6Tests.b6r.certified,
 Cleap.Bridge.B6Tests.b6r.sound,
 Cleap.Bridge.B6Tests.b6r_covered']
-/
#guard_msgs in
run_meta do
  let c ← getConstInfo `Cleap.Bridge.B6Tests.b6r.correct
  let a ← assembleCorrect `Cleap.Bridge.B6Tests.b6r none .reader
  logInfo m!"same type: {← isDefEq c.type a.type}; correct uses: {((Cleap.Meta.valueOrProof? c).map (·.getUsedConstants)).getD #[] |>.filter (·.getPrefix == `Cleap.Bridge.B6Tests.b6r)}; record uses: {a.proof.getUsedConstants.filter fun n => n.getPrefix == `Cleap.Bridge.B6Tests.b6r || n == ``b6r_covered'}"

/--
info: Cleap.Bridge.B6Tests.b6r: program Cleap.Bridge.B6Tests.b6r.L; typing context: generated (Cleap.Bridge.B6Tests.b6r.ctx)
  relation proved: joint (certified, covered, sound)
  classification (the reader's, of the query): binding
  certified: Cleap.Bridge.B6Tests.b6r.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.B6Tests.b6r.typed`, generated); declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.B6Tests.b6r.certified]; generated: [Cleap.Bridge.B6Tests.b6r.good, Cleap.Bridge.B6Tests.b6r.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.B6Tests.b6r.good`, `Cleap.Bridge.B6Tests.b6r.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.B6Tests.b6r.typed`): propext + Quot.sound
  covered: Cleap.Bridge.B6Tests.b6r_covered'; specification: the reader's term `source% Cleap.Bridge.B6Tests.b6r` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.B6Tests.b6r_covered', Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.B6Tests.b6r.covered]; kind: a theorem about this query; direct premises: none (not one application of a theorem); transitive: generated 1, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.B6Tests.b6r.sound; specification: the reader's term `source% Cleap.Bridge.B6Tests.b6r` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: generated by `#logic_derive_claims`; registration: by `#logic_derive_claims`; evidence by hand: [Cleap.Bridge.B6Tests.b6r.sound, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.B6Tests.b6r.good, Cleap.Bridge.B6Tests.b6r.typed, Cleap.Bridge.B6Tests.b6r.snd]; kind: an instance of the universal theorem `Cleap.Bridge.PairRoute.sourceSound_of_snd` at `Cleap.Bridge.B6Tests.b6r.good`, `Cleap.Bridge.B6Tests.b6r.typed`, `Cleap.Bridge.B6Tests.b6r.snd`; direct premises (one application of `Cleap.Bridge.PairRoute.sourceSound_of_snd`): generated 3, schedule evidence 0, by hand 0; transitive: generated 3, reusable 1, by hand for the query 0 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.B6Tests.b6r` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.B6Tests.b6r.certified Cleap.Bridge.B6Tests.b6r.sound Cleap.Bridge.B6Tests.b6r_covered'; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record b6r

-- A later request does not reuse a coverage that is no longer the active registration.
/--
error: #logic_derive_claims: `Cleap.Bridge.B6Tests.b6r.covered` is no longer the active registration of its slot `covered (reader, all, at Cleap.Bridge.defaultSchedule)`: `Cleap.Bridge.B6Tests.b6r_covered'` replaced it, so it is not reused (Y4 of doc/TASK-B6.md)
-/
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

/--
info: Cleap.Bridge.B6Tests.b6g: program Cleap.Bridge.B6Tests.b6g.L; typing context: generated (Cleap.Bridge.B6Tests.b6g.ctx)
  relation proved: joint (certified)
  classification (the reader's, of the query): binding
  good: Cleap.Bridge.B6Tests.b6g.good; declaration: generated (the generator records no command); registration: by hand (an attribute); evidence: [Cleap.Bridge.B6Tests.b6g.good]; axioms: propext + Quot.sound
  certified: Cleap.Bridge.B6Tests.b6g_cert; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.B6Tests.b6g.typed`, generated); declaration: by hand; registration: by `#b6_register`; evidence by hand: [Cleap.Bridge.B6Tests.b6g_cert]; generated: [Cleap.Bridge.B6Tests.b6g.good, Cleap.Bridge.B6Tests.b6g.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.B6Tests.b6g.good`, `Cleap.Bridge.B6Tests.b6g.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.B6Tests.b6g.typed`): propext + Quot.sound
  covered: not registered
  sound: not registered
-/
#guard_msgs in
#logic_record b6g

/-! ## O8: coverage at a schedule with no evidence registered

`w1q`'s stated schedule `unknownSched` (stages `2 ^ j`, a solver that always answers unknown) has
no evidence registered yet. -/

/--
info: Cleap.Bridge.ClaimsTests.w1q:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.ClaimsTests.w1q.good, Cleap.Bridge.ClaimsTests.w1q.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.ClaimsTests.w1q.typed`, generated)
  covered: unsupported: no coverage registered at `Cleap.Bridge.ClaimsTests.unknownSched`, and the schedule has no registered resource growth (`Cleap.Bridge.ResourceProgress`) and no progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`) (`@[logic_schedule_fact]`), which derived coverage needs: both facts, or resource growth alone for a query whose successful paths all have empty logs (Y9 of doc/TASK-B6.md); a coverage theorem registered directly needs neither, and certification needs neither
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
-/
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

/--
info: #logic_derive_claims Cleap.Bridge.LetFuelCall.call5 at Cleap.Bridge.B6Tests.doubledSchedule:
  Cleap.Bridge.LetFuelCall.call5.certified: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.LetFuelCall.call5.sound: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.LetFuelCall.call5.covered_at.Cleap.Bridge.B6Tests.doubledSchedule: added, registered as `covered`
  Cleap.Bridge.LetFuelCall.call5.correct_at.Cleap.Bridge.B6Tests.doubledSchedule: added
-/
#guard_msgs in
#logic_derive_claims Cleap.Bridge.LetFuelCall.call5 at doubledSchedule

/-- Both coverages, side by side; correctness at each. -/
example : Cleap.Bridge.Covered Cleap.Bridge.LetFuelCall.call5.ctx doubledSchedule
    (source% Cleap.Bridge.LetFuelCall.call5) Cleap.Bridge.scalarView Cleap.Bridge.LetFuelCall.call5.L :=
  Cleap.Bridge.LetFuelCall.call5.covered_at.Cleap.Bridge.B6Tests.doubledSchedule

example : Cleap.Bridge.Correct Cleap.Bridge.LetFuelCall.call5.ctx doubledSchedule
    (source% Cleap.Bridge.LetFuelCall.call5) Cleap.Bridge.scalarView Cleap.Bridge.LetFuelCall.call5.L :=
  logic_correct_reader% Cleap.Bridge.LetFuelCall.call5 at doubledSchedule

/--
info: Cleap.Bridge.LetFuelCall.call5:
  certified: proved by Cleap.Bridge.LetFuelCall.call5.certified (registered); typed certification: the conjunction with typing (`Cleap.Bridge.LetFuelCall.call5.typed`, generated)
  covered: proved by Cleap.Bridge.LetFuelCall.call5.covered (registered); schedule: Cleap.Bridge.defaultSchedule; specification: the reader's; every observation; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  covered at `Cleap.Bridge.B6Tests.doubledSchedule`: proved by Cleap.Bridge.LetFuelCall.call5.covered_at.Cleap.Bridge.B6Tests.doubledSchedule (registered)
  sound: proved by Cleap.Bridge.LetFuelCall.call5.sound (registered); every schedule; specification: the reader's
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation
  correct: correct for the reader's relation (`source% Cleap.Bridge.LetFuelCall.call5` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule
-/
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
    KicsLean.Linear.Leaf.modelOf] at hm

@[logic] def b6n : N := let x : N := free; N.succ x

/--
info: Cleap.Bridge.B6Tests.b6n.cmpF: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.B6Tests.b6n.snd: 4 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing b6n

-- Step B7 (B7.2, H4): the reader classifies `b6n` as binding, so the generator proves `b6n.noAtom`
-- itself, and coverage at `unknownSched` needs resource growth alone. No hand line.
/--
info: #logic_derive_claims Cleap.Bridge.B6Tests.b6n at Cleap.Bridge.ClaimsTests.unknownSched:
  Cleap.Bridge.B6Tests.b6n.certified: added, registered as `certified`
  Cleap.Bridge.B6Tests.b6n.sound: added, registered as `sound`
  Cleap.Bridge.B6Tests.b6n.noAtom: added (the reader classifies the program as binding; proved over `Cleap.Bridge.B6Tests.b6n.T` by the rules of `Cleap.Bridge.NoAtomRules`)
  Cleap.Bridge.B6Tests.b6n.covered_at.Cleap.Bridge.ClaimsTests.unknownSched: added, registered as `covered`
  Cleap.Bridge.B6Tests.b6n.correct_at.Cleap.Bridge.ClaimsTests.unknownSched: added
-/
#guard_msgs in
#logic_derive_claims b6n at Cleap.Bridge.ClaimsTests.unknownSched

-- A second request reuses everything.
/--
info: #logic_derive_claims Cleap.Bridge.B6Tests.b6n at Cleap.Bridge.ClaimsTests.unknownSched:
  Cleap.Bridge.B6Tests.b6n.certified: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.B6Tests.b6n.sound: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.B6Tests.b6n.covered_at.Cleap.Bridge.ClaimsTests.unknownSched: reused (generated by this command earlier, same statement, still registered)
  Cleap.Bridge.B6Tests.b6n.correct_at.Cleap.Bridge.ClaimsTests.unknownSched: reused (generated by this command earlier, same statement, still registered)
-/
#guard_msgs in
#logic_derive_claims b6n at Cleap.Bridge.ClaimsTests.unknownSched

example : Cleap.Bridge.Covered b6n.ctx Cleap.Bridge.ClaimsTests.unknownSched (source% b6n)
    Cleap.Bridge.scalarView b6n.L := b6n.covered_at.Cleap.Bridge.ClaimsTests.unknownSched

/-- info: 'Cleap.Bridge.B6Tests.b6n.covered_at.Cleap.Bridge.ClaimsTests.unknownSched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms b6n.covered_at.Cleap.Bridge.ClaimsTests.unknownSched

end Cleap.Bridge.B6Tests
