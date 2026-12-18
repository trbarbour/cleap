import Cleap.Meta.PairGen

/-!
# V5.5: a fresh client (the acceptance test, I4, G6)

A module that imports the framework (`Cleap.Meta.PairGen`) and nothing else, defines its own
recursion and its own query over `Cleap.Tests.N`, and asks for the claims: one `@[logic]`
declaration, `#logic_pairing`, `#logic_claims`, and `q.correct` follows. No lemma about `add`
or any other library function is used; no theorem is proved by hand.
-/

open Cleap.Tests (N)
open Cleap.Tests.N

namespace Cleap.Bridge.V5Client

/-- `6 * x + y`, by recursion on `x` with `y` fixed: the client's own function (V4's recursion
table is one recursion with one fixed parameter). -/
@[logic] def sixPlus : N → N → N
  | .zero, y => y
  | .succ x, y => N.succ (N.succ (N.succ (N.succ (N.succ (N.succ (sixPlus x y))))))

/-- The query: `6 * free`. -/
@[logic] def sixFree : N := let x : N := free; sixPlus x N.zero

/--
info: Cleap.Bridge.V5Client.sixFree.cmpF: 32 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×4, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.PairComplete.Supp.zero ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×3, Cleap.Bridge.PairRecGen.CmpF.succ ×6, Cleap.Bridge.PairComplete.Supp.succ ×6, KicsLean.N.L.Approx.succ ×6
Cleap.Bridge.V5Client.sixFree.snd: 14 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.succ ×6
reference forms: [Cleap.Bridge.V5Client.sixPlus.toRef_rec]
-/
#guard_msgs in
#logic_pairing sixFree

/--
info: #logic_claims Cleap.Bridge.V5Client.sixFree:
  correct: Cleap.Bridge.V5Client.sixFree.correct
  certified: Cleap.Bridge.V5Client.sixFree.certified, registered
  sound: Cleap.Bridge.V5Client.sixFree.sound, registered
  covered: Cleap.Bridge.V5Client.sixFree.covered, registered
-/
#guard_msgs in
#logic_claims sixFree

/-- **G6.** The generated correctness claim of the fresh query, at its type. -/
example : Cleap.Bridge.Correct sixFree.ctx Cleap.Bridge.defaultSchedule (source% sixFree)
    Cleap.Bridge.scalarView sixFree.L := sixFree.correct

/--
info: 'Cleap.Bridge.V5Client.sixFree.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sixFree.correct

/--
info: Cleap.Bridge.V5Client.sixFree: program Cleap.Bridge.V5Client.sixFree.L; typing context: generated (Cleap.Bridge.V5Client.sixFree.ctx); reading: binding
  certified: Cleap.Bridge.V5Client.sixFree.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.V5Client.sixFree.typed`, generated); evidence by hand: [Cleap.Bridge.V5Client.sixFree.certified]; generated: [Cleap.Bridge.V5Client.sixFree.good, Cleap.Bridge.V5Client.sixFree.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.V5Client.sixFree.good`, `Cleap.Bridge.V5Client.sixFree.typed`; counts: generated 2, reusable 0, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.V5Client.sixFree.typed`): propext + Quot.sound
  covered: Cleap.Bridge.V5Client.sixFree.covered; specification: the reader's term `source% Cleap.Bridge.V5Client.sixFree` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; reading: binding; evidence by hand: [Cleap.Bridge.V5Client.sixFree.covered, Cleap.Bridge.PairRoute.covered_of_pairing, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.V5Client.sixFree.R, Cleap.Bridge.V5Client.sixFree.cmpF, Cleap.Bridge.V5Client.sixFree.natOnly, Cleap.Bridge.V5Client.sixFree.good, Cleap.Bridge.V5Client.sixFree.typed, Cleap.Bridge.V5Client.sixFree.keyCons, Cleap.Bridge.V5Client.sixFree.legal, Cleap.Bridge.V5Client.sixFree.bbranching]; kind: a theorem about this query; counts: generated 8, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  sound: Cleap.Bridge.V5Client.sixFree.sound; specification: the reader's term `source% Cleap.Bridge.V5Client.sixFree` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; reading: binding; evidence by hand: [Cleap.Bridge.V5Client.sixFree.sound, Cleap.Bridge.PairRoute.sourceSound_of_snd, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.V5Client.sixFree.good, Cleap.Bridge.V5Client.sixFree.typed, Cleap.Bridge.V5Client.sixFree.snd]; kind: a theorem about this query; counts: generated 3, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.V5Client.sixFree` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.V5Client.sixFree.certified Cleap.Bridge.V5Client.sixFree.sound Cleap.Bridge.V5Client.sixFree.covered; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record sixFree

/-! ## I4: the four counts (J7), and what the client imported -/

/-- The counts of a generated claim `q.c`: generated premises, reusable bridges, query lemmas by
hand, registrations by hand. -/
def counts (q c : Lean.Name) : Lean.MetaM (Nat × Nat × Nat × Nat) := do
  let env ← Lean.getEnv
  let thm := q ++ c
  let gen := Cleap.Meta.isGeneratedDecl env
  unless gen thm do throwError "`{thm}` is not generated"
  let some v := (env.find? thm).bind (·.value?) | throwError "`{thm}` has no value"
  let v := v.consumeMData
  let mut premises := 0
  let mut handLemmas := 0
  for a in v.getAppArgs do
    if let some n := a.getAppFn.constName? then
      if ← Lean.Meta.isProof a then
        if gen n then premises := premises + 1 else handLemmas := handLemmas + 1
  let regHand := match Cleap.Meta.findIn Cleap.Meta.capabilityExt env (q ++ c) with
    | some t => if gen t then 0 else 1
    | none => if c == `correct then 0 else 1
  return (premises, 1, handLemmas, regHand)

/--
info: [(certified, (2, (1, (0, 0)))), (sound, (3, (1, (0, 0)))), (covered, (7, (1, (0, 0)))), (correct, (3, (1, (0, 0))))]
-/
#guard_msgs in
run_meta do
  let q := `Cleap.Bridge.V5Client.sixFree
  let mut out : List (Lean.Name × Nat × Nat × Nat × Nat) := []
  for c in [`certified, `sound, `covered, `correct] do
    out := out ++ [(c, ← counts q c)]
  Lean.logInfo m!"{out}"

-- The modules the client imports (directly or not) that hold examples or registrations: none.
/--
info: []
-/
#guard_msgs in
run_meta do
  let mods := (← Lean.getEnv).header.moduleNames
  let examples := [`Cleap.Bridge.LetFuelCall, `Cleap.Bridge.S5Call5, `Cleap.Bridge.S5Guard,
    `Cleap.Tests.S5Evidence, `Cleap.Bridge.T6Run, `Cleap.Bridge.B4Tests,
    `Cleap.Bridge.CallReading, `Cleap.Bridge.PairGenReg]
  Lean.logInfo m!"{examples.filter mods.contains}"

/-! ## I5: the same query with soundness alone requested -/

/-- `6 * free` again, under another name, for the soundness half alone. -/
@[logic] def sixFreeS : N := let x : N := free; sixPlus x N.zero

/--
info: Cleap.Bridge.V5Client.sixFreeS.snd: 14 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.succ ×6
reference forms: [Cleap.Bridge.V5Client.sixPlus.toRef_rec]
-/
#guard_msgs in
#logic_pairing_snd sixFreeS

/--
info: #logic_claims Cleap.Bridge.V5Client.sixFreeS:
  covered: absent (missing [Cleap.Bridge.V5Client.sixFreeS.cmpF]; the completeness half is available but not requested)
  correct: absent (needs all three claims)
  certified: Cleap.Bridge.V5Client.sixFreeS.certified, registered
  sound: Cleap.Bridge.V5Client.sixFreeS.sound, registered
-/
#guard_msgs in
#logic_claims sixFreeS

/--
info: [(snd, true), (cmpF, false), (natOnly, false), (sound, true), (covered, false), (correct, false)]
-/
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  let q := `Cleap.Bridge.V5Client.sixFreeS
  Lean.logInfo m!"{[`snd, `cmpF, `natOnly, `sound, `covered, `correct].map fun c =>
    (c, env.contains (q ++ c))}"

/--
info: Cleap.Bridge.V5Client.sixFreeS: program Cleap.Bridge.V5Client.sixFreeS.L; typing context: generated (Cleap.Bridge.V5Client.sixFreeS.ctx); reading: binding
  certified: Cleap.Bridge.V5Client.sixFreeS.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.V5Client.sixFreeS.typed`, generated); evidence by hand: [Cleap.Bridge.V5Client.sixFreeS.certified]; generated: [Cleap.Bridge.V5Client.sixFreeS.good, Cleap.Bridge.V5Client.sixFreeS.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.V5Client.sixFreeS.good`, `Cleap.Bridge.V5Client.sixFreeS.typed`; counts: generated 2, reusable 0, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.V5Client.sixFreeS.typed`): propext + Quot.sound
  covered: not registered
  sound: Cleap.Bridge.V5Client.sixFreeS.sound; specification: the reader's term `source% Cleap.Bridge.V5Client.sixFreeS` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; reading: binding; evidence by hand: [Cleap.Bridge.V5Client.sixFreeS.sound, Cleap.Bridge.PairRoute.sourceSound_of_snd, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.V5Client.sixFreeS.good, Cleap.Bridge.V5Client.sixFreeS.typed, Cleap.Bridge.V5Client.sixFreeS.snd]; kind: a theorem about this query; counts: generated 3, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record sixFreeS

end Cleap.Bridge.V5Client
