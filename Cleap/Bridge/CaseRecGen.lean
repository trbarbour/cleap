import Cleap.Bridge.CaseRecTests
import Cleap.Bridge.PairGenPins
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.CaseRecGen: the generated pairing of a case whose branches recur (step V6.4)

doc/TASK-V6.md V6.4. The emitter dispatches a case whose branch recurs, and whose scrutinee's
target doesn't depend on the fuel, to `CaseRec.CmpF.caseF` (stage one, W6), beside the case rule
of step V4 (`Cmp.case` at fuel 1, for a case with no recursion inside). A case whose scrutinee
recurs stays refused, naming the scrutinee.

* **L7.** `caseRec.cmpF` and `caseRec.snd` are generated (`PairGenTests.lean`), each of the
  statement of the hand proof of step V6.2 (`CaseRecTests.caseRec_cmpF`, `caseRec_snd`); so are
  `caseFail` (L4's query) and `caseNestRec` (M2's, the inner case in a `let` through
  `CmpF.letF`, its comparison by `caseL_mono_all`).
* **M3.** `caseHaz`, whose scrutinee is `x + x`, is refused by name.
* **M4.** The generated proofs apply rules and generic lemmas only: no hand lemma (the pins of
  `PairGenPins.report`); their axioms are pinned.
-/

namespace Cleap.Bridge.CaseRecGen

open Cleap.Bridge.PairGenTests
open Cleap.Bridge.CaseRecTests
open PairCompleteF PairSound

/-! ## L7: the generated halves have the hand proofs' statements -/

example : CmpF caseRec.ctx [] .nil (source% caseRec)
    fun n => (caseRec.L n KicsLean.Supply.root).toRef := caseRec.cmpF

example : ∀ n σ, KicsLean.Coherent σ →
    Snd σ .nil (source% caseRec) (caseRec.L n KicsLean.Supply.root).toRef := caseRec.snd

/--
info: Cleap.Bridge.CaseRecTests.caseFail.cmpF: 19 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×4, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.CaseRec.CmpF.caseF ×1, Cleap.Bridge.PairComplete.Cmp.var ×4, Cleap.Bridge.PairComplete.Cmp.failed ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×1, KicsLean.N.L.Approx.succ ×2, Cleap.Bridge.PairGenRules.recL_mono_all ×1
Cleap.Bridge.CaseRecTests.caseFail.snd: 10 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.PairSound.Snd.failed ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.succ ×1
reference forms: [Cleap.Bridge.CaseRecTests.caseFail.M1.toRef_case, Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing caseFail

/--
info: Cleap.Bridge.CaseRecTests.caseNestRec.cmpF: 34 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×5, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.CaseRec.CmpF.caseF ×1, Cleap.Bridge.PairComplete.Cmp.var ×6, Cleap.Bridge.PairComplete.Cmp.nzero ×2, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairGenRules.Cmp.caseC ×1, Cleap.Bridge.PairComplete.Cmp.succ ×1, Cleap.Bridge.PairComplete.Supp.caseL ×1, Cleap.Bridge.PairComplete.Supp.succ ×2, Cleap.Bridge.PairComplete.Supp.zero ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, KicsLean.N.L.Approx.succ ×3, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.CaseRec.caseL_mono_all ×2, Cleap.Bridge.PairGenRules.recL_mono_all ×2
Cleap.Bridge.CaseRecTests.caseNestRec.snd: 16 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×2, Cleap.Bridge.PairSound.Snd.var ×6, Cleap.Bridge.PairSound.Snd.nzero ×2, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairRec.Snd.recNat ×1
reference forms: [Cleap.Bridge.CaseRecTests.caseNestRec.M1.toRef_case,
 Cleap.Tests.Constraints.add.toRef_rec,
 Cleap.Bridge.CaseRecTests.caseNestRec.M2.toRef_case]
-/
#guard_msgs in
#logic_pairing caseNestRec

example : CmpF caseNestRec.ctx [] .nil (source% caseNestRec)
    fun n => (caseNestRec.L n KicsLean.Supply.root).toRef := caseNestRec.cmpF

/-! The claims of `caseRec` from its generated halves (`#logic_derive_claims`, step B6): coverage is
no longer absent. -/

/--
info: #logic_derive_claims Cleap.Bridge.PairGenTests.caseRec at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.PairGenTests.caseRec.certified: added, registered as `certified`
  Cleap.Bridge.PairGenTests.caseRec.sound: added, registered as `sound`
  Cleap.Bridge.PairGenTests.caseRec.covered: added, registered as `covered`
  Cleap.Bridge.PairGenTests.caseRec.correct: added
-/
#guard_msgs in
#logic_derive_claims caseRec

/-! ## M3: a recursive scrutinee, refused by name until step V7; generated since (`CmpF.caseRec`) -/

/--
info: Cleap.Bridge.CaseRecTests.caseHaz.cmpF: 22 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×5, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.CaseRec.CmpF.caseRec ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×4, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×2, KicsLean.N.L.Approx.succ ×2, Cleap.Bridge.PairGenRules.recL_mono_all ×1, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.CaseRecTests.caseHaz.snd: 10 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec, Cleap.Bridge.CaseRecTests.caseHaz.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing caseHaz

/-! ## M4: no hand lemma; axioms -/

/--
info: PairGenTests.caseRec.cmpF: 17 rule applications: CaseRec.CmpF.caseF ×1, PairComplete.Cmp.free ×1, PairComplete.Cmp.nzero ×1, PairComplete.Cmp.var ×4, PairComplete.Supp.hole ×1, PairComplete.Supp.succ ×1, PairCompleteF.Cmp.toF ×4, PairGenRules.CmpF.letC ×1, PairGenRules.CmpF.of_eq ×1, PairRec.CmpF.recNat ×1, PairRecGen.CmpF.succ ×1; hand lemmas called: PairGenRules.recL_mono_all, PairGenTests.caseRec.toRef_eq
---
info: PairGenTests.caseRec.snd: 11 rule applications: PairGenRules.Snd.of_eq ×1, PairRec.Snd.recNat ×1, PairSound.Snd.case ×1, PairSound.Snd.free ×1, PairSound.Snd.let_ ×1, PairSound.Snd.nzero ×1, PairSound.Snd.succ ×1, PairSound.Snd.var ×4; hand lemmas called: PairGenTests.caseRec.toRef_eq
---
info: CaseRecTests.caseFail.cmpF: 17 rule applications: CaseRec.CmpF.caseF ×1, PairComplete.Cmp.failed ×1, PairComplete.Cmp.free ×1, PairComplete.Cmp.var ×4, PairComplete.Supp.hole ×1, PairComplete.Supp.succ ×1, PairCompleteF.Cmp.toF ×4, PairGenRules.CmpF.letC ×1, PairGenRules.CmpF.of_eq ×1, PairRec.CmpF.recNat ×1, PairRecGen.CmpF.succ ×1; hand lemmas called: CaseRecTests.caseFail.toRef_eq, PairGenRules.recL_mono_all
---
info: CaseRecTests.caseNestRec.cmpF: 28 rule applications: CaseRec.CmpF.caseF ×1, PairComplete.Cmp.free ×1, PairComplete.Cmp.nzero ×2, PairComplete.Cmp.succ ×1, PairComplete.Cmp.var ×6, PairComplete.Supp.caseL ×1, PairComplete.Supp.hole ×1, PairComplete.Supp.succ ×2, PairComplete.Supp.zero ×1, PairCompleteF.Cmp.toF ×5, PairGenRules.Cmp.caseC ×1, PairGenRules.CmpF.letC ×1, PairGenRules.CmpF.of_eq ×1, PairLetF.CmpF.letF ×1, PairLetF.LetCmp.of_mono ×1, PairRec.CmpF.recNat ×1, PairRecGen.CmpF.succ ×1; hand lemmas called: CaseRec.caseL_mono_all, CaseRecTests.caseNestRec.toRef_eq, PairGenRules.recL_mono_all
-/
#guard_msgs in
run_meta PairGenPins.report [``Cleap.Bridge.PairGenTests.caseRec.cmpF, ``Cleap.Bridge.PairGenTests.caseRec.snd, ``caseFail.cmpF, ``caseNestRec.cmpF]

/-! **M4, checked**: every declaration of the bridge that a generated proof calls, other than a
rule, is a generic lemma (`recL_mono_all`, `caseL_mono_all`) or generated for the same query
(`q.toRef_eq`). A query-specific hand lemma would fail this. -/
run_meta do
  let generic : List Lean.Name := [`PairGenRules.recL_mono_all, `CaseRec.caseL_mono_all]
  for (q, d) in [(`PairGenTests.caseRec, `cmpF), (`PairGenTests.caseRec, `snd),
      (`CaseRecTests.caseFail, `cmpF), (`CaseRecTests.caseFail, `snd),
      (`CaseRecTests.caseNestRec, `cmpF), (`CaseRecTests.caseNestRec, `snd)] do
    let (_, hs) ← PairGenPins.ruleUses ((`Cleap.Bridge ++ q) ++ d)
    for h in hs do
      unless generic.contains h || h == q ++ `toRef_eq do
        throwError "M4: {q}.{d} calls the hand lemma {h}"

/--
info: 'Cleap.Bridge.PairGenTests.caseRec.cmpF' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms caseRec.cmpF

/--
info: 'Cleap.Bridge.PairGenTests.caseRec.snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms caseRec.snd

/--
info: 'Cleap.Bridge.CaseRecTests.caseNestRec.cmpF' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms caseNestRec.cmpF

end Cleap.Bridge.CaseRecGen
