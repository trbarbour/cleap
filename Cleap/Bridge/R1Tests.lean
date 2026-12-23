import Cleap.Bridge.R1Client
import Cleap.Bridge.E8Rollback
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.R1Tests: the four faults, refusals, registration and rollback (step R1)

doc/TASK-R1.md R1.5, tests T1, T2, T3, T6, T7, P11. The client (`Cleap/Bridge/R1Client.lean`) has
T4 and T5.

* **T1, a mislabelled rule.** A checker with its two labels exchanged: its unindexed conclusion is
  unchanged (`swapped_unindexed`), it has no indexed soundness (`swapped_not_indexed`), and the
  command refuses it, naming both labels.
* **T2, a foreign cut.** An answer's cuts are its round's by type (`Answer.cuts_stage`); the
  neighbouring round's event is not among them; a certified answer keeps a cut of its round beside
  it (the client's `t4`).
* **T3, an unattainable residual.** At the input `(⊥, 7)` the rule holds vacuously; the reply is
  `unattainable`, never certified.
* **T6, a sound incomplete checker** that returns nothing where a rule applies: "no certificate found",
  never "no rule applies", also with a direct refutation supplied (P8).
* **T7.** G4's hand replies are gone.
* **Refusals**: an unknown rule, a rule twice, a second table, a query off the pair route.
* **P11**: the registration fixtures of both commands, and the injected-failure test with a retry.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val Total Derives)
open KicsLean.Complement
open Cleap.Bridge.NegTable
open Cleap.Bridge.NEG4Absence (AbsName AbsRule AbsRuleN absRule? absRule?_soundN absRule?_sound)
open Cleap.Bridge.G4Tutorial
open Cleap.Bridge.R1Client
open Cleap.Bridge.AbsCases (libX RootX CertX checkX_leaf_iff)

namespace Cleap.Bridge.R1Tests

/-! ## T1: a mislabelled rule -/

/-- The two labels exchanged. -/
def swapName : AbsName → AbsName
  | .guardAtom => .guardProjAtom
  | .guardProjAtom => .guardAtom

/-- The library's checker with its two labels exchanged. -/
def swapped {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Option AbsName :=
  (absRule? ρ e).map swapName

/-- The unindexed conclusion is unchanged: a name returned means *a* rule applies. -/
theorem swapped_unindexed {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {n : AbsName}
    (h : swapped ρ e = some n) : AbsRule ρ e := by
  unfold swapped at h
  cases hc : absRule? ρ e with
  | none => rw [hc] at h; cases h
  | some m => exact absRule?_sound hc

/-- **T1, in the logic**: the indexed statement fails for the swapped checker. -/
theorem swapped_not_indexed :
    ¬ ∀ {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {k : AbsName},
      swapped ρ e = some k → AbsRuleN k ρ e :=
  not_sound_of_sample (n := .guardAtom) (m := .guardProjAtom) (by decide) rfl

/-- The swapped checker as a table checker (step R2; over the extended library since step A5): it
returns the leaf of the exchanged label. -/
def swappedT {Γ : Ctx} {a : Ty} (_ : Table libX.Root) (ρ : Env Γ) (e : Tm Γ a) (_ : Val a) :
    Option libX.Cert :=
  (swapped ρ e).map fun n => n.leaf.toX

/-- Its unindexed conclusion: a tree returned means *a* rule applies. -/
theorem swappedT_unindexed {Γ : Ctx} {a : Ty} {tbl : Table libX.Root} {ρ : Env Γ} {e : Tm Γ a}
    {v : Val a} {c : libX.Cert} (h : swappedT tbl ρ e v = some c) : AbsRule ρ e := by
  unfold swappedT at h
  cases hc : swapped ρ e with
  | none => rw [hc] at h; cases h
  | some m => exact swapped_unindexed hc

/-- A query on the pair route, for the faults. -/
@[logic] def qt1 : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> p

#logic_pair_source qt1
#logic_graph qt1 public p

/--
error: #logic_neg_table: the supplied checker's soundness does not elaborate against the indexed statement `check tbl ρ e v = some c → root c ∈ tbl.names ∧ Adm c ρ e v`: Type mismatch
  swappedT_unindexed h
has type
  AbsRule ρ✝ e✝
but is expected to have type
  libX.root c✝ ∈ tbl✝.names ∧ libX.Adm c✝ ρ✝ e✝ v✝
the checker returns a tree with another root on the library's sample of a rule: `guardProjAtom` on the sample of `guardAtom`, `guardAtom` on the sample of `guardProjAtom` (P1: a root is certified only from a proof of a tree with that root)
-/
#guard_msgs in
#logic_neg_table qt1 rules [guardAtom, guardProjAtom] checker (swappedT) sound (fun h => swappedT_unindexed h)

/-! ## T2: a foreign cut -/

/-- The neighbouring round's budget event is not a cut of the answer about round 0. -/
theorem t2_foreign : (⟨.budget, 1, none⟩ : KicsLean.Graph.CutEvent) ∉ (qa.reply req07 noNodes).cuts := by
  decide +kernel

/-- No answer about round 0, however built, has a cut of another round (by type). -/
theorem t2_typing (ans : Answer qa.negChecker qa.negQuery qa.negTable req07 (N × N) noNodes) :
    (⟨.budget, 1, none⟩ : KicsLean.Graph.CutEvent) ∉ ans.cuts :=
  fun h => absurd (ans.cuts_stage h) (by decide)

/-! ## T3: an unattainable residual -/

/-- The input `(⊥, 7)`: no total observation of the public pair is it. -/
def reqBot : Request qa.negQuery.body := .make (.pair .bot (.ofNat 7)) (.pair (.ofNat 0) (.ofNat 7))

/-- The rule holds there, vacuously (the atom has no value on `⊥`). -/
theorem bot_rule : AbsRuleN .guardProjAtom (.cons (.pair .bot (.ofNat 7)) .nil) qa.negQuery.body :=
  absRule?_soundN (by decide +kernel)

theorem t3 : (qa.reply reqBot round1).outcome.status = .unattainable := by decide +kernel

/--
info: unattainable: no valuation of the domain has this input
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show qa.reply reqBot round1

/-! ## T6: a sound incomplete checker -/

/-- The rule's root, as a root of the library (its type decides membership in a table). -/
def atomRoot : libX.Root := RootX.guardAtom

/-- A table checker that knows only the rule on number variables (over the extended library since
step A5). -/
def onlyAtom {Γ : Ctx} {a : Ty} (tbl : Table libX.Root) (ρ : Env Γ) (e : Tm Γ a) (_ : Val a) :
    Option libX.Cert :=
  match absRule? ρ e with
  | some .guardAtom =>
    if atomRoot ∈ tbl.names then some CertX.guardAtom else none
  | _ => none

/-- It is sound, by root. -/
theorem onlyAtom_sound {Γ : Ctx} {a : Ty} {tbl : Table libX.Root} {ρ : Env Γ} {e : Tm Γ a}
    {v : Val a} {c : libX.Cert} (h : onlyAtom tbl ρ e v = some c) :
    libX.root c ∈ tbl.names ∧ libX.Adm c ρ e v := by
  unfold onlyAtom at h
  split at h
  · rename_i hc
    split at h
    · rename_i hm; cases h
      exact ⟨hm, (checkX_leaf_iff .guardAtom).mpr (absRule?_soundN hc)⟩
    · cases h
  · cases h

@[logic] def qt6 : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> p

#logic_pair_source qt6
#logic_graph qt6 public p

/--
info: #logic_neg_table Cleap.Bridge.R1Tests.qt6: rules [guardAtom,
 guardProjAtom] (declared roots; the specification's negative evidence is "an admissible certificate whose root is in the table holds at the input")
a table selects roots: subproofs come from the library's rules ([guardAtom,
 guardProjAtom,
 guardProj,
 fail,
 choice,
 guardJoint,
 guardBody,
 letFree,
 letCases,
 caseZero,
 caseSucc,
 pairFst,
 pairSnd,
 freeN,
 parity,
 valueGuard,
 outsideImage,
 fibreCover,
 valueClash,
 guardsClash,
 alternatives]), enabled or not
checker: a supplied checker over the extended library's roots, sound by root; its knowledge of the table is not supplied
read from the graph's record: Cleap.Bridge.R1Tests.qt6.env, Cleap.Bridge.R1Tests.qt6.real (the joint readers are not rebuilt)
witness: Cleap.Bridge.R1Tests.qt6.witness?, from the source's selection law, which does not apply to this body (it reads `let y := free; atoms; R` over one private number, or over two that no atom relates); generates nothing, so Cleap.Bridge.R1Tests.qt6.witness?_complete is not emitted
claims: Cleap.Bridge.R1Tests.qt6.negSound (negSound), Cleap.Bridge.R1Tests.qt6.negCoversRules (coversRules), registered against Cleap.Bridge.R1Tests.qt6.negSpec, about the run Cleap.Bridge.R1Tests.qt6.negRun; refComplete is not registered (not proved for this table)
added: [Cleap.Bridge.R1Tests.qt6.negChecker,
 Cleap.Bridge.R1Tests.qt6.negQuery,
 Cleap.Bridge.R1Tests.qt6.negTable,
 Cleap.Bridge.R1Tests.qt6.negSpec,
 Cleap.Bridge.R1Tests.qt6.negRules,
 Cleap.Bridge.R1Tests.qt6.negRun,
 Cleap.Bridge.R1Tests.qt6.negSound,
 Cleap.Bridge.R1Tests.qt6.negCoversRules,
 Cleap.Bridge.R1Tests.qt6.reply,
 Cleap.Bridge.R1Tests.qt6.replyAny,
 Cleap.Bridge.R1Tests.qt6.witness?]
-/
#guard_msgs in
#logic_neg_table qt6 rules [guardAtom, guardProjAtom] checker (onlyAtom) sound (onlyAtom_sound)

def req6 : Request qt6.negQuery.body := .make (.pair (.ofNat 0) (.ofNat 7)) (.pair (.ofNat 0) (.ofNat 7))
def round6 : RunReport qt6.ctx qt6.L := ⟨0, Cleap.Bridge.defaultSchedule, 1⟩

/-- A rule does apply at `(0, 7)` (the library's checker names it). -/
example : absRule? (.cons (.pair (.ofNat 0) (.ofNat 7)) .nil) qt6.negQuery.body = some .guardProjAtom := by
  decide +kernel

theorem t6 : (qt6.reply req6 round6).outcome.status = .noCertificate ⟨"a supplied checker", none⟩ := by decide +kernel

/--
info: unanswered: no certificate found (the checker returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: not reported by the checker (checker: a supplied checker); not finding a certificate does not mean the input has a result
reason: undecided: the requested value is not a number, so its preimages are not read
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show qt6.reply req6 round6

/-- A direct refutation for `qt6`. -/
theorem not28_6 : ¬ Derives (.cons (.pair (.ofNat 2) (.ofNat 7)) .nil) qt6.negQuery.body
    (.pair (.ofNat 2) (.ofNat 8) : Val (.pair .nat .nat)) := not28

def req6d : Request qt6.negQuery.body :=
  .make (.pair (.ofNat 2) (.ofNat 7)) (.pair (.ofNat 2) (.ofNat 8)) (direct := some ⟨not28_6⟩)

/-- With a direct refutation supplied, a checker whose knowledge is not supplied says "output excluded,
rule applicability unknown" (step R2, B8), never "no rule applies". -/
theorem t6_direct : (qt6.reply req6d round6).outcome.status = .excludedUnknown ⟨"a supplied checker", none⟩ := by decide +kernel

/-! ## A supplied exact checker -/

@[logic] def qt7 : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> p

#logic_pair_source qt7
#logic_graph qt7 public p

/--
info: #logic_neg_table Cleap.Bridge.R1Tests.qt7: rules [guardProjAtom] (declared roots; the specification's negative evidence is "an admissible certificate whose root is in the table holds at the input")
a table selects roots: subproofs come from the library's rules ([guardAtom,
 guardProjAtom,
 guardProj,
 fail,
 choice,
 guardJoint,
 guardBody,
 letFree,
 letCases,
 caseZero,
 caseSucc,
 pairFst,
 pairSnd,
 freeN,
 parity,
 valueGuard,
 outsideImage,
 fibreCover,
 valueClash,
 guardsClash,
 alternatives]), enabled or not
checker: a supplied checker over the extended library's roots, sound by root, exact where its test says so and the table enables no value rule
read from the graph's record: Cleap.Bridge.R1Tests.qt7.env, Cleap.Bridge.R1Tests.qt7.real (the joint readers are not rebuilt)
witness: Cleap.Bridge.R1Tests.qt7.witness?, from the source's selection law, which does not apply to this body (it reads `let y := free; atoms; R` over one private number, or over two that no atom relates); generates nothing, so Cleap.Bridge.R1Tests.qt7.witness?_complete is not emitted
claims: Cleap.Bridge.R1Tests.qt7.negSound (negSound), Cleap.Bridge.R1Tests.qt7.negCoversRules (coversRules), registered against Cleap.Bridge.R1Tests.qt7.negSpec, about the run Cleap.Bridge.R1Tests.qt7.negRun; refComplete is not registered (not proved for this table)
added: [Cleap.Bridge.R1Tests.qt7.negChecker,
 Cleap.Bridge.R1Tests.qt7.negQuery,
 Cleap.Bridge.R1Tests.qt7.negTable,
 Cleap.Bridge.R1Tests.qt7.negSpec,
 Cleap.Bridge.R1Tests.qt7.negRules,
 Cleap.Bridge.R1Tests.qt7.negRun,
 Cleap.Bridge.R1Tests.qt7.negSound,
 Cleap.Bridge.R1Tests.qt7.negCoversRules,
 Cleap.Bridge.R1Tests.qt7.reply,
 Cleap.Bridge.R1Tests.qt7.replyAny,
 Cleap.Bridge.R1Tests.qt7.witness?]
-/
#guard_msgs in
#logic_neg_table qt7 rules [guardProjAtom]
  checker ((Cleap.Bridge.AbsCases.ckX Cleap.Bridge.AbsCases.pairProposer).check)
  sound ((Cleap.Bridge.AbsCases.ckX Cleap.Bridge.AbsCases.pairProposer).sound)
  exact ((Cleap.Bridge.AbsCases.ckX Cleap.Bridge.AbsCases.pairProposer).exactAt)
    ((Cleap.Bridge.AbsCases.ckX Cleap.Bridge.AbsCases.pairProposer).exact_spec)

def req7 : Request qt7.negQuery.body := .make (.pair (.ofNat 2) (.ofNat 7)) (.pair (.ofNat 2) (.ofNat 8))
def round7 : RunReport qt7.ctx qt7.L := ⟨0, Cleap.Bridge.defaultSchedule, 1⟩

theorem t7_exact : (qt7.reply req7 round7).outcome.status = .noRule := by decide +kernel

/-! ## Refusals -/

@[logic] def qn : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> p

/--
error: #logic_neg_table: `Cleap.Bridge.R1Tests.qn` has no graph: run `#logic_graph Cleap.Bridge.R1Tests.qn public …` first (the negative request reads one public pair, the route of step G4, or one public number, step M1)
-/
#guard_msgs in
#logic_neg_table qn rules [guardAtom]

/--
error: #logic_neg_table: unknown rule `wrongFirst`: the library's rules are [guardAtom,
 guardProjAtom,
 guardProj,
 fail,
 choice,
 guardJoint,
 guardBody,
 letFree,
 letCases,
 caseZero,
 caseSucc,
 pairFst,
 pairSnd,
 freeN,
 parity,
 valueGuard,
 outsideImage,
 fibreCover,
 valueClash,
 guardsClash,
 alternatives]
-/
#guard_msgs in
#logic_neg_table qt1 rules [guardAtom, wrongFirst]

/--
error: #logic_neg_table: the rule `guardAtom` is named twice: a table names each rule once
-/
#guard_msgs in
#logic_neg_table qt1 rules [guardAtom, guardAtom]

/--
error: #logic_neg_table: `Cleap.Bridge.G4Tutorial.qa.negChecker` already exists: one table per query, and the generator does not overwrite or reuse it
-/
#guard_msgs in
#logic_neg_table qa rules [guardAtom]

/-! ## T7: G4's hand replies are gone -/

/--
error: Unknown identifier `Cleap.Bridge.G4Query.reply28`
-/
#guard_msgs in
#check Cleap.Bridge.G4Query.reply28

/-! ## P11: the injected failure with a retry, and the registration fixtures -/

@[logic] def qr : N × N := let p : N × N := free; atom!(2 ≤ p.1) &> p

#logic_pair_source qr
#logic_graph qr public p

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 11 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table qr rules [guardAtom, guardProjAtom]

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 11 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicNegTable at "decl" in
#logic_neg_table qr rules [guardAtom, guardProjAtom]

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: the injected kernel failure after its first bundle left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 11 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicNegTable at "bundle" in
#logic_neg_table qr rules [guardAtom, guardProjAtom]

/--
info: #logic_neg_table Cleap.Bridge.R1Tests.qr: rules [guardAtom,
 guardProjAtom] (declared roots; the specification's negative evidence is "an admissible certificate whose root is in the table holds at the input")
a table selects roots: subproofs come from the library's rules ([guardAtom,
 guardProjAtom,
 guardProj,
 fail,
 choice,
 guardJoint,
 guardBody,
 letFree,
 letCases,
 caseZero,
 caseSucc,
 pairFst,
 pairSnd,
 freeN,
 parity,
 valueGuard,
 outsideImage,
 fibreCover,
 valueClash,
 guardsClash,
 alternatives]), enabled or not
checker: the extended library's search, directed by the enabled roots in table order (step A4); exact for the table at an input where every enabled root's search is (guardAtom, guardProjAtom, guardProj, fail, guardJoint, letFree, valueGuard, outsideImage, fibreCover; valueClash, guardsClash and alternatives where no guard is shared out between two unknowns or that search ended, step M9; freeN where every peeled body has at most two leading atoms, step A5); a reply names the enabled searches not exact at its input
read from the graph's record: Cleap.Bridge.R1Tests.qr.env, Cleap.Bridge.R1Tests.qr.real (the joint readers are not rebuilt)
witness: Cleap.Bridge.R1Tests.qr.witness?, from the source's selection law, which does not apply to this body (it reads `let y := free; atoms; R` over one private number, or over two that no atom relates); generates nothing, so Cleap.Bridge.R1Tests.qr.witness?_complete is not emitted
claims: Cleap.Bridge.R1Tests.qr.negSound (negSound), Cleap.Bridge.R1Tests.qr.negCoversRules (coversRules), registered against Cleap.Bridge.R1Tests.qr.negSpec, about the run Cleap.Bridge.R1Tests.qr.negRun; refComplete is not registered (not proved for this table)
added: [Cleap.Bridge.R1Tests.qr.negChecker,
 Cleap.Bridge.R1Tests.qr.negQuery,
 Cleap.Bridge.R1Tests.qr.negTable,
 Cleap.Bridge.R1Tests.qr.negSpec,
 Cleap.Bridge.R1Tests.qr.negRules,
 Cleap.Bridge.R1Tests.qr.negRun,
 Cleap.Bridge.R1Tests.qr.negSound,
 Cleap.Bridge.R1Tests.qr.negCoversRules,
 Cleap.Bridge.R1Tests.qr.reply,
 Cleap.Bridge.R1Tests.qr.replyAny,
 Cleap.Bridge.R1Tests.qr.witness?]
---
info: registration: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: recorded 11, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.R1Tests.qr.negChecker (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.R1Tests.qr.negCoversRules (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.R1Tests.qr.negQuery (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.R1Tests.qr.negRules (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.R1Tests.qr.negRun (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.R1Tests.qr.negSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.R1Tests.qr.negSpec (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.R1Tests.qr.negTable (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.R1Tests.qr.reply (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.R1Tests.qr.replyAny (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.R1Tests.qr.witness? (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table qr rules [guardAtom, guardProjAtom]

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicNegShow`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 0 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicNegShow in
#logic_neg_show qa.reply req07 round1

/--
info: certified: no result at this input, by the rule guardProjAtom (tree guardProjAtom; witnessed at the canonical valuation of the input)
cuts of the round, beside the outcome: none
---
info: registration: command `Cleap.Bridge.NegTableGen.elabLogicNegShow`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Bridge.NegTableGen.elabLogicNegShow in
#logic_neg_show qa.reply req07 round1

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.R1Tests.swapped_not_indexed' depends on axioms: [propext]
-/
#guard_msgs in #print axioms swapped_not_indexed
/--
info: 'Cleap.Bridge.R1Tests.t2_typing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t2_typing
/--
info: 'Cleap.Bridge.R1Tests.t3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t3
/--
info: 'Cleap.Bridge.R1Tests.t6_direct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t6_direct

end Cleap.Bridge.R1Tests
