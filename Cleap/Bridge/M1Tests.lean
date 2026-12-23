import Cleap.Bridge.M1Client
import Cleap.Bridge.ClientView
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.M1Tests: the milestone query's tests (step M1)

doc/TASK-M1.md. The client is `Cleap/Bridge/M1Client.lean`; this module states F1 to F5 over it and
runs T1 to T6.

* **T1 (M1.0).** Before M1 the negative table refused every number query ("no public pair graph");
  the number route now writes a graph record for every non-empty selection (step R4.1), so the
  other shapes M1 refused by name (`second`, `twoPub`) are accepted (their tests: `R4Tests`).
* **F1 (M1.1).** The four generated statements, by name.
* **F2 (M1.2).** 2 and 3 covered at 2; no one valuation represents both (`no_common`).
* **F3 (M1.3).** The certified absence at 4, with its tree.
* **F4 (M1.4).** At 3: `v = 3`; 3 covered; 2 and 4 excluded.
* **F5 (M1.5).** The zero-budget reply at 4 has the full run's outcome, and its cuts are the
  report's, a budget cut; that run has no answers.
* **T2, T3.** Mutants: the input returned; a fresh second unknown returned.
* **T4.** The neighbour `y ≤ 4` at 4: no rule applies, and 4 is a result.
* **T5.** The negative query is the positive graph's (body, interface, context): a negative side
  pointed at another query's record fails these.
* **T6.** The three inputs through `#logic_neg_show`, verbatim (also in REPORT-M1).
* **Registration, rollback, client view** for everything the client's commands emit.
-/

open Cleap.Std (N)
open KicsLean (Valuation Supply)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom iface numGraph)
open Cleap.Bridge (scalarView defaultSchedule)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M1Client

namespace Cleap.Bridge.M1Tests

/-! ## F1: the positive side, generated (N2) -/

example : type_of% @bounded.graph_iff = ∀ (x v : Nat),
    selGraph bounded.sel bounded.body (Val.ofNat x, ()) (Val.ofNat v) ↔ x ≤ v ∧ v ≤ 3 := rfl
example : type_of% @bounded.soundAtRead = ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog bounded.pub)) = Val.ofNat x → CandRep bounded.ctx bounded.L scalarView σ v →
      ∃ n, v = Val.ofNat n ∧ (x ≤ n ∧ n ≤ 3) := rfl
example : type_of% @bounded.coversAtRead = ∀ (x v : Nat), x ≤ v ∧ v ≤ 3 →
    ∃ σ, Dom bounded.ctx (iface bounded.pub) σ ∧ σ (.prog bounded.pub) = KicsLean.num x ∧
      LateRep bounded.ctx defaultSchedule bounded.L scalarView σ (Val.ofNat v) := rfl
example : type_of% @bounded.soundAt = ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog bounded.pub)) = Val.ofNat x → CandRep bounded.ctx bounded.L scalarView σ v →
      numGraph bounded.body x v := rfl

/-! ## F2: at 2, two answers by two witnesses (N3) -/

theorem bounded_val (σ : Valuation) (n : Nat) (w : N)
    (h : KicsLean.BranchTerm.semA σ (bounded.L n Supply.root) = .value w) :
    ∃ b, KicsLean.N.L.semA σ
        (KicsLean.NonDet.hole (Cleap.Supply.idAt 1 Supply.root) : Cleap.Std.N.L).toRef = .value b ∧
      w = Cleap.Std.N.L.ofVal b := by
  obtain ⟨b, hb, rfl⟩ := Cleap.Bridge.PairRoute.value_toRef h
  refine ⟨b, ?_, rfl⟩
  simp only [bounded.L, _root_.Bool.L.toRef_ofRef] at hb
  rw [Cleap.Bridge.PairGenRules.toRef_ensureL, KicsLean.ensureL_semA] at hb
  · split at hb
    · rw [Cleap.Bridge.PairGenRules.toRef_ensureL, KicsLean.ensureL_semA] at hb
      · split at hb <;> first | exact hb | cases hb
      · exact KicsLean.linAtom_holeFree _ _ _ _
    all_goals cases hb
  · exact KicsLean.linAtom_holeFree _ _ _ _

/-- A represented value is the meaning of the hole on `y`'s root at that valuation. -/
theorem candRep_val {σ : Valuation} {v : Val .nat}
    (h : CandRep bounded.ctx bounded.L scalarView σ v) :
    ∃ b, KicsLean.N.L.semA σ
        (KicsLean.NonDet.hole (Cleap.Supply.idAt 1 Supply.root) : Cleap.Std.N.L).toRef = .value b ∧
      v = Val.ofNat b := by
  obtain ⟨_, _, _, c, w, hc, hH, hI, hv⟩ := h
  obtain ⟨b, hb, rfl⟩ :=
    bounded_val σ _ w (KicsLean.searchP_sound _ (bounded.good _) (bounded.typed _) hc hH hI)
  refine ⟨b, hb, ?_⟩
  cases hv
  exact Cleap.Bridge.PairRoute.enc_ofVal b

/-- One valuation represents at most one value. -/
theorem rep_unique {σ : Valuation} {v₁ v₂ : Val .nat}
    (h₁ : CandRep bounded.ctx bounded.L scalarView σ v₁)
    (h₂ : CandRep bounded.ctx bounded.L scalarView σ v₂) : v₁ = v₂ := by
  obtain ⟨b₁, e₁, rfl⟩ := candRep_val h₁
  obtain ⟨b₂, e₂, rfl⟩ := candRep_val h₂
  rw [e₁] at e₂
  cases e₂
  rfl

theorem candRep_of_lateRep {sch : KicsLean.ISchedule} {σ : Valuation} {v : Val .nat}
    (h : LateRep bounded.ctx sch bounded.L scalarView σ v) :
    CandRep bounded.ctx bounded.L scalarView σ v := by
  obtain ⟨J, hJ⟩ := (h 0).1
  obtain ⟨c, hc, -, hH, b, hI, hv⟩ := hJ J (Nat.le_refl _)
  exact ⟨0, sch, J, c, b, hc, hH, hI, hv⟩

/-- **F2.** At 2, the outputs 2 and 3 are covered (generated), and no one valuation represents both:
the two coverings use two witnesses. -/
theorem f2 :
    (∃ σ, Dom bounded.ctx (iface bounded.pub) σ ∧ σ (.prog bounded.pub) = KicsLean.num 2 ∧
      LateRep bounded.ctx defaultSchedule bounded.L scalarView σ (Val.ofNat 2)) ∧
    (∃ σ, Dom bounded.ctx (iface bounded.pub) σ ∧ σ (.prog bounded.pub) = KicsLean.num 2 ∧
      LateRep bounded.ctx defaultSchedule bounded.L scalarView σ (Val.ofNat 3)) ∧
    ∀ σ, ¬ (LateRep bounded.ctx defaultSchedule bounded.L scalarView σ (Val.ofNat 2) ∧
      LateRep bounded.ctx defaultSchedule bounded.L scalarView σ (Val.ofNat 3)) :=
  ⟨bounded.coversAtRead 2 2 (by decide), bounded.coversAtRead 2 3 (by decide),
    fun _ ⟨h₂, h₃⟩ => absurd (rep_unique (candRep_of_lateRep h₂) (candRep_of_lateRep h₃)) (by decide)⟩

/-- **N3** (step R3, T1). At 2, the absence request answers "has a result", with the witness 2;
the value request for 4 is certified excluded by the value guard; neither says "no result". -/
theorem n3 : (bounded.replyAny at2 full).outcome.status = .hasResult (.ofNat 2) .supplied ∧
    (bounded.reply at2v4 full).outcome.status = .certified (.inr .valueGuard) .notAsked := by
  decide +kernel

/-! ## F3: at 4, the certified absence (N4) -/

theorem f3 : (bounded.replyAny at4 full).outcome.status = .absent (.inl (.letFree .guardJoint)) := by
  decide +kernel

/-- The tree's root is the private binding's rule; the joint contradiction is its subproof. -/
example : Cleap.Bridge.AbsRules.Cert.roots (.letFree .guardJoint) = [.letFree, .guardJoint] := rfl

/-! ## F4: at 3, a singleton (N5) -/

theorem f4 : (∀ v, selGraph bounded.sel bounded.body (.ofNat 3, ()) (.ofNat v) ↔ v = 3) ∧
    (bounded.reply at3v2 full).outcome.status = .certified (.inr .valueGuard) .notAsked ∧
    (bounded.reply at3v4 full).outcome.status = .certified (.inr .valueGuard) .notAsked :=
  ⟨fun v => (bounded.graph_iff 3 v).trans
      ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => h ▸ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩,
    by decide +kernel, by decide +kernel⟩

/-! ## F5: no budget (N6) -/

/-- **F5.** The zero-budget reply at 4 has the full run's outcome; its cuts are the zero-budget
report's, which are not empty (a budget cut at stage 0), while the full run's round has none. -/
theorem f5 : (bounded.replyAny at4 zero).outcome = (bounded.replyAny at4 full).outcome ∧
    (bounded.replyAny at4 zero).cuts = [⟨.budget, 0, none⟩] ∧ (bounded.replyAny at4 full).cuts = [] :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- **N6, second half.** The zero-budget run has no answers: nothing negative follows from it (the
reply's outcome above does not depend on the run). -/
theorem zero_no_answers :
    (KicsLean.roundI bounded.ctx 0 (Cleap.Bridge.ISchedule.noNodes defaultSchedule) bounded.L 0).candidates.length
      = 0 := by
  decide +kernel

/-! ## T6: the three inputs through the generated reply, verbatim -/

/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 4 of the private unknown fails guard 2: y ≤ 3 (4 ≤ 3) is false
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show bounded.reply at2v4 full
/--
info: has a result: 2 (a supplied witness, checked: a total value derived at the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show bounded.replyAny at2 full
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); every total output excluded); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show bounded.replyAny at4 full
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 2 of the private unknown fails guard 1: x ≤ y (3 ≤ 2) is false
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show bounded.reply at3v2 full
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); every total output excluded); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: budget cut at stage 0
-/
#guard_msgs in
#logic_neg_show bounded.replyAny at4 zero

/-! ## T2: the mutant returning the input -/

@[logic] def mutX : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> atom!(y ≤ 3) &> x

/--
info: #logic_graph Cleap.Bridge.M1Tests.mutX: public input x : N; private bindings: free y
observation: the result, of type N
mutX.graph: the graph, relating each public input to the results it admits
mutX.graph_iff: at the input x, the result v is in the graph exactly when ∃ y, x ≤ y ∧ y ≤ 3 ∧ v = Val.ofNat x (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph mutX public x

/-- **T2.** At input 2 the output 3 is in `bounded`'s graph but not in the mutant's: `bounded`'s
readable graph and claims refuse it. -/
theorem t2 : selGraph bounded.sel bounded.body (.ofNat 2, ()) (.ofNat 3) ∧
    ¬ selGraph mutX.sel mutX.body (.ofNat 2, ()) (.ofNat 3) := by
  refine ⟨(bounded.graph_iff 2 3).mpr (by decide), fun h => ?_⟩
  obtain ⟨_, _, _, h⟩ := (mutX.graph_iff 2 (Val.ofNat 3)).mp h
  exact absurd h (by decide)

/-! ## T3: a fresh second unknown returned -/

@[logic] def mutZ : N :=
  let x : N := free; let y : N := free; let z : N := free; atom!(x ≤ y) &> atom!(y ≤ 3) &> z

/--
info: #logic_graph Cleap.Bridge.M1Tests.mutZ: public input x : N; private bindings: free y, z
observation: the result, of type N
mutZ.graph: the graph, relating each public input to the results it admits
mutZ.graph_iff: at the input x, the number v is in the graph exactly when ∃ y z, x ≤ y ∧ y ≤ 3 ∧ v = z (on numbers: nested existentials in binding order, one per private binder: y, z; step G9.1)
-/
#guard_msgs in
#logic_graph mutZ public x

#guard_msgs (drop info) in
#logic_graph_sound mutZ

/-- **T3.** The closed claim (`mutZ.soundAt`) is generated; the public statement `x ≤ v ∧ v ≤ 3`
fails at input 2, output 7: 7 is in the mutant's graph. -/
theorem t3 : numGraph mutZ.body 2 (Val.ofNat 7) ∧ ¬ (2 ≤ 7 ∧ 7 ≤ 3) :=
  ⟨⟨Total.ofNat 7, Cleap.Bridge.GraphRead.free_back (w := Val.ofNat 2)
    (Cleap.Bridge.GraphRead.free_back (w := Val.ofNat 7)
      (.guard (.atom rfl rfl) (.guard (.atom rfl rfl) (Derives.var (Cleap.Source.Le.refl _)))))⟩,
    by decide⟩

/-! ## T4: the neighbour `y ≤ 4` at 4 -/

@[logic] def nb : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> atom!(y ≤ 4) &> y

#guard_msgs (drop info) in
#logic_graph nb public x
#guard_msgs (drop info) in
#logic_graph_covers nb
#guard_msgs (drop info) in
#logic_neg_table nb rules [guardAtom, letFree]

def nbFull : RunReport nb.ctx nb.L := ⟨0, defaultSchedule, 2⟩
def nb4 : Request nb.negQuery.body := .make (.ofNat 4) (.ofNat 4)

/-- **T4.** At 4 no rule applies, and 4 is a result: the reply gives the private unknown (since step
M6.1; until then "no rule applies"), and it is covered. -/
theorem t4 : (nb.reply nb4 nbFull).outcome.status = .hasResult 4 [4] ∧
    ∃ σ, Dom nb.ctx (iface nb.pub) σ ∧ σ (.prog nb.pub) = KicsLean.num 4 ∧
      LateRep nb.ctx defaultSchedule nb.L scalarView σ (Val.ofNat 4) :=
  ⟨by decide +kernel, nb.coversAtRead 4 4 (by decide)⟩

/-! ## T5: one graph record (N8) -/

/-- **T5.** The negative query is the positive graph's: its body, interface and context are the
graph's by `rfl`. A negative side pointed at another query's record fails these: the neighbour's
body differs. -/
theorem t5 : bounded.negQuery.body = bounded.body ∧ bounded.negQuery.X = iface bounded.pub ∧
    bounded.negQuery.S = bounded.ctx ∧ nb.negQuery.body ≠ bounded.body := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  have h1 : selGraph bounded.sel nb.body (.ofNat 4, ()) (.ofNat 4) := (nb.graph_iff 4 4).mpr (by decide)
  have h2 : selGraph bounded.sel bounded.body (.ofNat 4, ()) (.ofNat 4) := by
    rw [← show nb.negQuery.body = bounded.body from h]; exact h1
  exact absurd ((bounded.graph_iff 4 4).mp h2) (by decide)

/-! ## T1: other number shapes, accepted since step R4.1 (S1; their tests are in `R4Tests`) -/

@[logic] def second : N := let a : N := free; let x : N := free; atom!(a ≤ x) &> x

#guard_msgs (drop info) in
#logic_graph second public x

#guard_msgs (drop info) in
#logic_neg_table second rules [letFree]

@[logic] def twoPub : N := let x : N := free; let w : N := free; atom!(x ≤ w) &> w

#guard_msgs (drop info) in
#logic_graph twoPub public x w

#guard_msgs (drop info) in
#logic_neg_table twoPub rules [letFree]

/-- One record: the negative query of each is its positive graph's. -/
example : second.negQuery.body = second.body ∧ twoPub.negQuery.body = twoPub.body := ⟨rfl, rfl⟩

/-! ## Registration, rollback, client view -/

@[logic] def regB : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> atom!(y ≤ 5) &> y

/--
error: #logic_neg_table: `Cleap.Bridge.M1Tests.regB` has no graph: run `#logic_graph Cleap.Bridge.M1Tests.regB public …` first (the negative request reads one public pair, the route of step G4, or one public number, step M1)
-/
#guard_msgs in
#logic_neg_table regB rules [letFree]

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 15 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regB public x

#guard_msgs (drop info) in
#logic_graph regB public x

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 14 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regB rules [letFree]

/--
info: #logic_neg_table Cleap.Bridge.M1Tests.regB: rules [letFree] (declared roots; the specification's negative evidence is "an admissible certificate whose root is in the table holds at the input")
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
read from the graph's record: the selection Cleap.Bridge.M1Tests.regB.pubs and the opened body Cleap.Bridge.M1Tests.regB.body (the query is built from them, NegQuery.ofNumSel: each public value on its root, the environment the positive side's)
witness: Cleap.Bridge.M1Tests.regB.witness?, generated from the source's selection law (the result at the lower endpoint of the private unknown's interval, checked), passed to Cleap.Bridge.M1Tests.regB.replyAny after a supplied one; Cleap.Bridge.M1Tests.regB.witness?_complete: at a total input it returns nothing exactly when there is no result; readable, on the same selection: regB.exists_iff, regB.endpoint_mem
claims: Cleap.Bridge.M1Tests.regB.negSound (negSound), Cleap.Bridge.M1Tests.regB.negCoversRules (coversRules), registered against Cleap.Bridge.M1Tests.regB.negSpec, about the run Cleap.Bridge.M1Tests.regB.negRun; refComplete is not registered (not proved for this table)
added: [Cleap.Bridge.M1Tests.regB.negChecker,
 Cleap.Bridge.M1Tests.regB.negQuery,
 Cleap.Bridge.M1Tests.regB.negTable,
 Cleap.Bridge.M1Tests.regB.negSpec,
 Cleap.Bridge.M1Tests.regB.negRules,
 Cleap.Bridge.M1Tests.regB.negRun,
 Cleap.Bridge.M1Tests.regB.negSound,
 Cleap.Bridge.M1Tests.regB.negCoversRules,
 Cleap.Bridge.M1Tests.regB.reply,
 Cleap.Bridge.M1Tests.regB.replyAny,
 Cleap.Bridge.M1Tests.regB.witness?,
 Cleap.Bridge.M1Tests.regB.witness?_complete,
 Cleap.Bridge.M1Tests.regB.input,
 Cleap.Bridge.M1Tests.regB.input_env]
---
info: registration: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: recorded 14, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.M1Tests.regB.input (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.M1Tests.regB.input_env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.negChecker (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.negCoversRules (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.negQuery (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.negRules (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.negRun (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.negSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.negSpec (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.negTable (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.reply (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.replyAny (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.witness? (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M1Tests.regB.witness?_complete (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regB rules [letFree]

/-- info: client view of `Cleap.Bridge.M1Client.bounded`: exactly the 36 expected lines -/
#guard_msgs in
#client_expect Cleap.Bridge.M1Client.bounded [
  "decl Cleap.Bridge.M1Client.bounded.body by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.cmpAt by `#logic_graph_covers`",
  "decl Cleap.Bridge.M1Client.bounded.cmpF by `#logic_graph_covers`",
  "decl Cleap.Bridge.M1Client.bounded.coversAt by `#logic_graph_covers`",
  "decl Cleap.Bridge.M1Client.bounded.coversAtRead by `#logic_graph_covers`",
  "decl Cleap.Bridge.M1Client.bounded.endpoint_mem by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.exists_iff by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.graph by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.graphCovers by `#logic_graph_covers`",
  "decl Cleap.Bridge.M1Client.bounded.graphSound by `#logic_graph_sound`",
  "decl Cleap.Bridge.M1Client.bounded.graph_iff by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.input by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.input_env by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.negChecker by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.negCoversRules by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.negQuery by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.negRules by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.negRun by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.negSound by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.negSpec by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.negTable by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.opened by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.pub by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.pubTyped by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.pubs by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.pubsNodup by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.pubsTyped by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.reply by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.replyAny by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.sel by `#logic_graph`",
  "decl Cleap.Bridge.M1Client.bounded.snd by `#logic_graph_sound`",
  "decl Cleap.Bridge.M1Client.bounded.sndAt by `#logic_graph_sound`",
  "decl Cleap.Bridge.M1Client.bounded.soundAt by `#logic_graph_sound`",
  "decl Cleap.Bridge.M1Client.bounded.soundAtRead by `#logic_graph_sound`",
  "decl Cleap.Bridge.M1Client.bounded.witness? by `#logic_neg_table`",
  "decl Cleap.Bridge.M1Client.bounded.witness?_complete by `#logic_neg_table`"]

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M1Tests.f2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms f2
/--
info: 'Cleap.Bridge.M1Tests.f3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms f3
/--
info: 'Cleap.Bridge.M1Tests.f4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms f4
/--
info: 'Cleap.Bridge.M1Tests.f5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms f5
/--
info: 'Cleap.Bridge.M1Client.bounded.negSound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.M1Client.bounded.negSound
/--
info: 'Cleap.Bridge.M1Client.bounded.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.M1Client.bounded.coversAtRead

end Cleap.Bridge.M1Tests
