import Cleap.Bridge.M2Client
import Cleap.Bridge.M1Client
import Cleap.Bridge.ClientView
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.M2Tests: the milestone of two public endpoints (step M2)

doc/TASK-M2.md. The client is `Cleap/Bridge/M2Client.lean`; this module states F1 to F5 over it and
runs T1 to T8.

* **T1 (M2.0).** Before M2 the negative table refused `between` ("number graph has no record"); the
  number route now writes a selection record for every non-empty selection (step R4.1; until then
  only for two or more public numbers with a private unknown): two public numbers and no private
  unknown are accepted.
* **F1 (M2.1).** The generated positive statements, by name.
* **F2 (M2.3).** A result exists iff `lo ≤ hi`; the certified absence at `(3, 1)`.
* **F3 (M2.3).** At `(1, 3)`: 0 and 4 excluded; 1, 2, 3 covered.
* **F4 (M2.4).** `between` and `between'`: the same user graph, the same body, the same replies.
* **F5 (M2.5).** The zero-budget replies have the full run's outcomes, and a budget cut.
* **T2.** `(2, 2)`: a singleton; 2 covered; 1 and 3 excluded.
* **T3.** `(3, 1)`: absence certified; `value (3, 1) 2` answered through the conversion.
* **T4.** N7: the public binders named out of order are normalised to source order (pinned); the
  query with the endpoints exchanged in the source is another graph, differing at `(1, 2)`.
* **T5.** The mutant returning `lo`: its graph at `(1, 3)` lacks 2, which `between`'s has.
* **T6.** N9: a request about another query's record is refused by its type.
* **T7.** M1's client and tests are unchanged (they build, byte-identical: checked by `git diff`).
* **T8.** The replies at `(1, 3)`, `(2, 2)`, `(3, 1)` through `#logic_neg_show`, verbatim (also in
  REPORT-M2).
* **Registration, rollback, client view** for everything the client's commands emit.
-/

open Cleap.Std (N)
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom ifaceN)
open Cleap.Bridge (scalarView defaultSchedule)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M2Client

namespace Cleap.Bridge.M2Tests

/-! ## F1: the positive side, generated (N2) -/

example : type_of% @between.graph_iff = ∀ (lo hi v : Nat),
    selGraph between.sel between.body (Val.ofNat lo, Val.ofNat hi, ()) (Val.ofNat v) ↔
      lo ≤ v ∧ v ≤ hi := rfl
/--
info: between.soundAtRead : ∀ (lo hi : Nat) (σ : Valuation) (v : Val Source.Ty.nat),
  PVal.gval (σ (KicsLean.ID.prog [0])) = Val.ofNat lo →
    PVal.gval (σ (KicsLean.ID.prog [1])) = Val.ofNat hi →
      CandRep between.ctx between.L scalarView σ v → ∃ n, v = Val.ofNat n ∧ lo ≤ n ∧ n ≤ hi
-/
#guard_msgs in
#check @between.soundAtRead
/--
info: between.coversAtRead : ∀ (lo hi v : Nat),
  lo ≤ v ∧ v ≤ hi →
    ∃ σ,
      Dom between.ctx (ifaceN between.pubs) σ ∧
        σ (KicsLean.ID.prog [0]) = KicsLean.num lo ∧
          σ (KicsLean.ID.prog [1]) = KicsLean.num hi ∧
            LateRep between.ctx defaultSchedule between.L scalarView σ (Val.ofNat v)
-/
#guard_msgs in
#check @between.coversAtRead

/-! ## F2: existence iff `lo ≤ hi` (N3); the certified absence (N4) -/

/-- **F2, existence**: a result exists at `(lo, hi)` exactly when `lo ≤ hi`, with `lo` as witness. -/
theorem exists_iff (lo hi : Nat) :
    (∃ v, Total v ∧ Derives (Inp.env (between.input lo hi)) between.body v) ↔ lo ≤ hi :=
  ⟨fun ⟨v, hv, hd⟩ => by
    obtain ⟨n, rfl⟩ := hv.exists_ofNat
    have h := (between.graph_iff lo hi n).mp ⟨hv, hd⟩
    exact Nat.le_trans h.1 h.2,
   fun h => ⟨.ofNat lo, Total.ofNat lo, ((between.graph_iff lo hi lo).mpr ⟨Nat.le_refl lo, h⟩).2⟩⟩

/-- **F2, the replies**: a witnessed result at `(1, 3)`, a certified absence at `(3, 1)` by the joint
contradiction under the private binding. -/
theorem f2 : (between.replyAny at13 full).outcome.status = .hasResult (.ofNat 1) .generated ∧
    (between.replyAny at31 full).outcome.status = .absent (.inl (.letFree .guardJoint)) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## F3: at `(1, 3)`, 0 and 4 excluded, 1, 2, 3 covered (N5) -/

theorem f3 : (between.reply at13v0 full).outcome.status = .certified (.inr .valueGuard) .notAsked ∧
    (between.reply at13v4 full).outcome.status = .certified (.inr .valueGuard) .notAsked ∧
    Cleap.Bridge.ValRule.libXV.scope (.inr .valueGuard) = .valueExcluded :=
  ⟨by decide +kernel, by decide +kernel, rfl⟩

example := between.coversAtRead 1 3 1 (by decide)
example := between.coversAtRead 1 3 2 (by decide)
example := between.coversAtRead 1 3 3 (by decide)


/-! ## F4: placement decides nothing (N6) -/

/-- **F4**: the two queries have the same user graph at every input, and the same opened body. -/
theorem f4 : (∀ u v, selGraph between.sel between.body u v ↔ selGraph between'.sel between'.body u v) ∧
    between'.body = between.body :=
  ⟨fun _ _ => Iff.rfl, rfl⟩

/-- The selections differ (the second public binder's gap counts the private binder before it):
only their types are read by the graph. -/
example : between'.sel ≠ between.sel := by decide

def full' : RunReport between'.ctx between'.L := ⟨0, defaultSchedule, 2⟩

/-- The same replies (status, hence text) at the three inputs. -/
theorem f4_replies :
    (between'.replyAny (Request.any (between'.input 3 1)) full').outcome.status =
      (between.replyAny at31 full).outcome.status ∧
    (between'.reply (Request.value (between'.input 1 3) (.ofNat 4)) full').outcome.status =
      (between.reply at13v4 full).outcome.status ∧
    (between'.reply (Request.value (between'.input 2 2) (.ofNat 1)) full').outcome.status =
      (between.reply at22v1 full).outcome.status :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## F5: no budget (N8) -/

theorem f5 : (between.replyAny at31 zero).outcome = (between.replyAny at31 full).outcome ∧
    (between.replyAny at13 zero).outcome = (between.replyAny at13 full).outcome :=
  ⟨rfl, rfl⟩

/-! ## T2: equal endpoints -/

example (v : Nat) : selGraph between.sel between.body (.ofNat 2, .ofNat 2, ()) (.ofNat v) ↔ v = 2 :=
  (between.graph_iff 2 2 v).trans ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => h ▸ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
example := between.coversAtRead 2 2 2 (by decide)
theorem t2 : (between.replyAny at22 full).outcome.status = .hasResult (.ofNat 2) .generated ∧
    (between.reply at22v1 full).outcome.status = .certified (.inr .valueGuard) .notAsked ∧
    (between.reply at22v3 full).outcome.status = .certified (.inr .valueGuard) .notAsked :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## T3: absence at `(3, 1)`, and a value request through the conversion -/

theorem t3 : ((between.replyAny at31 full).toValue at31v2 rfl).map (·.outcome.status) =
    some (.certified (.inl (.letFree .guardJoint)) .notAsked) ∧
    (between.reply at31v2 full).outcome.status = .certified (.inl (.letFree .guardJoint)) .notAsked :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## T4: swapped endpoints (N7) -/

@[logic] def betweenN7 : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> y

/--
info: #logic_graph Cleap.Bridge.M2Tests.betweenN7: public inputs lo : N, hi : N (in this order); private bindings: free y
observation: the result, of type N
betweenN7.graph: the graph, relating each public input to the results it admits
betweenN7.graph_iff: at the input lo, hi, the number v is in the graph exactly when lo ≤ v ∧ v ≤ hi (on numbers: the private unknown is the result, removed by the one-point rule)
betweenN7.exists_iff: at the input lo, hi, a result exists exactly when lo ≤ hi (the selection law: the guards at the lower endpoint of the private unknown's interval); betweenN7.endpoint_mem: there the result lo is one
-/
#guard_msgs in
#logic_graph betweenN7 public hi lo

/-- The public binders named out of order are taken in source order: the same graph as `between`. -/
example : betweenN7.sel = between.sel ∧ betweenN7.body = between.body := ⟨rfl, rfl⟩

/-- The query with the endpoints exchanged in the source. -/
@[logic] def swapped : N :=
  let hi : N := free; let lo : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> y

#guard_msgs (drop info) in
#logic_graph swapped public hi lo

/-- **N7**: another graph; at `(1, 2)` (first public binder 1, second 2), `between` has 1 and
`swapped` has nothing. -/
theorem t4 : selGraph between.sel between.body (.ofNat 1, .ofNat 2, ()) (.ofNat 1) ∧
    ∀ v, ¬ selGraph swapped.sel swapped.body (.ofNat 1, .ofNat 2, ()) v := by
  refine ⟨(between.graph_iff 1 2 1).mpr (by decide), fun v hv => ?_⟩
  obtain ⟨n, rfl⟩ := hv.1.exists_ofNat
  have h := (swapped.graph_iff 1 2 n).mp hv
  omega

/-! ## T5: the mutant returning `lo` -/

@[logic] def mutLo : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> lo

/--
info: #logic_graph Cleap.Bridge.M2Tests.mutLo: public inputs lo : N, hi : N (in this order); private bindings: free y
observation: the result, of type N
mutLo.graph: the graph, relating each public input to the results it admits
mutLo.graph_iff: at the input lo, hi, the result v is in the graph exactly when ∃ y, lo ≤ y ∧ y ≤ hi ∧ v = Val.ofNat lo (the existential form: the private unknown is not the result, so it stays quantified)
-/
#guard_msgs in
#logic_graph mutLo public lo hi

/-- **T5**: at `(1, 3)` the mutant's graph lacks 2 (its only result is `lo`), which `between`'s
graph has: `between`'s claims refuse the mutant there. -/
theorem t5 : ¬ selGraph mutLo.sel mutLo.body (.ofNat 1, .ofNat 3, ()) (.ofNat 2) ∧
    selGraph between.sel between.body (.ofNat 1, .ofNat 3, ()) (.ofNat 2) := by
  refine ⟨fun h => ?_, (between.graph_iff 1 3 2).mpr (by decide)⟩
  obtain ⟨_, _, _, hv⟩ := (mutLo.graph_iff 1 3 (.ofNat 2)).mp h
  exact absurd hv (by decide)

/-! ## T6: a request about another query's record (N9) -/

/--
error: Application type mismatch: The argument
  Request.any (Val.ofNat 2)
has type
  AnyRequest M1Client.bounded.negQuery.body
but is expected to have type
  AnyRequest between.negQuery.body
in the application
  between.replyAny (Request.any (Val.ofNat 2))
-/
#guard_msgs in
example : True :=
  let _ := between.replyAny (Request.any (.ofNat 2) : AnyRequest Cleap.Bridge.M1Client.bounded.negQuery.body) full
  trivial

/-! ## T1: two public numbers and no private unknown, accepted since step R4.1 -/

@[logic] def noPriv : N := let lo : N := free; let hi : N := free; atom!(lo ≤ hi) &> hi

#guard_msgs (drop info) in
#logic_graph noPriv public lo hi

#guard_msgs (drop info) in
#logic_neg_table noPriv rules [letFree]

/-! ## T8: the replies, verbatim -/

/--
info: has a result: 1 (a witness generated from the source's selection law: the result at the lower endpoint of the private unknown's interval; checked: a total value derived at the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show between.replyAny at13 full
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 0 of the private unknown fails guard 1: lo ≤ y (1 ≤ 0) is false
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show between.reply at13v0 full
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 4 of the private unknown fails guard 2: y ≤ hi (4 ≤ 3) is false
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show between.reply at13v4 full
/--
info: has a result: 2 (a witness generated from the source's selection law: the result at the lower endpoint of the private unknown's interval; checked: a total value derived at the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show between.replyAny at22 full
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 1 of the private unknown fails guard 1: lo ≤ y (2 ≤ 1) is false
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show between.reply at22v1 full
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 3 of the private unknown fails guard 2: y ≤ hi (3 ≤ 2) is false
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show between.reply at22v3 full
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); every total output excluded); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show between.replyAny at31 full
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show between.reply at31v2 full
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); every total output excluded); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: budget cut at stage 0
-/
#guard_msgs in
#logic_neg_show between.replyAny at31 zero

/-! ## Registration, rollback, client view -/

@[logic] def regS : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> y

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 12 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regS public lo hi

#guard_msgs (drop info) in
#logic_graph regS public lo hi

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 14 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regS rules [letFree]

/--
info: #logic_neg_table Cleap.Bridge.M2Tests.regS: rules [letFree] (declared roots; the specification's negative evidence is "an admissible certificate whose root is in the table holds at the input")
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
read from the graph's record: the selection Cleap.Bridge.M2Tests.regS.pubs and the opened body Cleap.Bridge.M2Tests.regS.body (the query is built from them, NegQuery.ofNumSel: each public value on its root, the environment the positive side's)
witness: Cleap.Bridge.M2Tests.regS.witness?, generated from the source's selection law (the result at the lower endpoint of the private unknown's interval, checked), passed to Cleap.Bridge.M2Tests.regS.replyAny after a supplied one; Cleap.Bridge.M2Tests.regS.witness?_complete: at a total input it returns nothing exactly when there is no result; readable, on the same selection: regS.exists_iff, regS.endpoint_mem
claims: Cleap.Bridge.M2Tests.regS.negSound (negSound), Cleap.Bridge.M2Tests.regS.negCoversRules (coversRules), registered against Cleap.Bridge.M2Tests.regS.negSpec, about the run Cleap.Bridge.M2Tests.regS.negRun; refComplete is not registered (not proved for this table)
added: [Cleap.Bridge.M2Tests.regS.negChecker,
 Cleap.Bridge.M2Tests.regS.negQuery,
 Cleap.Bridge.M2Tests.regS.negTable,
 Cleap.Bridge.M2Tests.regS.negSpec,
 Cleap.Bridge.M2Tests.regS.negRules,
 Cleap.Bridge.M2Tests.regS.negRun,
 Cleap.Bridge.M2Tests.regS.negSound,
 Cleap.Bridge.M2Tests.regS.negCoversRules,
 Cleap.Bridge.M2Tests.regS.reply,
 Cleap.Bridge.M2Tests.regS.replyAny,
 Cleap.Bridge.M2Tests.regS.witness?,
 Cleap.Bridge.M2Tests.regS.witness?_complete,
 Cleap.Bridge.M2Tests.regS.input,
 Cleap.Bridge.M2Tests.regS.input_env]
---
info: registration: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: recorded 14, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.M2Tests.regS.input (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.M2Tests.regS.input_env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.negChecker (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.negCoversRules (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.negQuery (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.negRules (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.negRun (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.negSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.negSpec (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.negTable (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.reply (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.replyAny (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.witness? (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.M2Tests.regS.witness?_complete (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regS rules [letFree]

/-- info: client view of `Cleap.Bridge.M2Client.between`: exactly the 34 expected lines -/
#guard_msgs in
#client_expect Cleap.Bridge.M2Client.between [
  "decl Cleap.Bridge.M2Client.between.body by `#logic_graph`",
  "decl Cleap.Bridge.M2Client.between.cmpAt by `#logic_graph_covers`",
  "decl Cleap.Bridge.M2Client.between.cmpF by `#logic_graph_covers`",
  "decl Cleap.Bridge.M2Client.between.coversAt by `#logic_graph_covers`",
  "decl Cleap.Bridge.M2Client.between.coversAtRead by `#logic_graph_covers`",
  "decl Cleap.Bridge.M2Client.between.endpoint_mem by `#logic_graph`",
  "decl Cleap.Bridge.M2Client.between.exists_iff by `#logic_graph`",
  "decl Cleap.Bridge.M2Client.between.graph by `#logic_graph`",
  "decl Cleap.Bridge.M2Client.between.graphCovers by `#logic_graph_covers`",
  "decl Cleap.Bridge.M2Client.between.graphSound by `#logic_graph_sound`",
  "decl Cleap.Bridge.M2Client.between.graph_iff by `#logic_graph`",
  "decl Cleap.Bridge.M2Client.between.input by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.input_env by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.negChecker by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.negCoversRules by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.negQuery by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.negRules by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.negRun by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.negSound by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.negSpec by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.negTable by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.opened by `#logic_graph`",
  "decl Cleap.Bridge.M2Client.between.pubs by `#logic_graph`",
  "decl Cleap.Bridge.M2Client.between.pubsNodup by `#logic_graph`",
  "decl Cleap.Bridge.M2Client.between.pubsTyped by `#logic_graph`",
  "decl Cleap.Bridge.M2Client.between.reply by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.replyAny by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.sel by `#logic_graph`",
  "decl Cleap.Bridge.M2Client.between.snd by `#logic_graph_sound`",
  "decl Cleap.Bridge.M2Client.between.sndAt by `#logic_graph_sound`",
  "decl Cleap.Bridge.M2Client.between.soundAt by `#logic_graph_sound`",
  "decl Cleap.Bridge.M2Client.between.soundAtRead by `#logic_graph_sound`",
  "decl Cleap.Bridge.M2Client.between.witness? by `#logic_neg_table`",
  "decl Cleap.Bridge.M2Client.between.witness?_complete by `#logic_neg_table`"]

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M2Tests.exists_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms exists_iff
/--
info: 'Cleap.Bridge.M2Tests.f2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms f2
/--
info: 'Cleap.Bridge.M2Tests.f3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms f3
/--
info: 'Cleap.Bridge.M2Tests.f4_replies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms f4_replies
/--
info: 'Cleap.Bridge.M2Tests.t4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t4
/--
info: 'Cleap.Bridge.M2Client.between.negSound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.M2Client.between.negSound
/--
info: 'Cleap.Bridge.M2Client.between.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.M2Client.between.coversAtRead

end Cleap.Bridge.M2Tests
