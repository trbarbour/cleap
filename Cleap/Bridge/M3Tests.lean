import Cleap.Bridge.M3Client
import Cleap.Bridge.M2Client
import Cleap.Bridge.ClientView
import Cleap.Bridge.E8Rollback
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Audit.RegistrationCheck

/-!
# Cleap.Bridge.M3Tests: the acceptance test with a result that isn't the private variable (step M3)

doc/TASK-M3.md. The client is `Cleap/Bridge/M3Client.lean`; this module states F1 to F5 over it and
runs T1 to T6.

* **T1 (M3.0).** What each command does on the query today (a copy, `shiftedP`), pinned: every
  command accepts it; nothing in a generator needed changing.
* **F1 (M3.1).** The generated positive statements, by name; the readable graph carries `1 ≤ v`.
* **F2 (M3.2).** A result exists iff `lo ≤ hi`, `lo + 1` a result; the generated witness at
  `(0, 3)`, `(1, 3)`, `(2, 2)`, labelled generated.
* **F3 (M3.3).** At `(0, 3)`: 0 excluded by the image (`outsideImage`), though the shifted bounds
  accept it; at `(1, 3)`: 5 excluded at its preimage 4 by `y ≤ hi` (`valueGuard`); 1 (at `lo = 0`),
  2, 3, 4 covered.
* **F4 (M3.4).** At `(3, 1)`: absence certified once by the joint contradiction; a value request
  answered through the conversion.
* **F5 (M3.5).** `shifted'`: the same graph, body and replies; with no budget the outcomes are the
  full run's, with the cut beside each.
* **T2.** A scratch readable graph without `1 ≤ v` accepts 0 at `(0, 3)`; the generated one doesn't.
* **T3.** The mutants returning `y` (M2's query) and `y + 2`: refused at `(1, 3)`, outputs 1 and 2.
* **T4.** `(2, 2)`: the singleton 3.
* **T5.** The replies at `(0, 3)`, `(1, 3)`, `(2, 2)`, `(3, 1)` for `any` and the values 0 and 5,
  verbatim (also in REPORT-M3).
* **T6.** M1's and M2's clients and tests are unchanged (checked by `git diff`).
* **N7, four things apart.** Membership (`graph_iff`), coverage (`coversAtRead`, under the schedule's
  assumptions), the two kinds of negative answer (`absent`, `certified`), and provenance
  (`.generated`) are each tested on their own; no test infers one from another.
-/

open Cleap.Std (N)
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom ifaceN)
open Cleap.Bridge (scalarView defaultSchedule)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M3Client

namespace Cleap.Bridge.M3Tests

/-! ## T1 (M3.0): every command on the query, pinned -/

@[logic] def shiftedP : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> N.succ y

/--
info: #logic_graph Cleap.Bridge.M3Tests.shiftedP: public inputs lo : N, hi : N (in this order); private bindings: free y
observation: the result, of type N
shiftedP.graph: the graph, relating each public input to the results it admits
shiftedP.graph_iff: at the input lo, hi, the number v is in the graph exactly when 1 ≤ v ∧ lo ≤ v - 1 ∧ v - 1 ≤ hi (on numbers: the result is the private unknown plus 1, removed by the shift law; the lower bound 1 ≤ v is part of the graph)
shiftedP.exists_iff: at the input lo, hi, a result exists exactly when lo ≤ hi (the selection law: the guards at the lower endpoint of the private unknown's interval); shiftedP.endpoint_mem: there the result lo + 1 is one
-/
#guard_msgs in
#logic_graph shiftedP public lo hi
/--
info: #logic_graph_sound Cleap.Bridge.M3Tests.shiftedP:
  shiftedP.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  shiftedP.soundAtRead: the same, read through shiftedP.graph_iff
-/
#guard_msgs in
#logic_graph_sound shiftedP
/--
info: #logic_graph_covers Cleap.Bridge.M3Tests.shiftedP at `Cleap.Bridge.defaultSchedule`:
  shiftedP.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  shiftedP.coversAtRead: the same, read through shiftedP.graph_iff
-/
#guard_msgs in
#logic_graph_covers shiftedP
#guard_msgs (drop info) in
#logic_neg_table shiftedP rules [guardAtom, letFree, valueGuard, outsideImage]

/-! ## F1 (M3.1): the positive side, generated (N2) -/

example : type_of% @shifted.graph_iff = ∀ (lo hi v : Nat),
    selGraph shifted.sel shifted.body (Val.ofNat lo, Val.ofNat hi, ()) (Val.ofNat v) ↔
      1 ≤ v ∧ lo ≤ v - 1 ∧ v - 1 ≤ hi := rfl
/--
info: shifted.soundAtRead : ∀ (lo hi : Nat) (σ : Valuation) (v : Val Source.Ty.nat),
  PVal.gval (σ (KicsLean.ID.prog [0])) = Val.ofNat lo →
    PVal.gval (σ (KicsLean.ID.prog [1])) = Val.ofNat hi →
      CandRep shifted.ctx shifted.L scalarView σ v → ∃ n, v = Val.ofNat n ∧ 1 ≤ n ∧ lo ≤ n - 1 ∧ n - 1 ≤ hi
-/
#guard_msgs in
#check @shifted.soundAtRead
/--
info: shifted.coversAtRead : ∀ (lo hi v : Nat),
  1 ≤ v ∧ lo ≤ v - 1 ∧ v - 1 ≤ hi →
    ∃ σ,
      Dom shifted.ctx (ifaceN shifted.pubs) σ ∧
        σ (KicsLean.ID.prog [0]) = KicsLean.num lo ∧
          σ (KicsLean.ID.prog [1]) = KicsLean.num hi ∧
            LateRep shifted.ctx defaultSchedule shifted.L scalarView σ (Val.ofNat v)
-/
#guard_msgs in
#check @shifted.coversAtRead

/-! ## F2 (M3.2): existence iff `lo ≤ hi`; the generated witness (N3) -/

/-- **F2, existence**: a result exists at `(lo, hi)` exactly when `lo ≤ hi`, with `lo + 1` a
result. -/
theorem exists_iff (lo hi : Nat) :
    (∃ v, Total v ∧ Derives (Inp.env (shifted.input lo hi)) shifted.body v) ↔ lo ≤ hi :=
  ⟨fun ⟨v, hv, hd⟩ => by
    obtain ⟨n, rfl⟩ := hv.exists_ofNat
    have h := (shifted.graph_iff lo hi n).mp ⟨hv, hd⟩
    exact Nat.le_trans h.2.1 h.2.2,
   fun h => ⟨.ofNat (lo + 1), Total.ofNat _,
     ((shifted.graph_iff lo hi (lo + 1)).mpr ⟨Nat.le_add_left 1 lo, by simp, by simpa using h⟩).2⟩⟩

/-- `lo + 1` is a result wherever one exists. -/
theorem lo_succ_mem (lo hi : Nat) (h : lo ≤ hi) :
    selGraph shifted.sel shifted.body (.ofNat lo, .ofNat hi, ()) (.ofNat (lo + 1)) :=
  (shifted.graph_iff lo hi (lo + 1)).mpr ⟨Nat.le_add_left 1 lo, by simp, by simpa using h⟩

/-- The generated witness returns nothing exactly where there is no result (generated: A3 of R4). -/
example := @shifted.witness?_complete

/-- **F2, the replies**: the generated witness `lo + 1`, labelled generated, at three inputs. -/
theorem f2 : (shifted.replyAny at03 full).outcome.status = .hasResult (.ofNat 1) .generated ∧
    (shifted.replyAny at13 full).outcome.status = .hasResult (.ofNat 2) .generated ∧
    (shifted.replyAny (Request.any (shifted.input 2 2)) full).outcome.status =
      .hasResult (.ofNat 3) .generated :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## F3 (M3.3): two exclusions, two reasons (N4, N5) -/

/-- **F3**: 0 at `(0, 3)` excluded by the image of the result; 5 at `(1, 3)` excluded by a guard
failing at its one preimage; two roots, two printed reasons. -/
theorem f3 : (shifted.reply at03v0 full).outcome.status = .certified (.inr .outsideImage) .notAsked ∧
    (shifted.reply at13v5 full).outcome.status = .certified (.inr .valueGuard) .notAsked ∧
    (Cleap.Bridge.ValRule.ValRoot.outsideImage ≠ .valueGuard) :=
  ⟨by decide +kernel, by decide +kernel, by decide⟩

/-- **N4**: at `lo = 0` the shifted bounds alone accept 0 (truncated subtraction): only the image's
`1 ≤ v` excludes it, and the reply's reason is the image. -/
theorem n4_bounds_admit_zero : 0 ≤ 0 - 1 ∧ 0 - 1 ≤ 3 ∧ ¬ 1 ≤ 0 := by decide

example := shifted.coversAtRead 0 3 1 (by decide)
example := shifted.coversAtRead 1 3 2 (by decide)
example := shifted.coversAtRead 1 3 3 (by decide)
example := shifted.coversAtRead 1 3 4 (by decide)

/-- Above `hi + 1` in general: no result. -/
theorem above (lo hi v : Nat) (h : hi + 1 < v) :
    ¬ selGraph shifted.sel shifted.body (.ofNat lo, .ofNat hi, ()) (.ofNat v) := fun hg => by
  have := ((shifted.graph_iff lo hi v).mp hg).2.2; omega

/-! ## F4 (M3.4): absence once, specialised to a value (N6) -/

theorem f4 : (shifted.replyAny at31 full).outcome.status = .absent (.inl (.letFree .guardJoint)) ∧
    ((shifted.replyAny at31 full).toValue at31v2 rfl).map (·.outcome.status) =
      some (.certified (.inl (.letFree .guardJoint)) .notAsked) ∧
    (shifted.reply at31v2 full).outcome.status = .certified (.inl (.letFree .guardJoint)) .notAsked :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## F5 (M3.5): the other placement; no budget (N8) -/

theorem f5_graph : (∀ u v, selGraph shifted.sel shifted.body u v ↔ selGraph shifted'.sel shifted'.body u v) ∧
    shifted'.body = shifted.body :=
  ⟨fun _ _ => Iff.rfl, rfl⟩

def full' : RunReport shifted'.ctx shifted'.L := ⟨0, defaultSchedule, 2⟩

theorem f5_replies :
    (shifted'.replyAny (Request.any (shifted'.input 1 3)) full').outcome.status =
      (shifted.replyAny at13 full).outcome.status ∧
    (shifted'.reply (Request.value (shifted'.input 0 3) (.ofNat 0)) full').outcome.status =
      (shifted.reply at03v0 full).outcome.status ∧
    (shifted'.reply (Request.value (shifted'.input 1 3) (.ofNat 5)) full').outcome.status =
      (shifted.reply at13v5 full).outcome.status ∧
    (shifted'.replyAny (Request.any (shifted'.input 3 1)) full').outcome.status =
      (shifted.replyAny at31 full).outcome.status :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **N8**: with no budget, N3, N4, N5 and N6 have the full run's outcomes. -/
theorem f5_zero : (shifted.replyAny at13 zero).outcome = (shifted.replyAny at13 full).outcome ∧
    (shifted.reply at03v0 zero).outcome = (shifted.reply at03v0 full).outcome ∧
    (shifted.reply at13v5 zero).outcome = (shifted.reply at13v5 full).outcome ∧
    (shifted.replyAny at31 zero).outcome = (shifted.replyAny at31 full).outcome :=
  ⟨rfl, rfl, rfl, rfl⟩

/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 4 of the private unknown fails guard 2: y ≤ hi (4 ≤ 3) is false
cuts of the round, beside the outcome: budget cut at stage 0
-/
#guard_msgs in
#logic_neg_show shifted.reply at13v5 zero
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); every total output excluded); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: budget cut at stage 0
-/
#guard_msgs in
#logic_neg_show shifted.replyAny at31 zero

/-! ## T2: a readable graph without `1 ≤ v` -/

/-- The scratch graph: the shifted bounds alone. -/
def scratch (lo hi v : Nat) : Prop := lo ≤ v - 1 ∧ v - 1 ≤ hi

theorem t2 : scratch 0 3 0 ∧ ¬ selGraph shifted.sel shifted.body (.ofNat 0, .ofNat 3, ()) (.ofNat 0) :=
  ⟨show 0 ≤ 0 - 1 ∧ 0 - 1 ≤ 3 by decide, fun h => absurd ((shifted.graph_iff 0 3 0).mp h).1 (by decide)⟩

/-! ## T3: the mutants returning `y` and `y + 2` -/

@[logic] def mutY2 : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> N.succ (N.succ y)

/--
info: #logic_graph Cleap.Bridge.M3Tests.mutY2: public inputs lo : N, hi : N (in this order); private bindings: free y
observation: the result, of type N
mutY2.graph: the graph, relating each public input to the results it admits
mutY2.graph_iff: at the input lo, hi, the number v is in the graph exactly when 2 ≤ v ∧ lo ≤ v - 2 ∧ v - 2 ≤ hi (on numbers: the result is the private unknown plus 2, removed by the shift law; the lower bound 2 ≤ v is part of the graph)
mutY2.exists_iff: at the input lo, hi, a result exists exactly when lo ≤ hi (the selection law: the guards at the lower endpoint of the private unknown's interval); mutY2.endpoint_mem: there the result lo + 2 is one
-/
#guard_msgs in
#logic_graph mutY2 public lo hi

/-- **T3**: at `(1, 3)` M2's query (returning `y`) has 1, which `shifted`'s graph lacks; the mutant
returning `y + 2` lacks 2, which `shifted`'s graph has: `shifted`'s claims refuse both there. -/
theorem t3 : selGraph Cleap.Bridge.M2Client.between.sel Cleap.Bridge.M2Client.between.body (.ofNat 1, .ofNat 3, ()) (.ofNat 1) ∧
    ¬ selGraph shifted.sel shifted.body (.ofNat 1, .ofNat 3, ()) (.ofNat 1) ∧
    ¬ selGraph mutY2.sel mutY2.body (.ofNat 1, .ofNat 3, ()) (.ofNat 2) ∧
    selGraph shifted.sel shifted.body (.ofNat 1, .ofNat 3, ()) (.ofNat 2) :=
  ⟨(Cleap.Bridge.M2Client.between.graph_iff 1 3 1).mpr (by decide),
   fun h => absurd ((shifted.graph_iff 1 3 1).mp h).2.1 (by decide),
   fun h => absurd ((mutY2.graph_iff 1 3 2).mp h) (by decide),
   (shifted.graph_iff 1 3 2).mpr (by decide)⟩

/-! ## T4: equal endpoints, the singleton 3 -/

example (v : Nat) : selGraph shifted.sel shifted.body (.ofNat 2, .ofNat 2, ()) (.ofNat v) ↔ v = 3 :=
  (shifted.graph_iff 2 2 v).trans (by omega)
example := shifted.coversAtRead 2 2 3 (by decide)
theorem t4 :
    (shifted.reply (Request.value (shifted.input 2 2) (.ofNat 2)) full).outcome.status =
      .certified (.inr .valueGuard) .notAsked ∧
    (shifted.reply (Request.value (shifted.input 2 2) (.ofNat 4)) full).outcome.status =
      .certified (.inr .valueGuard) .notAsked :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## T5: the replies, verbatim -/

/--
info: has a result: 1 (a witness generated from the source's selection law: the result at the lower endpoint of the private unknown's interval; checked: a total value derived at the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.replyAny (Request.any (shifted.input 0 3)) full
/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: every result at this input is at least 1
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.reply (Request.value (shifted.input 0 3) (.ofNat 0)) full
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 4 of the private unknown fails guard 2: y ≤ hi (4 ≤ 3) is false
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.reply (Request.value (shifted.input 0 3) (.ofNat 5)) full
/--
info: has a result: 2 (a witness generated from the source's selection law: the result at the lower endpoint of the private unknown's interval; checked: a total value derived at the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.replyAny (Request.any (shifted.input 1 3)) full
/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: every result at this input is at least 1
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.reply (Request.value (shifted.input 1 3) (.ofNat 0)) full
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 4 of the private unknown fails guard 2: y ≤ hi (4 ≤ 3) is false
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.reply (Request.value (shifted.input 1 3) (.ofNat 5)) full
/--
info: has a result: 3 (a witness generated from the source's selection law: the result at the lower endpoint of the private unknown's interval; checked: a total value derived at the input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.replyAny (Request.any (shifted.input 2 2)) full
/--
info: certified: this value is excluded, by the rule outsideImage (tree outsideImage; witnessed at the canonical valuation of the input)
reason: no preimage: every result at this input is at least 1
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.reply (Request.value (shifted.input 2 2) (.ofNat 0)) full
/--
info: certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input)
reason: the one preimage 4 of the private unknown fails guard 2: y ≤ hi (4 ≤ 2) is false
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.reply (Request.value (shifted.input 2 2) (.ofNat 5)) full
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); every total output excluded); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.replyAny (Request.any (shifted.input 3 1)) full
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.reply (Request.value (shifted.input 3 1) (.ofNat 0)) full
/--
info: certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show shifted.reply (Request.value (shifted.input 3 1) (.ofNat 5)) full

/-! ## Registration, rollback, client view -/

@[logic] def regSh : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> N.succ y

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraph`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 12 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraph in
#logic_graph regSh public lo hi

#guard_msgs (drop info) in
#logic_graph regSh public lo hi

/--
info: rollback: command `Cleap.Bridge.NegTableGen.elabLogicNegTable`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 14 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regSh rules [guardAtom, letFree, valueGuard, outsideImage]

#guard_msgs (drop info) in
#registration_check command Cleap.Bridge.NegTableGen.elabLogicNegTable in
#logic_neg_table regSh rules [guardAtom, letFree, valueGuard, outsideImage]

/-- info: client view of `Cleap.Bridge.M3Client.shifted`: exactly the 34 expected lines -/
#guard_msgs in
#client_expect Cleap.Bridge.M3Client.shifted [
  "decl Cleap.Bridge.M3Client.shifted.body by `#logic_graph`",
  "decl Cleap.Bridge.M3Client.shifted.cmpAt by `#logic_graph_covers`",
  "decl Cleap.Bridge.M3Client.shifted.cmpF by `#logic_graph_covers`",
  "decl Cleap.Bridge.M3Client.shifted.coversAt by `#logic_graph_covers`",
  "decl Cleap.Bridge.M3Client.shifted.coversAtRead by `#logic_graph_covers`",
  "decl Cleap.Bridge.M3Client.shifted.endpoint_mem by `#logic_graph`",
  "decl Cleap.Bridge.M3Client.shifted.exists_iff by `#logic_graph`",
  "decl Cleap.Bridge.M3Client.shifted.graph by `#logic_graph`",
  "decl Cleap.Bridge.M3Client.shifted.graphCovers by `#logic_graph_covers`",
  "decl Cleap.Bridge.M3Client.shifted.graphSound by `#logic_graph_sound`",
  "decl Cleap.Bridge.M3Client.shifted.graph_iff by `#logic_graph`",
  "decl Cleap.Bridge.M3Client.shifted.input by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.input_env by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.negChecker by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.negCoversRules by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.negQuery by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.negRules by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.negRun by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.negSound by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.negSpec by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.negTable by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.opened by `#logic_graph`",
  "decl Cleap.Bridge.M3Client.shifted.pubs by `#logic_graph`",
  "decl Cleap.Bridge.M3Client.shifted.pubsNodup by `#logic_graph`",
  "decl Cleap.Bridge.M3Client.shifted.pubsTyped by `#logic_graph`",
  "decl Cleap.Bridge.M3Client.shifted.reply by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.replyAny by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.sel by `#logic_graph`",
  "decl Cleap.Bridge.M3Client.shifted.snd by `#logic_graph_sound`",
  "decl Cleap.Bridge.M3Client.shifted.sndAt by `#logic_graph_sound`",
  "decl Cleap.Bridge.M3Client.shifted.soundAt by `#logic_graph_sound`",
  "decl Cleap.Bridge.M3Client.shifted.soundAtRead by `#logic_graph_sound`",
  "decl Cleap.Bridge.M3Client.shifted.witness? by `#logic_neg_table`",
  "decl Cleap.Bridge.M3Client.shifted.witness?_complete by `#logic_neg_table`"]

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M3Tests.exists_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms exists_iff
/--
info: 'Cleap.Bridge.M3Tests.f2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms f2
/--
info: 'Cleap.Bridge.M3Tests.f3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms f3
/--
info: 'Cleap.Bridge.M3Tests.f4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms f4
/--
info: 'Cleap.Bridge.M3Tests.f5_replies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms f5_replies
/--
info: 'Cleap.Bridge.M3Tests.t3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t3
/--
info: 'Cleap.Bridge.M3Client.shifted.negSound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.M3Client.shifted.negSound
/--
info: 'Cleap.Bridge.M3Client.shifted.coversAtRead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.M3Client.shifted.coversAtRead
/--
info: 'Cleap.Bridge.M3Client.shifted.witness?_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.M3Client.shifted.witness?_complete

end Cleap.Bridge.M3Tests
