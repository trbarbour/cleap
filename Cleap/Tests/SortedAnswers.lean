import Cleap.Tests.OpenAnswer
import KicsLean.SortedAnswers
import KicsLean.SortedUnify

/-!
# Cleap.Tests.SortedAnswers: the sorted relation (step N2a)

doc/REVIEW-63-79.md §1 asks that the public meaning of a typed query range over coherent
valuations that are **sorted** by its context; doc/reports/REPORT-N2.md. Tests:

* **T1, wrong context.** A number hole under a context that says Boolean: the raw relation
  answers 1, the sorted one does not (a Boolean tree never decodes to 1), and still answers 0.
* **T2, mixed alias.** A valuation that gives a number root and a Boolean root the same tree
  is sorted, but no alias between them is compatible (`AliasOK` fails): sortedness alone does
  not decide alias compatibility.
* **T3, unused root.** A raw witness may put an ill-sorted tree at a root the program never
  reads. It is not sorted, but its repair is, and the answer survives (`answers_iff_raw`).
* **T4, `positive`.** The generated query `(x =:= succ y) &> x` answers exactly the positive
  numbers under its generated context, with the sorted witness `σP n`.
* **T5, transport.** `Conserves` for a generated type by transport, and conservation for a
  generated query with no `=:=`.
* **T6, atom-free agreement.** Without atom guards the sorted and the joint relation agree.
* **T7, `=:=` by conservation (N2d).** `positive` is typed by its generated context
  (`N.L.unify_typed`, `N.L.ensureL_typed`), so its sorted and raw answers agree with no
  witness.
* **M1, M2, ill-typed contexts are refused.** `positive` is not typed when its root `x` is
  declared Boolean; unifying a number hole with a branch site's hole is not typed.
-/

namespace Cleap.Tests.SortedAnswers

open KicsLean

/-! ## Reference programs -/

abbrev x0 : ID := .prog [0]
abbrev x1 : ID := .prog [1]

/-- The query that is its one root: a number hole. -/
def P1 : Program KicsLean.N.L := fun _ _ => .hole x0

/-- Root `[0]` a number. -/
def ctxN : SortCtx
  | [0] => some (.data .nat)
  | _ => none

/-- Root `[0]` a Boolean. -/
def ctxB : SortCtx
  | [0] => some (.data .bool)
  | _ => none

/-- Root `[0]` a number, root `[1]` a Boolean. -/
def ctxNB : SortCtx
  | [0] => some (.data .nat)
  | [1] => some (.data .bool)
  | _ => none

/-- Roots `[0]` and `[1]` numbers. -/
def ctxNN : SortCtx
  | [0] => some (.data .nat)
  | [1] => some (.data .nat)
  | _ => none

theorem flat_ctxB : FlatCtx ctxB := by
  intro p a b h
  match p, h with
  | [0], h => cases h

theorem flat_ctxNN : FlatCtx ctxNN := by
  intro p a b h
  match p, h with
  | [0], h => cases h
  | [1], h => cases h

/-! ## T1: the wrong context drops 1 -/

/-- A root valuation: `[0] ↦ g`, the rest zero. -/
def σ0 (g : GTerm) : Valuation :=
  Valuation.ofRoots fun p => if p = [0] then g else .app 0 []

theorem t1_raw : KicsLean.answersRaw P1 1 :=
  ⟨0, σ0 (.app 1 [.app 0 []]), Valuation.ofRoots_coherent _, rfl⟩

/-- A Boolean tree is never the number 1. -/
theorem bool_ne_one {g : GTerm} (h : hasSort .bool g = true) : KicsLean.N.L.decode g ≠ some 1 := by
  match g, h with
  | .app 0 [], _ => decide
  | .app 1 [], _ => decide

theorem t1_sorted_not : ¬ KicsLean.answers ctxB P1 1 := by
  rintro ⟨n, σ, _, hs, hv⟩
  have hb : hasSort .bool (σ x0) = true := hs x0 .bool rfl
  have hd : KicsLean.N.L.decode (σ x0) = some 1 := by
    change Sem.ofOption (KicsLean.N.L.decode (σ x0)) = .value 1 at hv
    cases h : KicsLean.N.L.decode (σ x0) with
    | none => rw [h] at hv; cases hv
    | some w => rw [h] at hv; cases hv; rfl
  exact bool_ne_one hb hd

theorem t1_sorted_zero : KicsLean.answers ctxB P1 0 := by
  refine ⟨0, σ0 (.app 0 []), Valuation.ofRoots_coherent _, ?_, rfl⟩
  refine sorted_ofRoots flat_ctxB fun p s h => ?_
  match p, h with
  | [0], h => cases h; rfl

/-- **T1.** The raw relation answers 1; under a Boolean context the sorted one does not. The
program is not typed under that context (its hole is a number), so conservation does not
apply. -/
theorem t1 : KicsLean.answersRaw P1 1 ∧ ¬ KicsLean.answers ctxB P1 1 ∧ KicsLean.answers ctxB P1 0 :=
  ⟨t1_raw, t1_sorted_not, t1_sorted_zero⟩

/-! ## T2: a mixed alias is sorted, not compatible -/

/-- Every ID is zero (and `false`). -/
def σZ : Valuation := fun _ => .app 0 []

theorem σZ_sorted : Sorted ctxNB σZ := by
  intro i s h
  have hF : FlatCtx ctxNB := by
    intro p a b h
    match p, h with
    | [0], h => cases h
    | [1], h => cases h
  rcases sortOf_flat hF h with rfl | rfl <;> rfl

/-- **T2.** `σZ` gives both roots one tree and is sorted, but the alias is not compatible. -/
theorem t2 : Sorted ctxNB σZ ∧ σZ x0 = σZ x1 ∧ ¬ AliasOK ctxNB x0 x1 := by
  refine ⟨σZ_sorted, rfl, ?_⟩
  rintro ⟨s, h0, h1⟩
  cases h0
  cases h1

/-! ## T3: an unused root -/

/-- A raw witness with an ill-sorted tree at the unused root `[1]`. -/
def σU : Valuation :=
  Valuation.ofRoots fun p =>
    if p = [0] then .app 1 [.app 0 []] else if p = [1] then .app 7 [] else .app 0 []

theorem t3_raw : KicsLean.answersRaw P1 1 := ⟨0, σU, Valuation.ofRoots_coherent _, rfl⟩

theorem t3_unsorted : ¬ Sorted ctxNN σU := fun h => nomatch h x1 .nat rfl

theorem P1_typed (n : Nat) : SortedTerm.Typed ctxNN (P1 n Supply.root) :=
  KicsLean.N.L.Typed.hole rfl

/-- **T3.** The raw witness is unsorted; its repair is sorted, keeps the read root and resets
the unused one, so the answer survives. -/
theorem t3 : KicsLean.answers ctxNN P1 1 ∧ repairV ctxNN σU x1 = .app 0 [] ∧
    repairV ctxNN σU x0 = σU x0 :=
  ⟨(answers_iff_raw flat_ctxNN P1_typed 1).2 t3_raw, rfl, rfl⟩

/-! ## T4: `positive` under its generated context -/


open Cleap.Tests Cleap.Tests.OpenAnswer in
/-- **T4.** Every positive number is a sorted answer of `positive`, and nothing else is
(`OpenAnswer.sorted_answers_iff`). -/
theorem t4 (v : N) : KicsLean.answers positive.ctx positive.R.run v ↔ ∃ n, v = N.succ n :=
  sorted_answers_iff v

/-! ## T5: transport, and a generated query without `=:=` -/

open Cleap.Tests

/-- A generated query: a successor of a free number. -/
@[logic] def anyN : N :=
  let x : N := free
  N.succ x

/-- **`Conserves` for the generated `N.L`**, by transport. -/
instance : Conserves N.L N := Transport.conserves N.L.refIso N.L.valIso N.L.refHom

theorem anyN_typed (n : Nat) : SortedTerm.Typed anyN.ctx (anyN.R.run n Supply.root) :=
  show KicsLean.N.L.Typed anyN.ctx (.succ (.hole (.prog [0]))) from .succ (.hole rfl)

theorem anyN_flat : FlatCtx anyN.ctx := by
  intro p a b h
  simp only [anyN.ctx, anyN.ctxR] at h
  split at h
  · cases h
  · split at h <;> cases h

/-- **T5.** The generated query has the same sorted and raw answers. -/
theorem t5 (v : N) : KicsLean.answers anyN.ctx anyN.R.run v ↔ KicsLean.answersRaw anyN.R.run v :=
  answers_iff_raw anyN_flat anyN_typed v

/-! ## T6: agreement with the joint relation without atoms -/

/-- **T6.** `P1` has no atom guard, so its sorted and joint answers agree, under any context. -/
theorem t6 (S : SortCtx) (v : Nat) : KicsLean.answers S P1 v ↔ answersA S P1 v :=
  KicsLean.N.L.answers_iff_answersA (fun _ => .hole) v

theorem t6_ctxNN : answersA ctxNN P1 1 := (t6 ctxNN 1).1 t3.1

/-! ## T7: `positive` by conservation (step N2d) -/

open Cleap.Tests.OpenAnswer in
/-- `positive` is typed by its generated context, at every fuel: the `=:=` guard is typed. -/
theorem positive_typed (n : Nat) :
    SortedTerm.Typed positive.ctx (positive.R.run n Supply.root) := by
  show KicsLean.N.L.Typed positive.ctx (positive.L n Supply.root).toRef
  rw [toRef_positive]
  exact KicsLean.N.L.ensureL_typed (.hole rfl) n
    (KicsLean.N.L.unify_typed _ (.hole rfl) (.succ (.hole rfl)))

open Cleap.Tests.OpenAnswer in
theorem positive_flat : FlatCtx positive.ctx := by
  intro p a b h
  simp only [positive.ctx, positive.ctxR] at h
  repeat (first | (split at h) | cases h)

open Cleap.Tests.OpenAnswer in
/-- **T7.** Sorted and raw answers of `positive` agree, by conservation alone. -/
theorem t7 (v : N) :
    KicsLean.answers positive.ctx positive.R.run v ↔ KicsLean.answersRaw positive.R.run v :=
  answers_iff_raw positive_flat positive_typed v

/-- `positive`'s context with the root `x` declared Boolean. -/
def ctxBad : SortCtx
  | [0] => some (.data .bool)
  | [1] => some (.data .nat)
  | _ => none

open Cleap.Tests.OpenAnswer in
/-- **M1.** Under the wrong context `positive` is not typed: its result hole is a number. -/
theorem m1 : ¬ SortedTerm.Typed ctxBad (positive.R.run 0 Supply.root) := by
  intro h
  change KicsLean.N.L.Typed ctxBad (positive.L 0 Supply.root).toRef at h
  rw [toRef_positive] at h
  cases h with
  | guard _ hx => cases hx with
    | hole h => cases h

/-- Root `[0]` a number, root `[1]` a branch site. -/
def ctxBr : SortCtx
  | [0] => some (.data .nat)
  | [1] => some .branch
  | _ => none

/-- **M2.** Aliasing a number hole with a branch site's hole is not typed (`AliasOK` fails). -/
theorem m2 (s : Supply) :
    ¬ Bool.L.Typed ctxBr (unify s (KicsLean.N.L.hole x0) (KicsLean.N.L.hole x1)) := by
  intro h
  cases h with
  | guard hc _ =>
    obtain ⟨_, _, h1⟩ := hc _ (List.mem_singleton.mpr rfl)
    cases h1

/-! ## Axioms -/

/-- info: audit: 174 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 173 none, 1 propext + Quot.sound; 207 generated proofs, structural, executable, profiles: 113 none, 94 propext + Quot.sound -/
#guard_msgs in
#audit_generated
/-- info: 'Cleap.Tests.SortedAnswers.t1' does not depend on any axioms -/
#guard_msgs in #print axioms t1
/-- info: 'Cleap.Tests.SortedAnswers.t2' does not depend on any axioms -/
#guard_msgs in #print axioms t2
/-- info: 'Cleap.Tests.SortedAnswers.t3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t3
/-- info: 'Cleap.Tests.SortedAnswers.t4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t4
/-- info: 'Cleap.Tests.SortedAnswers.t5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t5
/-- info: 'Cleap.Tests.SortedAnswers.t6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6
/-- info: 'Cleap.Tests.SortedAnswers.t7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t7
/-- info: 'Cleap.Tests.SortedAnswers.m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m1
/-- info: 'Cleap.Tests.SortedAnswers.m2' depends on axioms: [propext] -/
#guard_msgs in #print axioms m2

end Cleap.Tests.SortedAnswers
