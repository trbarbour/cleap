import Cleap.Tests.Correspondence
import KicsLean.ReferenceMilestone
import KicsLean.GoodPrograms
import KicsLean.MonoGeneric

/-!
# Cleap.Tests.Milestone: the step 3i milestone on generated code (TASK-3i I5, T1–T5)

The query `sumTwo` is written in the surface language; everything below is about its
generated lift `sumTwo.L` and the generated bundle `sumTwo.R` (I3), searched by the real
`Refining.search` with the generated (transported) instances (J1).

* `toRef_sumTwo`: the reference reading of the generated query, from the `NonDetHom`
  lemmas (`KicsLean/MonoGeneric.lean`), the transported `Unify` and T8 (`toRef_add`, I4).
* `sumTwo_good`: goodness, by the reference goodness lemmas through `toRef`.
* **T2** `search_result`: 8 rounds, exhaustive, per-round counts pinned, answers `0`, `1`, `2`
  each satisfied by a witness valuation, by `decide +kernel`.
* **T1** `answers_iff`: the answers are exactly the `x` with `add x y = two` for some `y`,
  stated against the skeletons of the source definitions.
* **T3** `search_exact`, **T4** `search_has_instance`.
* **T5** `search2_result`, `two_not_covered2` (2 rounds: not exhaustive, `two` not covered,
  no negative conclusion), and the mutant `add x x =:= two` with exact set `{1}`.

Values are compared through `toNat?` on the reference term, since `N.L` has a function field
and no `DecidableEq`.
-/

namespace Cleap.Tests.Milestone

open Cleap.Tests

@[logic] def two : N := .succ (.succ .zero)

@[logic] def sumTwo : N :=
  let x : N := free
  let y : N := free
  (Constraints.add x y =:= two) &> x

/-- The generated `toRef` commutes with the `NonDet` constructors. -/
theorem toRef_hom : KicsLean.NonDetHom N.L.toRef :=
  ⟨fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl⟩

/-- The generated `Unify` is the reference's, through `toRef` (J1). -/
theorem unify_eq (s : KicsLean.Supply) (a b : N.L) :
    KicsLean.unify s a b = KicsLean.unify s a.toRef b.toRef := rfl

/-- The reference reading of the generated query. -/
theorem toRef_sumTwo (n : Nat) (s : KicsLean.Supply) :
    (sumTwo.L n s).toRef = KicsLean.ensure.L n
      (KicsLean.unify (Cleap.Supply.site 2 s)
        (KicsLean.add.L n (.hole (Cleap.Supply.idAt 0 s)) (.hole (Cleap.Supply.idAt 1 s)))
        (.succ (.succ .zero)))
      (.hole (Cleap.Supply.idAt 0 s)) := by
  simp only [sumTwo.L, _root_.Bool.L.toRef_ofRef]
  rw [toRef_hom.ensure_L, unify_eq, Correspondence.toRef_add]
  rfl

theorem sumTwo_good (n : Nat) : KicsLean.Completes.Good (sumTwo.R.run n KicsLean.Supply.root) := by
  show KicsLean.Completes.Good (sumTwo.L n _).toRef
  rw [toRef_sumTwo]
  exact KicsLean.ensure.L_goodN n (KicsLean.N.L.unify_good _
    (KicsLean.add.L_good n (KicsLean.free_goodN _ _) (KicsLean.free_goodN _ _))
    KicsLean.Tests.Milestone.two_good) (KicsLean.free_goodN _ _)


/-! ## Ground answers -/

/-- The generated value of a ground reference numeral. -/
def toNat? (t : N.L) : Option Nat := KicsLean.N.L.toNat? t.toRef

/-- A ground answer means its numeral under every valuation. -/
theorem instance_of_ground {t : N.L} {k : Nat} (h : toNat? t = some k) (σ : KicsLean.Valuation) :
    KicsLean.Instance σ t (N.L.ofVal k) := by
  show (KicsLean.N.L.sem σ t.toRef).map N.L.ofVal = _
  rw [KicsLean.Tests.Milestone.sem_of_toNat σ h]; rfl

/-- The only instance of a ground answer is its numeral. -/
theorem eq_of_ground {t : N.L} {k : Nat} (h : toNat? t = some k) {σ : KicsLean.Valuation} {v : N}
    (hi : KicsLean.Instance σ t v) : v = N.L.ofVal k := by
  have h2 := instance_of_ground h σ
  unfold KicsLean.Instance at hi h2
  rw [hi] at h2
  cases h2; rfl

/-- `x := v`, `y := 2 - v`: the query's free variables are `idAt 0 root = .prog [0]` and
`idAt 1 root = .prog [1]`. Coherent by construction (`Valuation.ofRoots_coherent`). -/
def σFor (v : Nat) : KicsLean.Valuation :=
  KicsLean.Valuation.ofRoots fun p =>
    if p = [0] then KicsLean.Tests.Milestone.num v
    else if p = [1] then KicsLean.Tests.Milestone.num (2 - v) else .app 0 []

/-- What the kernel checks about a search result: the value of each answer, and whether the
witness valuation for that value satisfies the answer's decision map. -/
def report (r : KicsLean.SearchResult N.L) : List (Option Nat × Bool) :=
  r.answers.map fun a => (toNat? a.value,
    a.map.all fun e => e.2.holds (σFor ((toNat? a.value).getD 0)) e.1)

/-! ## T2: the concrete budget -/

/-- The 8-round search of the generated query. -/
abbrev r := sumTwo.R.search 8

/-- **T2.** Exhaustive, with the per-round counts (fuel, nodes, new answers) pinned, three
ground answers `0`, `1`, `2`, each satisfied by its witness valuation. -/
theorem search_result :
    r.flags.exhaustive = true ∧ r.perRound = [(1, 6, 1), (2, 9, 1), (4, 10, 1)] ∧
    report r = [(some 0, true), (some 1, true), (some 2, true)] := by
  decide +kernel


/-- Every `v ≤ 2` is covered by an answer of the search, with the witness valuation. -/
theorem covered_of_le {k : Nat} (hk : k ≤ 2) :
    ∃ a ∈ r.answers, ∃ σ, KicsLean.Coherent σ ∧ (σ ⊨ a.map) ∧
      KicsLean.Instance σ a.value (N.L.ofVal k) := by
  have hmem : (some k, true) ∈ report r := by
    rw [search_result.2.2]
    match k, hk with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
  obtain ⟨a, ha, hf⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at hf
  obtain ⟨hval, hall⟩ := hf
  rw [hval, Option.getD_some] at hall
  exact ⟨a, ha, σFor k, KicsLean.Valuation.ofRoots_coherent _,
    fun e he => List.all_eq_true.mp hall e he, instance_of_ground hval _⟩

/-! ## T1: the denotation, search-free -/

/-- The skeleton of `two`. -/
noncomputable abbrev twoS : N := LogicSkel.Cleap.Tests.Milestone.two

/-- Sound half of T1, in reference numbers: an answer is the `x` of a solution of
`x + y = 2`. Read through `toRef` (`Transport.answers_iff`), then the I0 lemmas for
`ensure`, `=:=` and `add`. -/
theorem answers_sound {v : N} (h : KicsLean.answersRaw sumTwo.R.run v) :
    ∃ a b : Nat, a + b = 2 ∧ v = N.L.ofVal a := by
  obtain ⟨v', ⟨n, σ, hσ, hv⟩, hfw⟩ :=
    (KicsLean.Transport.answers_iff N.L.refIso N.L.valIso _ v).mp h
  change KicsLean.N.L.sem σ (sumTwo.L n KicsLean.Supply.root).toRef = .value v' at hv
  rw [toRef_sumTwo] at hv
  obtain ⟨hb, hx⟩ := KicsLean.Bool.L.ensure.L_sound (R := KicsLean.N.L) (β := Nat) hv
  obtain ⟨g, hg₁, hg₂⟩ := KicsLean.N.L.unify_sound hσ _ hb
  have hsum : KicsLean.N.L.sem σ (KicsLean.add.L n
      (.hole (Cleap.Supply.idAt 0 KicsLean.Supply.root))
      (.hole (Cleap.Supply.idAt 1 KicsLean.Supply.root))) = .value 2 := by
    rw [KicsLean.N.L.sem_eq_gsem, hg₁, ← hg₂, ← KicsLean.N.L.sem_eq_gsem]; rfl
  obtain ⟨a, b, ha, _, hab⟩ := KicsLean.N.L.add.L_sound hσ hsum
  have hx' : KicsLean.N.L.sem σ (.hole (Cleap.Supply.idAt 0 KicsLean.Supply.root)) =
      .value v' := hx
  rw [hx'] at ha
  cases ha
  exact ⟨v', b, hab.symm, hfw.symm⟩

/-- Source arithmetic: `add v w = two` exactly for `v = ofVal a`, `w = ofVal b`, `a + b = 2`. -/
theorem add_eq_two {v w : N} (h : Correspondence.addS v w = twoS) :
    N.L.toVal v + N.L.toVal w = 2 := by
  have h' : Correspondence.addS (N.L.ofVal (N.L.toVal v)) (N.L.ofVal (N.L.toVal w)) =
      N.L.ofVal 2 := by
    rw [N.L.ofVal_toVal, N.L.ofVal_toVal, h]; rfl
  rw [Correspondence.addS_ofVal] at h'
  have := congrArg N.L.toVal h'
  rwa [N.L.toVal_ofVal, N.L.toVal_ofVal] at this

/-- **T1.** The answers of the generated query are exactly the `x` of the solutions of the
source equation `add x y = two`. -/
theorem answers_iff (v : N) :
    KicsLean.answersRaw sumTwo.R.run v ↔ ∃ w, Correspondence.addS v w = twoS := by
  constructor
  · intro h
    obtain ⟨a, b, hab, rfl⟩ := answers_sound h
    refine ⟨N.L.ofVal b, ?_⟩
    rw [Correspondence.addS_ofVal, hab]; rfl
  · rintro ⟨w, hw⟩
    have hk : N.L.toVal v ≤ 2 := by have := add_eq_two hw; omega
    obtain ⟨a, ha, σ, hσ, hs, hi⟩ := covered_of_le hk
    rw [N.L.ofVal_toVal] at hi
    exact KicsLean.Refining.search_answers sumTwo.R sumTwo_good 8 _ a ha σ v hσ hs hi

/-! ## T3: exactness -/

/-- **T3.** The values covered by the reported answers are exactly `0`, `1` and `2`. Left to
right: S2 for `Refining.search` (I0), then T1. Right to left: the kernel-checked report
with its witness valuations (T2). -/
theorem search_exact (v : N) :
    (∃ a ∈ r.answers, ∃ σ, KicsLean.Coherent σ ∧ (σ ⊨ a.map) ∧
        KicsLean.Instance σ a.value v) ↔ (v = n 0 ∨ v = n 1 ∨ v = n 2) := by
  constructor
  · rintro ⟨a, ha, σ, hσ, hs, hi⟩
    obtain ⟨k, b, hkb, rfl⟩ :=
      answers_sound (KicsLean.Refining.search_answers sumTwo.R sumTwo_good 8 _ a ha σ _ hσ hs hi)
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact covered_of_le (k := 0) (by decide)
    · exact covered_of_le (k := 1) (by decide)
    · exact covered_of_le (k := 2) (by decide)

/-! ## T4: no empty answers -/

/-- **T4.** Every reported answer has a coherent instance, which is an answer (S3). -/
theorem search_has_instance :
    ∀ a ∈ r.answers, ∃ (σ : KicsLean.Valuation) (v : N), KicsLean.Coherent σ ∧ (σ ⊨ a.map) ∧
      KicsLean.Instance σ a.value v ∧ KicsLean.answersRaw sumTwo.R.run v :=
  KicsLean.Refining.search_has_instance sumTwo.R sumTwo_good 8 _

/-! ## T5: negative controls -/

/-- At 2 rounds the search is not exhaustive and has found `0` and `1` only. -/
theorem search2_result :
    (sumTwo.R.search 2).flags.exhaustive = false ∧
    report (sumTwo.R.search 2) = [(some 0, true), (some 1, true)] := by
  decide +kernel

/-- **T5.** `two` is not covered at 2 rounds. No negative conclusion follows: E2
(`Refining.search_complete`) needs an exhaustive search, and its hypothesis is false here;
`2` is an answer of the program (T1), found at fuel 4. -/
theorem two_not_covered2 :
    ¬ ∃ a ∈ (sumTwo.R.search 2).answers, ∃ σ, KicsLean.Coherent σ ∧ (σ ⊨ a.map) ∧
        KicsLean.Instance σ a.value (n 2) := by
  rintro ⟨a, ha, σ, _, _, hi⟩
  have hm : (toNat? a.value, a.map.all fun e => e.2.holds (σFor ((toNat? a.value).getD 0)) e.1)
      ∈ report (sumTwo.R.search 2) := List.mem_map_of_mem ha
  rw [search2_result.2] at hm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨h0, _⟩ | ⟨h1, _⟩
  · cases eq_of_ground h0 hi
  · cases eq_of_ground h1 hi

/-- The mutant `add x x =:= two`: `x` is shared by both operands. -/
@[logic] def sumTwoM : N :=
  let x : N := free
  (Constraints.add x x =:= two) &> x

theorem searchM_result :
    (sumTwoM.R.search 8).flags.exhaustive = true ∧
    report (sumTwoM.R.search 8) = [(some 1, true)] := by
  decide +kernel

/-- **T5, mutant.** The exact covered set of `add x x =:= two` is `{1}`. -/
theorem searchM_exact (v : N) :
    (∃ a ∈ (sumTwoM.R.search 8).answers, ∃ σ, KicsLean.Coherent σ ∧ (σ ⊨ a.map) ∧
        KicsLean.Instance σ a.value v) ↔ v = n 1 := by
  have hm : ∀ a ∈ (sumTwoM.R.search 8).answers, toNat? a.value = some 1 ∧
      (a.map.all fun e => e.2.holds (σFor 1) e.1) = true := by
    intro a ha
    have h := List.mem_map_of_mem (f := fun a => (toNat? a.value,
      a.map.all fun e => e.2.holds (σFor ((toNat? a.value).getD 0)) e.1)) ha
    change _ ∈ report (sumTwoM.R.search 8) at h
    rw [searchM_result.2, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact ⟨h1, h2⟩
  constructor
  · rintro ⟨a, ha, σ, _, _, hi⟩
    exact eq_of_ground (hm a ha).1 hi
  · rintro rfl
    have hne : (sumTwoM.R.search 8).answers ≠ [] := by
      intro h
      have := searchM_result.2
      simp only [report, h, List.map_nil] at this
      cases this
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨a, ha, σFor 1, KicsLean.Valuation.ofRoots_coherent _,
      fun e he => List.all_eq_true.mp (hm a ha).2 e he, instance_of_ground (hm a ha).1 _⟩

/-! ## Axioms (pinned): at most `propext` and `Quot.sound` (`Classical.choice` too before step
A1, TASK-A1); the search facts and `sumTwo.R` use none. -/

/-- info: 'Cleap.Tests.Milestone.answers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms answers_iff

/-- info: 'Cleap.Tests.Milestone.search_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms search_exact

/-- info: 'Cleap.Tests.Milestone.search_has_instance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms search_has_instance

/-- info: 'Cleap.Tests.Milestone.two_not_covered2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_not_covered2

/-- info: 'Cleap.Tests.Milestone.searchM_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchM_exact

/-- info: 'Cleap.Tests.Milestone.search_result' does not depend on any axioms -/
#guard_msgs in #print axioms search_result

/-- info: 'Cleap.Tests.Milestone.sumTwo.R' does not depend on any axioms -/
#guard_msgs in #print axioms sumTwo.R

end Cleap.Tests.Milestone
