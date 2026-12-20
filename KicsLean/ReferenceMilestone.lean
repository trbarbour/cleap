import KicsLean.GoodPrograms
import KicsLean.SearchSound
import KicsLean.SemLemmas
import KicsLean.Transport
import KicsLean.Numerals

/-!
# KicsLean.ReferenceMilestone: the step 3i milestone on the hand-written query (I0)

doc/TASK-3i.md states the milestone (T1–T5) for the *generated* query
`x + y =:= 2 &> x`. Part I0 proves it first for the hand-written reference `guardedAdd`
(Proofs.lean), so that parts I1–I5 only have to connect the generated code to it.

* `refAdd_answers` (T1 on the reference): the program's answers are exactly `{0, 1, 2}`,
  the source solution set of `x + y = 2` projected on `x`. The proof uses only the
  valuation lemmas of `SemLemmas.lean` and the search soundness of `SearchSound.lean`.
* `refAdd_search` (T3/T4 on the reference): the search with 8 rounds reports exhaustive,
  and the values its answers cover are exactly the program's answers.
* `copyAdd_answers` (J1): T1 carried across a `RefIso` by `Transport.answers_iff`.

The search result is computed by the kernel (`decide +kernel`); the rest is proof.
-/

namespace KicsLean.Tests.Milestone

open KicsLean

/-- The numeral 2, lifted. -/
def two : N.L := .succ (.succ .zero)

theorem two_good : N.L.Good [] two := by
  unfold two; exact .succ (.succ .zero)

theorem sem_two (σ : Valuation) : N.L.sem σ two = .value 2 := rfl

/-- A ground numeral means its number under every valuation. -/
theorem sem_of_toNat (σ : Valuation) : ∀ {t : N.L} {v : Nat}, t.toNat? = some v →
    N.L.sem σ t = .value v
  | .zero, v, h => by cases h; rfl
  | .succ t, v, h => by
    simp only [N.L.toNat?, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    simp [N.L.sem, sem_of_toNat σ hw, Sem.map]
  | .choice .., _, h | .fail, _, h | .hole _, _, h | .guard .., _, h | .cut, _, h => by
    cases h

/-- The reference query `x + y =:= 2 &> x` (M1's shape), refining with fuel. -/
abbrev refAdd : Refining N.L := guardedAddR two

/-- **T1 on the reference, sound half.** Every answer of `x + y =:= 2 &> x` is at most 2. -/
theorem refAdd_answers_le {v : Nat} (h : answersRaw refAdd.run v) : v ≤ 2 := by
  obtain ⟨n, σ, hσ, hv⟩ := h
  -- `guardedAdd two n root = ensure.L n (unify s₃ (add.L n x y) two) x`.
  obtain ⟨hb, hx⟩ := Bool.L.ensure.L_sound (R := N.L) (β := Nat) hv
  obtain ⟨g, hg₁, hg₂⟩ := N.L.unify_sound hσ _ hb
  have hsum : N.L.sem σ (add.L n (free (0 :: Supply.root)) (free (0 :: 1 :: Supply.root))) =
      .value 2 := by
    rw [N.L.sem_eq_gsem, hg₁, ← hg₂, ← N.L.sem_eq_gsem, sem_two]
  obtain ⟨a, b, ha, _, hab⟩ := N.L.add.L_sound hσ hsum
  have : N.L.sem σ (free (0 :: Supply.root)) = .value v := hx
  rw [this] at ha
  cases ha
  omega

-- `KicsLean.num`: `KicsLean.Numerals` (step E3.1; named `KicsLean.Tests.Milestone.num` until step E11.3,
-- so written qualified here, where `num` would resolve to `KicsLean.Tests.num`).

/-- The valuation giving `x := v` and `y := 2 - v`: `x` is the root variable at path `[0]`
and `y` the one at `[0, 1]` (`guardedAdd` splits the supply twice). Coherent by
construction (`Valuation.ofRoots_coherent`). -/
def σFor (v : Nat) : Valuation :=
  Valuation.ofRoots fun p => if p = [0] then KicsLean.num v else if p = [0, 1] then KicsLean.num (2 - v)
    else .app 0 []

/-- The kernel's run of the search: 8 rounds, exhaustive, three answers whose values are the
numerals 0, 1 and 2, and whose decision maps `σFor v` satisfies. -/
theorem refAdd_search_result :
    (refAdd.search 8).flags.exhaustive = true ∧
    (refAdd.search 8).answers.map (fun a => (a.value.toNat?,
        a.map.all (fun e => e.2.holds (σFor (a.value.toNat?.getD 0)) e.1))) =
      [(some 0, true), (some 1, true), (some 2, true)] := by
  decide +kernel

theorem refAdd_good (n : Nat) : Completes.Good (refAdd.run n Supply.root) :=
  guardedAdd_good two_good n _

/-- The values covered by the answers of the 8-round search are exactly `{0, 1, 2}`. -/
theorem refAdd_covered_iff (v : Nat) :
    (∃ a ∈ (refAdd.search 8).answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
        Instance σ a.value v) ↔ v ≤ 2 := by
  constructor
  · rintro ⟨a, ha, σ, hσ, hs, hi⟩
    exact refAdd_answers_le
      (Refining.search_answers refAdd refAdd_good 8 _ a ha σ v hσ hs hi)
  · intro hv
    have hmem : (some v, true) ∈ (refAdd.search 8).answers.map (fun a => (a.value.toNat?,
        a.map.all (fun e => e.2.holds (σFor (a.value.toNat?.getD 0)) e.1))) := by
      rw [refAdd_search_result.2]
      match v, hv with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
    obtain ⟨a, ha, hf⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at hf
    obtain ⟨hval, hall⟩ := hf
    rw [hval, Option.getD_some] at hall
    exact ⟨a, ha, σFor v, Valuation.ofRoots_coherent _, fun e he => List.all_eq_true.mp hall e he,
      sem_of_toNat _ hval⟩

/-- **T1 on the reference.** The answers of `x + y =:= 2 &> x` are exactly the solutions of
`x + y = 2` projected on `x`. -/
theorem refAdd_answers (v : Nat) : answersRaw refAdd.run v ↔ v ≤ 2 := by
  refine ⟨refAdd_answers_le, fun hv => ?_⟩
  obtain ⟨a, ha, σ, hσ, hs, hi⟩ := (refAdd_covered_iff v).mpr hv
  exact Refining.search_answers refAdd refAdd_good 8 _ a ha σ v hσ hs hi

/-- **T3/T4 on the reference.** The 8-round search reports exhaustive, and the values its
answers cover are exactly the program's answers. -/
theorem refAdd_search :
    (refAdd.search 8).flags.exhaustive = true ∧
    ∀ v : Nat, (∃ a ∈ (refAdd.search 8).answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
        Instance σ a.value v) ↔ answersRaw refAdd.run v :=
  ⟨refAdd_search_result.1, fun v => (refAdd_covered_iff v).trans (refAdd_answers v).symm⟩

/-! ## Transport (J1) on the reference

The generated types of step 3i are connected to the reference types by an isomorphism
(`RefIso`); `Transport.answers_iff` carries the denotation across it. Here the pattern is
checked on a wrapper type around `N.L`, standing in for a generated copy. -/

/-- A stand-in for a generated copy of `N.L`. -/
structure Copy where
  ref : N.L

def copyIso : RefIso Copy N.L := ⟨⟨Copy.ref, Copy.mk⟩, fun _ => rfl, fun _ => rfl⟩

def natIso : ValIso Nat Nat := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- The reference query, seen through the copy. -/
def copyAdd : Program Copy := fun n s => Copy.mk (refAdd.run n s)

/-- **T1 by transport.** The copy's answers are those of the reference: `{0, 1, 2}`. -/
theorem copyAdd_answers (v : Nat) :
    @answersRaw Copy Nat (Transport.semantics copyIso.toRefMaps natIso.fwd) copyAdd v ↔ v ≤ 2 := by
  rw [Transport.answers_iff copyIso natIso]
  exact ⟨fun ⟨_, h, hv⟩ => hv ▸ (refAdd_answers _).mp h,
    fun h => ⟨v, (refAdd_answers v).mpr h, rfl⟩⟩

end KicsLean.Tests.Milestone
