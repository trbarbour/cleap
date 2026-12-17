import KicsLean.Meaning
import KicsLean.SortedModel

/-!
# KicsLean.Answers: the public denotation of a typed query (step N2c)

doc/REVIEW-63-79.md §1, doc/reports/REPORT-N2.md. A typed query has a sort context `S` (D28; the
generated `q.ctx`, step N1). Its answers range over valuations that are **coherent and sorted**
by `S`: `answers S P v`. The unsorted relation is `answersRaw` (`KicsLean.Meaning`); the two
agree for typed programs over contexts of numbers and Booleans
(`KicsLean.answers_iff_raw`, `KicsLean/SortedAnswers.lean`).
-/

namespace KicsLean

/-- **The sorted existential over an interpretation** (REVIEW-63-79 §1): some fuel and some
coherent valuation, sorted by `S`, under which `ev` gives `P` the value `v`. -/
def answersWith {α β : Type} (ev : Valuation → α → Sem β) (S : SortCtx) (P : Program α)
    (v : β) : Prop :=
  ∃ (n : Nat) (σ : Valuation), Coherent σ ∧ Sorted S σ ∧ ev σ (P n Supply.root) = .value v

/-- **The denotation of a typed query** (L4, N2): coherent valuations sorted by the query's
context, under the binding meaning, where a demanded theory atom cuts. -/
def answers {α β : Type} [Semantics α β] (S : SortCtx) (P : Program α) (v : β) : Prop :=
  answersWith Semantics.sem S P v

/-- Forgetting sortedness gives the raw relation. -/
theorem answers.raw {α β : Type} [Semantics α β] {S : SortCtx} {P : Program α} {v : β}
    (h : answers S P v) : answersRaw P v :=
  let ⟨n, σ, hc, _, hv⟩ := h
  ⟨n, σ, hc, hv⟩

/-- A context with no data root sorts nothing, so every valuation is sorted. -/
theorem sorted_of_noData {S : SortCtx} (h : ∀ p s, S p ≠ some (.data s)) (σ : Valuation) :
    Sorted S σ := by
  have hn : ∀ i, sortOf S i = none := by
    intro i
    induction i with
    | prog p =>
      simp only [sortOf]
      split
      · rename_i s hs; exact absurd hs (h p s)
      · rfl
    | arg t i ih => rw [sortOf_arg, ih]; rfl
  intro i s hs
  rw [hn i] at hs
  cases hs

/-- **No data roots:** the sorted and raw relations agree, for any program. -/
theorem answers_iff_raw_of_noData {α β : Type} [Semantics α β] {S : SortCtx}
    (h : ∀ p s, S p ≠ some (.data s)) (P : Program α) (v : β) : answers S P v ↔ answersRaw P v :=
  ⟨answers.raw, fun ⟨n, σ, hc, hv⟩ => ⟨n, σ, hc, sorted_of_noData h σ, hv⟩⟩

/-- info: 'KicsLean.answers.raw' does not depend on any axioms -/
#guard_msgs in #print axioms answers.raw
/-- info: 'KicsLean.sorted_of_noData' does not depend on any axioms -/
#guard_msgs in #print axioms sorted_of_noData
/-- info: 'KicsLean.answers_iff_raw_of_noData' does not depend on any axioms -/
#guard_msgs in #print axioms answers_iff_raw_of_noData

end KicsLean
