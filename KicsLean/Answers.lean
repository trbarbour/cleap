import KicsLean.Meaning
import KicsLean.SortedModel
theorem CleapLibraryModule.KicsLean.Answers.runtime : True := trivial

/-!
# KicsLean.Answers: the public denotation of a typed query (step N2c)

doc/REVIEW-63-79.md §1, doc/reports/REPORT-N2.md. A typed query has a typing context `S` (D28; the
generated `q.ctx`, step N1). Its answers range over valuations that are **coherent and well-typed**
by `S`: `answers S P v`. The raw relation is `answersRaw` (`KicsLean.Meaning`); the two
agree for typed programs over contexts of numbers and Booleans
(`KicsLean.answers_iff_raw`, `KicsLean/SortedAnswers.lean`).
-/

namespace KicsLean

/-- **The well-typed existential over an interpretation** (REVIEW-63-79 §1): some fuel and some
coherent valuation, well-typed in `S`, under which `ev` gives `P` the value `v`. -/
def answersWith {α β : Type} (ev : Valuation → α → Sem β) (S : TypingCtx) (P : Program α)
    (v : β) : Prop :=
  ∃ (n : Nat) (σ : Valuation), Coherent σ ∧ WellTypedValuation S σ ∧ ev σ (P n Supply.root) = .value v

/-- **The denotation of a typed query** (L4, N2): coherent valuations well-typed in the query's
context, under the binding meaning, where a demanded theory atom cuts. -/
def answers {α β : Type} [Semantics α β] (S : TypingCtx) (P : Program α) (v : β) : Prop :=
  answersWith Semantics.sem S P v

/-- Forgetting well-typedness gives the raw relation. -/
theorem answers.raw {α β : Type} [Semantics α β] {S : TypingCtx} {P : Program α} {v : β}
    (h : answers S P v) : answersRaw P v :=
  let ⟨n, σ, hc, _, hv⟩ := h
  ⟨n, σ, hc, hv⟩

/-- A context with no data root constrains nothing, so every valuation is well-typed. -/
theorem wellTyped_of_noData {S : TypingCtx} (h : ∀ p s, S p ≠ some (.data s)) (σ : Valuation) :
    WellTypedValuation S σ := by
  have hn : ∀ i, typeCodeOf S i = none := by
    intro i
    induction i with
    | prog p =>
      simp only [typeCodeOf]
      split
      · rename_i s hs; exact absurd hs (h p s)
      · rfl
    | arg t i ih => rw [typeCodeOf_arg, ih]; rfl
  intro i s hs
  rw [hn i] at hs
  cases hs

/-- **No data roots:** the well-typed and raw relations agree, for any program. -/
theorem answers_iff_raw_of_noData {α β : Type} [Semantics α β] {S : TypingCtx}
    (h : ∀ p s, S p ≠ some (.data s)) (P : Program α) (v : β) : answers S P v ↔ answersRaw P v :=
  ⟨answers.raw, fun ⟨n, σ, hc, hv⟩ => ⟨n, σ, hc, wellTyped_of_noData h σ, hv⟩⟩

/-! ## The joint reading (step B1.4, R6 of doc/TASK-B1.md)

The joint meaning of a term, where a theory atom is read by its truth under the valuation
instead of cutting, needs no search machinery: `JointSem` holds it alone. The search's own
`BranchTerm.semA` agrees with it (`LawfulJoint`, `KicsLean.AtomGuard`). -/

/-- **A joint interpretation** of `α` with values in `β`. -/
class JointSem (α : Type) (β : outParam Type) where
  /-- The joint meaning of a term under a valuation. -/
  semA : Valuation → α → Sem β

/-- **The joint denotation** (step C3d; R6): the well-typed existential at the joint meaning.
Beside `answers`, which reads atoms by the binding meaning (an atom guard cuts there). -/
def answersA {α β : Type} [JointSem α β] (S : TypingCtx) (P : Program α) (v : β) : Prop :=
  answersWith JointSem.semA S P v

/-- **Q2**: the joint relation is `answersWith` at the joint meaning, by definition. -/
theorem answersA_iff_with {α β : Type} [JointSem α β] {S : TypingCtx} {P : Program α} {v : β} :
    answersA S P v ↔ answersWith JointSem.semA S P v := Iff.rfl

/-- Two interpretations that agree on a program's runs give it the same answers. -/
theorem answersWith_congr {α β : Type} {ev ev' : Valuation → α → Sem β} {S : TypingCtx}
    {P : Program α} {v : β} (h : ∀ n σ, ev σ (P n Supply.root) = ev' σ (P n Supply.root)) :
    answersWith ev S P v ↔ answersWith ev' S P v :=
  ⟨fun ⟨n, σ, hc, hs, hv⟩ => ⟨n, σ, hc, hs, (h n σ) ▸ hv⟩,
   fun ⟨n, σ, hc, hs, hv⟩ => ⟨n, σ, hc, hs, (h n σ).symm ▸ hv⟩⟩

/-- **Q3**: where the joint and binding meanings agree on every run (no atom is posted), the
two readings give the same answers, so choosing the reading by the query (R5) can't change
the meaning of an atom-free query. -/
theorem answers_iff_answersA_of {α β : Type} [Semantics α β] [JointSem α β] {S : TypingCtx}
    {P : Program α} {v : β}
    (h : ∀ n σ, JointSem.semA σ (P n Supply.root) = Semantics.sem σ (P n Supply.root)) :
    answers S P v ↔ answersA S P v :=
  (answersWith_congr (fun n σ => (h n σ).symm))

/-- info: 'KicsLean.answers.raw' does not depend on any axioms -/
#guard_msgs in #print axioms answers.raw
/-- info: 'KicsLean.wellTyped_of_noData' does not depend on any axioms -/
#guard_msgs in #print axioms wellTyped_of_noData
/-- info: 'KicsLean.answers_iff_raw_of_noData' does not depend on any axioms -/
#guard_msgs in #print axioms answers_iff_raw_of_noData

/-- info: 'KicsLean.answersA_iff_with' does not depend on any axioms -/
#guard_msgs in #print axioms answersA_iff_with
/-- info: 'KicsLean.answersWith_congr' does not depend on any axioms -/
#guard_msgs in #print axioms answersWith_congr
/-- info: 'KicsLean.answers_iff_answersA_of' does not depend on any axioms -/
#guard_msgs in #print axioms answers_iff_answersA_of

end KicsLean
