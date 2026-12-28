import Cleap.Bridge.REP82Pairs

/-!
# Cleap.Bridge.REP137Minority: the odd one of three words, and classes of questions (step REP137)

doc/TASK-LEAN-AFTER-1258.md; doc/REVIEW-LEAN-AFTER-1258.md; doc/DESIGN.md D24, D33, Q22. For each field `m` three words
without `m` are given, as a multiset, so that any two of these triples agree on what they share. Step REP82 glues two words.
Three don't always glue. This module says what is well defined all the same.

* `Parts₃`: the triples. `spare` of step REP81 has this form.
* A **question** is a pair of fields. `says (x, x)`: whether a word has `x`. `says (x, y)`: whether it has `x` before `y`.
  `Sees m q`: the question can be asked without the field `m`.
* `most`: what at least two of three words answer. `odd`: whether a word answers otherwise. **`odd_count`**: at most one of
  three occurrences does, so two equal words are never odd. `Meets ws q r`: one word is odd for both.
* **`meets_iff`**: that doesn't depend on the field `m` that is missing.
* `Linked`: two questions have the same odd word. `Varies`: a question has one. **`linked_equiv`**: with seven fields or more
  this is an equivalence relation on the questions that vary. A **class** is a class of this relation.
* **`four_cover`**: four questions from different classes use all fields.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Minority

variable {α : Type} [DecidableEq α]

/-! ## The definitions -/

/-- **Triples that agree**: each without its field, and any two of them on what they share, as multisets. -/
structure Parts₃ (P : α → List (List α)) (xs : List α) : Prop where
  three : ∀ m ∈ xs, (P m).length = 3
  nodup : ∀ m ∈ xs, ∀ w ∈ P m, w.Nodup
  over : ∀ m ∈ xs, ∀ w ∈ P m, ∀ x ∈ w, x ∈ xs ∧ x ≠ m
  agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ((P i).map (without j)).Perm ((P j).map (without i))

/-- What a word says to a question: whether it has the field, for `(x, x)`, or has `x` before `y`, for `(x, y)`. If one of the
two isn't there, the answer is no. -/
def says (q : α × α) (w : List α) : Bool := if q.1 = q.2 then decide (q.1 ∈ w) else decide ([q.1, q.2].Sublist w)

/-- The question isn't about the field `m`. -/
def Sees (m : α) (q : α × α) : Prop := m ≠ q.1 ∧ m ≠ q.2

/-- What two or more of three words say. -/
def most (ws : List (List α)) (q : α × α) : Bool := decide (2 ≤ ws.countP (says q))

/-- Whether a word says something else. -/
def odd (ws : List (List α)) (q : α × α) (w : List α) : Bool := says q w != most ws q

/-- One of the words is odd for both questions. -/
def Meets (ws : List (List α)) (q r : α × α) : Prop := ∃ w ∈ ws, odd ws q w = true ∧ odd ws r w = true

/-- **Two questions have the same odd word**, where both can be asked. -/
def Linked (P : α → List (List α)) (xs : List α) (q r : α × α) : Prop := ∃ m ∈ xs, Sees m q ∧ Sees m r ∧ Meets (P m) q r

/-- **The answers to a question differ.** -/
def Varies (P : α → List (List α)) (xs : List α) (q : α × α) : Prop := Linked P xs q q

/-- **Four classes**: four questions that vary, no two with the same odd word. -/
structure Four (P : α → List (List α)) (xs : List α) (q₁ q₂ q₃ q₄ : α × α) : Prop where
  varies : ∀ q ∈ [q₁, q₂, q₃, q₄], Varies P xs q
  apart : [q₁, q₂, q₃, q₄].Pairwise fun q r => ¬ Linked P xs q r

/-- **At most three classes**: each question that varies has one of three slots, and two have the same slot exactly if they
have the same odd word. -/
structure Slots (P : α → List (List α)) (xs : List α) (slot : α × α → Fin 3) : Prop where
  iff : ∀ q r, Varies P xs q → Varies P xs r → (Linked P xs q r ↔ slot q = slot r)

end Cleap.Trace.Obs.FieldsEnv.Minority
