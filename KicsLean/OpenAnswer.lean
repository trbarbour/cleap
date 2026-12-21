import KicsLean.SearchSound
import KicsLean.SemLemmas
import KicsLean.Transport
import KicsLean.Numerals
theorem CleapLibraryModule.KicsLean.OpenAnswer.runtime : True := trivial

/-!
# KicsLean.OpenAnswer: coverage, residual answers and absence (step R1)

doc/TASK-R1.md, K1–K5; doc/DESIGN.md, Meaning ("An answer denotes a relation"), L17, L19.

* **K1** `Covers r v`: some reported answer and *one* coherent valuation `σ` with `σ ⊨ D` and
  `Instance σ a.value v`. The same shape as the coverage half of `Refining.search_exact`.
* **K2** `N.L.residual`: an answer is residual when its value, resolved through its map,
  contains a hole that the map leaves undecided. Decidable, so the kernel checks it on a run.
* **K4** `Refining.covers_iff`: for a good refining program whose search reports exhaustive,
  coverage is exactly a relation `R`, given soundness (every answer of the program satisfies
  `R`) and a *search-free* success theorem (every `v` with `R v` is the value of the program
  under one coherent valuation at every fuel from some `m₀` on). The threshold of
  `Refining.search_exact` and `m₀` are combined by taking the maximum; the run's answers are
  never enumerated.
* **Absence** `Refining.not_answers_of_empty`: an exhaustive run with no answers proves that
  the program has no answer at any fuel, given that values survive refinement
  (`N.L.sem_approx` for the reference).
* **D10, no fuel** `N.L.need_unify`: the guard of `a =:= b` demands no fuel under any
  valuation (`Bool.L.need` is `0`). This bounds the guard's demand in G1 and P2.
-/

namespace KicsLean

/-! ## K1: coverage -/

/-- **K1.** `v` is covered by a reported answer of `r`: one coherent valuation satisfies the
answer's map and gives the answer's value the value `v` (L17: one valuation for the whole
answer, never one per coordinate). -/
def Covers {α β : Type} [Semantics α β] (r : SearchResult α) (v : β) : Prop :=
  ∃ a ∈ r.answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧ Instance σ a.value v

/-! ## K4: coverage of an exhaustive search, from a search-free success theorem -/

section Coverage

variable {α β : Type} [Normalize α] [Semantics α β] [Agrees α β] [Completes α β]
  [ApproxOrder α] [LawfulProbe α]

/-- **K4.** Coverage of an exhaustive search is exactly `R`, given soundness of the program's
denotation for `R` and a search-free success theorem with an explicit valuation (K5) and a
fuel threshold `m₀`. The search's own threshold `n₀` (`Refining.search_exact`) is met by
taking fuel `max n₀ m₀`. -/
theorem Refining.covers_iff (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (k budget : Nat)
    (hex : (P.search k budget).flags.exhaustive = true) (R : β → Prop)
    (hsound : ∀ v, answersRaw P.run v → R v)
    (hsucc : ∀ v, R v → ∃ (σ : Valuation) (m₀ : Nat), Coherent σ ∧
      ∀ m, m₀ ≤ m → Semantics.sem σ (P.run m Supply.root) = .value v) (v : β) :
    Covers (P.search k budget) v ↔ R v := by
  obtain ⟨n₀, hexact⟩ := Refining.search_exact P hG k budget hex
  constructor
  · intro h
    exact hsound v ((hexact v).1 h)
  · intro hv
    obtain ⟨σ, m₀, hσ, hm⟩ := hsucc v hv
    exact (hexact v).2 ⟨max n₀ m₀, σ, Nat.le_max_left _ _, hσ,
      hm _ (Nat.le_max_right _ _)⟩

omit [LawfulProbe α] in
/-- Soundness of coverage alone (S2), for any run, exhaustive or not. -/
theorem Refining.answers_of_covers (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (k budget : Nat) {v : β}
    (h : Covers (P.search k budget) v) : answersRaw P.run v := by
  obtain ⟨a, ha, σ, hσ, hs, hi⟩ := h
  exact Refining.search_answers P hG k budget a ha σ v hσ hs hi

/-! ## Absence -/

/-- **Absence.** If a good refining program's search is exhaustive and reports no answer, the
program has no answer at all, at any fuel: from the threshold on by E2
(`Refining.search_complete`), and below it because a value survives refinement (`hmono`). -/
theorem Refining.not_answers_of_empty (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (k budget : Nat)
    (hex : (P.search k budget).flags.exhaustive = true)
    (hnil : (P.search k budget).answers = [])
    (hmono : ∀ (σ : Valuation) {t t' : α} {v : β}, ApproxOrder.le t t' →
      Semantics.sem σ t = .value v → Semantics.sem σ t' = .value v) (v : β) :
    ¬ answersRaw P.run v := by
  rintro ⟨m, σ, hσ, hv⟩
  obtain ⟨n₀, _, hcov⟩ := Refining.search_complete P hG k budget hex
  have hv' : Semantics.sem σ (P.run (max n₀ m) Supply.root) = .value v :=
    hmono σ (P.refines Supply.root (Nat.le_max_right _ _)) hv
  obtain ⟨a, ha, _⟩ := hcov _ (Nat.le_max_left _ _) σ v hσ hv'
  rw [hnil] at ha
  cases ha

end Coverage

/-! ## Values survive refinement (reference `N.L`) -/

/-- A value of a term is a value of every refinement of it: refinement only replaces `cut`s. -/
theorem N.L.sem_approx (σ : Valuation) {t t' : N.L} (h : N.L.Approx t t') :
    ∀ {v : Nat}, N.L.sem σ t = .value v → N.L.sem σ t' = .value v := by
  induction h with
  | cut _ => intro v hv; cases hv
  | zero => exact id
  | @succ a _ _ ih =>
    intro v hv
    simp only [N.L.sem] at hv ⊢
    cases hx : N.L.sem σ a with
    | value w =>
      rw [hx] at hv
      rw [ih hx]
      exact hv
    | fail => rw [hx] at hv; cases hv
    | cut => rw [hx] at hv; cases hv
  | choice _ ih =>
    intro v hv
    simp only [N.L.sem] at hv ⊢
    split at hv
    · rename_i q _
      exact ih q hv
    · cases hv
  | fail => exact id
  | hole _ => exact id
  | guard _ ih =>
    intro v hv
    simp only [N.L.sem] at hv ⊢
    replace hv := Constraint.gate_value_if hv
    split at hv
    · rename_i hc
      rw [Constraint.gate_eq_of_holds hc]
      exact ih hv
    · cases hv

/-! ## D10: `=:=` demands no fuel -/

namespace N.L

variable {σ : Valuation}

theorem need_bindK {k : UnifyK} (hk : ∀ bs, Bool.L.need σ (k bs) = 0) :
    ∀ (i : ID) (b : N.L) (bs : Binds), Bool.L.need σ (bindK i b bs k) = 0
  | _, .zero, _ => hk _
  | i, .succ b, bs => need_bindK hk (i.child 0) b _
  | i, .hole j, bs => by
    simp only [bindK]
    split
    · exact hk _
    · exact hk _
  | i, .choice j ars alts, bs => by
    simp only [bindK, Bool.L.need]
    split
    · exact need_bindK hk i _ bs
    · rfl
  | _, .fail, _ => rfl
  | i, .guard g c x, bs => by
    simp only [bindK, Bool.L.need]
    exact need_bindK hk i x bs
  | _, .cut, _ => rfl

theorem need_unifyZero {k : UnifyK} (hk : ∀ bs, Bool.L.need σ (k bs) = 0) :
    ∀ (b : N.L) (bs : Binds), Bool.L.need σ (unifyZero b bs k) = 0
  | .zero, _ => hk _
  | .succ _, _ => rfl
  | .hole _, _ => hk _
  | .choice j ars alts, bs => by
    simp only [unifyZero, Bool.L.need]
    split
    · exact need_unifyZero hk _ bs
    · rfl
  | .fail, _ => rfl
  | .guard g c x, bs => by
    simp only [unifyZero, Bool.L.need]
    exact need_unifyZero hk x bs
  | .cut, _ => rfl

theorem need_unifySucc {rec : N.L → Binds → UnifyK → Bool.L} {a : N.L} {k : UnifyK}
    (hk : ∀ bs, Bool.L.need σ (k bs) = 0)
    (hrec : ∀ b bs, Bool.L.need σ (rec b bs k) = 0) :
    ∀ (b : N.L) (bs : Binds), Bool.L.need σ (unifySucc rec a b bs k) = 0
  | .zero, _ => rfl
  | .succ b, bs => hrec b bs
  | .hole j, bs => need_bindK hk j _ bs
  | .choice j ars alts, bs => by
    simp only [unifySucc, Bool.L.need]
    split
    · exact need_unifySucc hk hrec _ bs
    · rfl
  | .fail, _ => rfl
  | .guard g c x, bs => by
    simp only [unifySucc, Bool.L.need]
    exact need_unifySucc hk hrec x bs
  | .cut, _ => rfl

theorem need_unifyK {k : UnifyK} (hk : ∀ bs, Bool.L.need σ (k bs) = 0) :
    ∀ (a b : N.L) (bs : Binds), Bool.L.need σ (unifyK a b bs k) = 0
  | .zero, b, bs => need_unifyZero hk b bs
  | .succ a, b, bs => need_unifySucc hk (fun b' bs' => need_unifyK hk a b' bs') b bs
  | .hole i, b, bs => need_bindK hk i b bs
  | .choice i ars alts, b, bs => by
    simp only [unifyK, Bool.L.need]
    split
    · exact need_unifyK hk _ b bs
    · rfl
  | .fail, _, _ => rfl
  | .guard g c a, b, bs => by
    simp only [unifyK, Bool.L.need]
    exact need_unifyK hk a b bs
  | .cut, _, _ => rfl

theorem need_done (g : ID) (bs : Binds) : Bool.L.need σ (unify.done g bs) = 0 := by
  cases bs <;> rfl

/-- **D10, no fuel.** The guard of `a =:= b` on Peano numbers demands no fuel under any
valuation: unification binds holes and never narrows them. -/
theorem need_unify (s : Supply) (a b : N.L) : Bool.L.need σ (unify s a b) = 0 :=
  need_unifyK (need_done s.id) a b []

end N.L

/-! ## K2: residual answers (reference `N.L`) -/

namespace N.L

/-- An undecided hole occurs in a resolved value. -/
def hasOpenHole (D : DecisionMap) : N.L → Bool
  | .hole i => (D.decision i).isNone
  | .succ x => hasOpenHole D x
  | .guard _ _ x => hasOpenHole D x
  | _ => false

/-- **K2.** A value is residual under a map when resolving it through the map gives a term
with a hole the map leaves undecided. -/
def residual (D : DecisionMap) (t : N.L) : Bool :=
  match N.L.probe D t with
  | .value v => hasOpenHole D v
  | _ => false

end N.L

/-! ## Ground terms of numbers -/

open KicsLean (num)

theorem N.L.decode_num : ∀ k : Nat, N.L.decode (num k) = some k
  | 0 => rfl
  | k + 1 => by simp [num, N.L.decode, N.L.decode_num k]

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.Refining.covers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.covers_iff

/-- info: 'KicsLean.Refining.not_answers_of_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.not_answers_of_empty

/-- info: 'KicsLean.N.L.sem_approx' does not depend on any axioms -/
#guard_msgs in #print axioms N.L.sem_approx

/-- info: 'KicsLean.N.L.need_unify' does not depend on any axioms -/
#guard_msgs in #print axioms N.L.need_unify

end KicsLean
