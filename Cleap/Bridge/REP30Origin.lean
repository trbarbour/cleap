import Cleap.Bridge.REP7Text
import Cleap.Bridge.REP26Five
library_module bridge

/-!
# Cleap.Bridge.REP30Origin: what a proof can say of the text of a pair, and what it can't (step REP30)

doc/TASK-LEAN-AFTER-588.md, REP30; doc/DESIGN.md D24, D27, Q22. A bundle `Five e n` (step REP26) speaks of the term
`e`. Step REP7 relates a term with a written text: `Block.candidate_iff` says that the candidate of a text is the one
term that stands for it. Together they lead from a decision of a generated program to the operator that was written:

  identity, by the bundle's table, to the label of a choice of `e`, by the record of the text, to a place in the text.

* **`candidate_place`**: every place that `e` gives to an identity was written in the text. So was each that a table of
  a bundle has to give (`Five.place_written`).
* **`candidate_moved`**: moving the operators about in the text leaves the term alone, so **nothing that speaks of `e`
  knows where the text has its operators** (`no_offsets`). That part of the origin has to be kept beside the bundle.

Which text the programs were generated from isn't a question about terms, and no theorem here is about it. The programs
that look at it are in `Cleap/Tests/REP30Tools.lean`.
-/

namespace Cleap.Trace

/-! ## Every place of the candidate was written -/

section Place

variable {origin : Nat → Option Pos}

/-- Every place that the names of `Γ` give was written. -/
def RowWritten (origin : Nat → Option Pos) {Γ : Ctx} (π : Row PlaceName Γ) : Prop :=
  ∀ {a : Ty} (x : Var Γ (.code a)) (k : Nat) (rest : List Nat) {s : Nat}, π.get x k rest = some s →
    ∃ p, origin s = some p

theorem RowWritten.nil : RowWritten origin .nil := fun x => nomatch x

theorem RowWritten.shared {Γ : Ctx} {a : Ty} {π : Row PlaceName Γ} (h : RowWritten origin π) :
    RowWritten origin (.cons (b := .shared a) () π) := fun x k rest _ hs => match x, hs with
  | .there y, hs => h y k rest hs

theorem RowWritten.code {Γ : Ctx} {a : Ty} {π : Row PlaceName Γ} {f : Nat → List Nat → Option Nat}
    (hf : ∀ k rest {s}, f k rest = some s → ∃ p, origin s = some p) (h : RowWritten origin π) :
    RowWritten origin (.cons (b := .code a) f π) := fun x k rest _ hs => match x, hs with
  | .here, hs => hf k rest hs
  | .there y, hs => h y k rest hs

theorem Stands.place {d : Nat} {Γ : Ctx} {a : Ty} {ρ : Scope Γ} {w : Text} {t : Tm Γ a}
    (h : Stands origin d ρ w t) : ∀ (π : Row PlaceName Γ), RowWritten origin π → ∀ (n k : Nat) (rest : List Nat)
      {s : Nat}, t.place π n k rest = some s → ∃ p, origin s = some p := by
  induction h with
  | lit b => intro _ _ _ _ _ _ h; exact nomatch h
  | shared _ => intro _ _ _ _ _ _ h; exact nomatch h
  | run _ =>
    intro π hπ n k rest s h
    unfold Tm.place at h
    split at h
    · split at h
      · exact nomatch h
      · exact hπ _ _ _ h
    · exact nomatch h
  | choice hs _ _ ihl ihr =>
    intro π hπ n k rest s h
    unfold Tm.place at h
    split at h
    · exact ihl π hπ _ _ _ h
    split at h
    · exact ihr π hπ _ _ _ h
    split at h
    · split at h
      · cases h; exact ⟨_, hs⟩
      · exact nomatch h
    · exact nomatch h
  | pair _ _ ihl ihr =>
    intro π hπ n k rest s h
    unfold Tm.place at h
    split at h
    · exact ihl π hπ _ _ _ h
    · exact ihr π hπ _ _ _ h
  | letIn _ _ ihe ihw =>
    intro π hπ n k rest s h
    unfold Tm.place at h
    split at h
    · exact ihe π hπ _ _ _ h
    · exact ihw _ hπ.shared _ _ _ h

theorem StandsAll.place {q : Decl} {d : Nat} {Γ : Ctx} {ρ : Scope Γ} {ds : List Decl} {t : Tm Γ q.type}
    (h : StandsAll origin q d ρ ds t) : ∀ (π : Row PlaceName Γ), RowWritten origin π → ∀ (n k : Nat)
      (rest : List Nat) {s : Nat}, t.place π n k rest = some s → ∃ p, origin s = some p := by
  induction h with
  | query h => exact h.place
  | defn h _ ih =>
    intro π hπ n k rest s hs
    exact ih _ (RowWritten.code (fun k rest _ => h.place π hπ 0 k rest) hπ) n k rest hs

/-- **Every place of the candidate leads to an operator of the text.** -/
theorem Block.candidate_place (b : Block) (h : b.origins.Nodup) {t : Tm [] b.query.type} (ht : b.candidate = .ok t)
    {i : KicsLean.ID} {s : Nat} (hs : placeOf t i = some s) : ∃ p, b.originOf s = some p := by
  unfold placeOf at hs
  split at hs
  · split at hs
    · exact nomatch hs
    · exact ((b.candidate_iff h t).mp ht).place .nil RowWritten.nil _ _ _ hs
  · exact nomatch hs

end Place

/-! ## A closed pair of bits -/

/-- A text on its own, as the query of a block without definitions. -/
def pairBlock (name : String) (w : Text) : Block := ⟨[], name, .pair .bit .bit, w⟩

/-- **From an identity to the written operator**, for a bundle whose term is the candidate of the text: the table that
the bundle carries gives the label, and the text has an operator at the place of the label. -/
theorem Five.Five.place_written {name : String} {w : Text} {e : Tm [] (.pair .bit .bit)} {n : Nat} (f : Five.Five e n)
    (h : (pairBlock name w).origins.Nodup) (he : (pairBlock name w).candidate = .ok e) {i : KicsLean.ID} {s : Nat}
    (hs : placeOf e i = some s) : f.places i = some s ∧ ∃ p, (pairBlock name w).originOf s = some p :=
  ⟨f.origins i s hs, (pairBlock name w).candidate_place h he hs⟩

/-! ## The term doesn't know where the operators stand -/

/-- The text with its operators at other bytes. -/
def Text.moved (f : Nat → Nat) : Text → Text
  | .lit b => .lit b
  | .name x => .name x
  | .choice p l r => .choice (f p) (l.moved f) (r.moved f)
  | .pair l r => .pair (l.moved f) (r.moved f)
  | .letIn x e b => .letIn x (e.moved f) (b.moved f)

theorem Text.offsets_moved (f : Nat → Nat) : ∀ w : Text, (w.moved f).offsets = w.offsets.map f
  | .lit _ => rfl
  | .name _ => rfl
  | .choice _ l r => by rw [moved, offsets, l.offsets_moved f, r.offsets_moved f, offsets, List.map_append, List.map_cons]
  | .pair l r => by rw [moved, offsets, l.offsets_moved f, r.offsets_moved f, offsets, List.map_append]
  | .letIn _ e b => by rw [moved, offsets, e.offsets_moved f, b.offsets_moved f, offsets, List.map_append]

theorem Text.count_moved (f : Nat → Nat) (w : Text) : (w.moved f).count = w.count := by
  rw [← length_offsets, offsets_moved, List.length_map, length_offsets]

theorem Text.resolve_moved (f : Nat → Nat) : ∀ (w : Text) {Γ : Ctx} (ρ : Scope Γ) (n : Nat) {t : Typed Γ},
    w.resolve ρ n = .ok t → (w.moved f).resolve ρ n = .ok t
  | .lit _, _, _, _, _, h => h
  | .name _, _, _, _, _, h => h
  | .choice p l r, _, ρ, n, t, h => by
    unfold resolve at h
    split at h
    · cases h
    rename_i t hl
    split at h
    · cases h
    rename_i u hu
    unfold moved resolve
    rw [l.resolve_moved f ρ n hl]
    dsimp only
    rw [l.count_moved f, r.resolve_moved f ρ _ hu]
    dsimp only
    split at h
    · rename_i hty; cases h; exact dite_eq_left hty
    · cases h
  | .pair l r, _, ρ, n, t, h => by
    unfold resolve at h
    split at h
    · cases h
    rename_i t hl
    split at h
    · cases h
    rename_i u hu
    unfold moved resolve
    rw [l.resolve_moved f ρ n hl]
    dsimp only
    rw [l.count_moved f, r.resolve_moved f ρ _ hu]
    exact h
  | .letIn x e b, _, ρ, n, t, h => by
    unfold resolve at h
    split at h
    · cases h
    rename_i t hl
    split at h
    · cases h
    rename_i u hu
    unfold moved resolve
    rw [e.resolve_moved f ρ n hl]
    dsimp only
    rw [e.count_moved f, b.resolve_moved f _ _ hu]
    exact h

/-- **Two texts with their operators at different bytes have one term**, labels included. -/
theorem candidate_moved (f : Nat → Nat) (name : String) (w : Text) {e : Tm [] (.pair .bit .bit)}
    (h : (pairBlock name w).candidate = .ok e) : (pairBlock name (w.moved f)).candidate = .ok e := by
  unfold pairBlock Block.candidate resolveFrom Decl.resolve at h ⊢
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i t ht
  rw [w.resolve_moved f _ _ ht]
  exact h

/-- **The obstruction.** No function of the term gives the places of the text, so none of what a bundle `Five e n` states
does either: its statement has no more of the text than `e`. -/
theorem no_offsets : ¬ ∃ places : Tm [] (.pair .bit .bit) → List Pos, ∀ (name : String) (w : Text)
    (e : Tm [] (.pair .bit .bit)), (pairBlock name w).candidate = .ok e → places e = (pairBlock name w).origins := by
  intro ⟨places, h⟩
  let w : Text := .choice 0 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true))
  have h₀ := h "p" w _ rfl
  have h₁ := h "p" (w.moved (· + 1)) _ rfl
  exact nomatch h₀.symm.trans h₁

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Block.candidate_place' depends on axioms: [propext] -/
#guard_msgs in #print axioms Block.candidate_place
/-- info: 'Cleap.Trace.Five.Five.place_written' depends on axioms: [propext] -/
#guard_msgs in #print axioms Five.Five.place_written
/-- info: 'Cleap.Trace.candidate_moved' depends on axioms: [propext] -/
#guard_msgs in #print axioms candidate_moved
/-- info: 'Cleap.Trace.no_offsets' does not depend on any axioms -/
#guard_msgs in #print axioms no_offsets

end Cleap.Trace
