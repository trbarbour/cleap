import Cleap.Bridge.REP18Envs
import Cleap.Bridge.REP20Table

/-!
# Cleap.Bridge.REP99Labels: labels of separately supplied pieces (step REP99)

doc/TASK-LEAN-AFTER-976.md (#1017); doc/DESIGN.md D24, D33, Q22. In the language of step C6 a choice carries a number,
its label, and a run shows it. Nothing in the language says that two choices have different ones. Several results need
that a piece has no label of its environment (`Tm.Avoids`, step REP18). Here is what the text can show.

* `labels t`: the labels in the text, with multiplicity. `avoids_iff`: `Tm.Avoids` says that a label isn't among them.
* **`seen_in_text`**: a run of a closed program shows only labels of its text. `Tm.Avoids` is about the text, so this
  is why it says something about runs.
* **`Within S t`, the discipline**: the text has only labels of the region `S`. Each piece is checked on its own.
  **`within_avoids`**: if the regions are disjoint, one piece has no label of the other. **`regions_iff`**: two pieces
  have no common label exactly if there are such regions, so nothing is lost.
* `fill`: programs put in for the names of a piece. **`fill_labels`**, `fill_within`: no new label comes about, and the
  discipline is kept. Different labels within each piece (`Nodup`) are no such discipline
  (`Cleap/Tests/REP99Pieces.lean`).
* `next`: a label that a list doesn't have. **`one_test_next`**: step REP18's test for all environments, where the
  environment can be chosen, needs no premise on labels.
* `apart n t`: a piece moved to labels from `n` on. **`of_apart`**: if two pieces agree there, under an environment and
  a client with labels below `n`, they agree with their own labels. The other direction is false.
-/

namespace Cleap.Trace.Obs.Supplied

open KicsLean
open Cleap.Trace.See (relabel seen Seen)

/-! ## The labels in a text -/

/-- The labels of all choices in the text, with multiplicity. -/
def labels : {Γ : Ctx} → {a : Ty} → Tm Γ a → List Nat
  | _, _, .lit _ => []
  | _, _, .choice i e₀ e₁ => i :: (labels e₀ ++ labels e₁)
  | _, _, .ite c e₀ e₁ => labels c ++ (labels e₀ ++ labels e₁)
  | _, _, .pair e₁ e₂ => labels e₁ ++ labels e₂
  | _, _, .fst e => labels e
  | _, _, .snd e => labels e
  | _, _, .var _ => []
  | _, _, .call _ => []
  | _, _, .letS e e' => labels e ++ labels e'
  | _, _, .letN e e' => labels e ++ labels e'

theorem two_avoid {k : Nat} {l l' : List Nat} : k ∉ l ++ l' ↔ k ∉ l ∧ k ∉ l' := by
  rw [List.mem_append, not_or]

/-- **`Tm.Avoids` of step REP18**, with the list. -/
theorem avoids_iff {k : Nat} : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a), Tm.Avoids k t = true ↔ k ∉ labels t
  | _, _, .lit _ => iff_of_true rfl List.not_mem_nil
  | _, _, .choice i e₀ e₁ => by
    rw [Tm.Avoids, labels, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, avoids_iff e₀, avoids_iff e₁,
      List.mem_cons, not_or, two_avoid, and_assoc]
    exact and_congr ne_comm Iff.rfl
  | _, _, .ite c e₀ e₁ => by
    rw [Tm.Avoids, labels, Bool.and_eq_true, Bool.and_eq_true, avoids_iff c, avoids_iff e₀, avoids_iff e₁, two_avoid,
      two_avoid, and_assoc]
  | _, _, .pair e₁ e₂ => by rw [Tm.Avoids, labels, Bool.and_eq_true, avoids_iff e₁, avoids_iff e₂, two_avoid]
  | _, _, .fst e => avoids_iff e
  | _, _, .snd e => avoids_iff e
  | _, _, .var _ => iff_of_true rfl List.not_mem_nil
  | _, _, .call _ => iff_of_true rfl List.not_mem_nil
  | _, _, .letS e e' => by rw [Tm.Avoids, labels, Bool.and_eq_true, avoids_iff e, avoids_iff e', two_avoid]
  | _, _, .letN e e' => by rw [Tm.Avoids, labels, Bool.and_eq_true, avoids_iff e, avoids_iff e', two_avoid]

theorem labels_relabel (ρ : Nat → Nat) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a), labels (relabel ρ t) = (labels t).map ρ
  | _, _, .lit _ => rfl
  | _, _, .choice _ e₀ e₁ => by
    rw [relabel, labels, labels, labels_relabel ρ e₀, labels_relabel ρ e₁, List.map_cons, List.map_append]
  | _, _, .ite c e₀ e₁ => by
    rw [relabel, labels, labels, labels_relabel ρ c, labels_relabel ρ e₀, labels_relabel ρ e₁, List.map_append,
      List.map_append]
  | _, _, .pair e₁ e₂ => by
    rw [relabel, labels, labels, labels_relabel ρ e₁, labels_relabel ρ e₂, List.map_append]
  | _, _, .fst e => labels_relabel ρ e
  | _, _, .snd e => labels_relabel ρ e
  | _, _, .var _ => rfl
  | _, _, .call _ => rfl
  | _, _, .letS e e' => by rw [relabel, labels, labels, labels_relabel ρ e, labels_relabel ρ e', List.map_append]
  | _, _, .letN e e' => by rw [relabel, labels, labels, labels_relabel ρ e, labels_relabel ρ e', List.map_append]

theorem relabel_relabel (ρ σ : Nat → Nat) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a),
    relabel σ (relabel ρ t) = relabel (fun i => σ (ρ i)) t
  | _, _, .lit _ => rfl
  | _, _, .choice _ e₀ e₁ => by simp only [relabel, relabel_relabel ρ σ e₀, relabel_relabel ρ σ e₁]
  | _, _, .ite c e₀ e₁ => by
    simp only [relabel, relabel_relabel ρ σ c, relabel_relabel ρ σ e₀, relabel_relabel ρ σ e₁]
  | _, _, .pair e₁ e₂ => by simp only [relabel, relabel_relabel ρ σ e₁, relabel_relabel ρ σ e₂]
  | _, _, .fst e => congrArg Tm.fst (relabel_relabel ρ σ e)
  | _, _, .snd e => congrArg Tm.snd (relabel_relabel ρ σ e)
  | _, _, .var _ => rfl
  | _, _, .call _ => rfl
  | _, _, .letS e e' => by simp only [relabel, relabel_relabel ρ σ e, relabel_relabel ρ σ e']
  | _, _, .letN e e' => by simp only [relabel, relabel_relabel ρ σ e, relabel_relabel ρ σ e']

/-- Only the labels in the text matter. -/
theorem relabel_fixed {ρ : Nat → Nat} : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a), (∀ i ∈ labels t, ρ i = i) →
    relabel ρ t = t
  | _, _, .lit _, _ => rfl
  | _, _, .choice i e₀ e₁, h => by
    rw [relabel, h i List.mem_cons_self,
      relabel_fixed e₀ fun j hj => h j (List.mem_cons_of_mem _ (List.mem_append_left _ hj)),
      relabel_fixed e₁ fun j hj => h j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))]
  | _, _, .ite c e₀ e₁, h => by
    rw [relabel, relabel_fixed c fun j hj => h j (List.mem_append_left _ hj),
      relabel_fixed e₀ fun j hj => h j (List.mem_append_right _ (List.mem_append_left _ hj)),
      relabel_fixed e₁ fun j hj => h j (List.mem_append_right _ (List.mem_append_right _ hj))]
  | _, _, .pair e₁ e₂, h => by
    rw [relabel, relabel_fixed e₁ fun j hj => h j (List.mem_append_left _ hj),
      relabel_fixed e₂ fun j hj => h j (List.mem_append_right _ hj)]
  | _, _, .fst e, h => congrArg Tm.fst (relabel_fixed e h)
  | _, _, .snd e, h => congrArg Tm.snd (relabel_fixed e h)
  | _, _, .var _, _ => rfl
  | _, _, .call _, _ => rfl
  | _, _, .letS e e', h => by
    rw [relabel, relabel_fixed e fun j hj => h j (List.mem_append_left _ hj),
      relabel_fixed e' fun j hj => h j (List.mem_append_right _ hj)]
  | _, _, .letN e e', h => by
    rw [relabel, relabel_fixed e fun j hj => h j (List.mem_append_left _ hj),
      relabel_fixed e' fun j hj => h j (List.mem_append_right _ hj)]

/-! ## The labels in a run -/

/-- All labels that an outcome shows are in the list. -/
def ShowsOnly (l : List Nat) {α : Type} : Out α → Prop
  | .ok _ log _ => ∀ ev ∈ log, ev.site ∈ l
  | .need i => i ∈ l
  | .stuck => True

theorem log_fixed {ρ : Nat → Nat} : ∀ {log : List Event},
    log.map eventView = (log.map eventView).map (fun d => (Option.map ρ d.1, d.2)) → ∀ ev ∈ log, ρ ev.site = ev.site
  | [], _, _, hm => absurd hm List.not_mem_nil
  | _ :: _, h, ev, hm => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (Option.some.inj (congrArg Prod.fst h₁)).symm
    · exact log_fixed h₂ ev hm

/-- **A run shows only labels of the text.** Change every other number: the text stays, so the run does. -/
theorem seen_in_text {a : Ty} (e : Tm [] a) (ks : List Bool) : ShowsOnly (labels e) (outcome (run e ks)) := by
  let ρ : Nat → Nat := fun i => if i ∈ labels e then i else i + 1
  have fixed : ∀ i, ρ i = i → i ∈ labels e := fun i h => Decidable.byContradiction fun no =>
    Nat.succ_ne_self i ((ite_eq_right no).symm.trans h)
  have h := See.outcome_relabel (ρ := ρ) e ks
  rw [relabel_fixed e fun i hi => ite_eq_left hi] at h
  revert h
  cases outcome (run e ks) with
  | stuck => exact fun _ => trivial
  | need i => exact fun h => fixed i (Option.some.inj (Seen.need.inj h)).symm
  | ok v log r => exact fun h ev hm => fixed _ (log_fixed (Seen.ok.inj h).2.1 ev hm)

/-! ## The discipline: a region for each piece -/

/-- **The text has only labels of the region `S`.** This looks at one piece alone. -/
def Within (S : Nat → Bool) {Γ : Ctx} {a : Ty} (t : Tm Γ a) : Bool := (labels t).all S

theorem within_iff {S : Nat → Bool} {Γ : Ctx} {a : Ty} {t : Tm Γ a} : Within S t = true ↔ ∀ i ∈ labels t, S i = true :=
  List.all_eq_true

variable {Γ Δ : Ctx} {a b : Ty}

/-- **Disjoint regions**: a label of one piece isn't in the other, in the form that `Tm.Avoids` has. -/
theorem within_avoids {S T : Nat → Bool} (hST : ∀ i, S i = true → T i = false) {d : Tm Γ a} {e : Tm Δ b}
    (hd : Within S d = true) (he : Within T e = true) : ∀ k, Tm.Avoids k d = false → Tm.Avoids k e = true := by
  intro k h
  refine (avoids_iff e).mpr fun hk => ?_
  have hk' : k ∈ labels d := Decidable.byContradiction fun no => by
    rw [(avoids_iff d).mpr no] at h; exact nomatch h
  exact nomatch (within_iff.mp he k hk).symm.trans (hST k (within_iff.mp hd k hk'))

/-- **No common label, exactly if there are such regions.** One region is enough, with its complement. -/
theorem regions_iff {d : Tm Γ a} {e : Tm Δ b} : (∀ k, Tm.Avoids k d = false → Tm.Avoids k e = true) ↔
    ∃ S : Nat → Bool, Within S d = true ∧ Within (fun i => !S i) e = true := by
  constructor
  · intro h
    refine ⟨fun i => decide (i ∈ labels d), within_iff.mpr fun i hi => decide_eq_true hi,
      within_iff.mpr fun i hi => ?_⟩
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hd
    refine (avoids_iff e).mp (h i ?_) hi
    cases c : Tm.Avoids i d with
    | false => rfl
    | true => exact absurd hd ((avoids_iff d).mp c)
  · rintro ⟨S, hd, he⟩
    exact within_avoids (T := fun i => !S i) (fun i hi => by rw [hi]; rfl) hd he

/-- **Different labels in the whole program** give the same. This looks at both pieces at once. -/
theorem distinct_avoids {d : Tm Γ a} {e : Tm Δ b} (h : (labels d ++ labels e).Nodup) :
    ∀ k, Tm.Avoids k d = false → Tm.Avoids k e = true := by
  intro k hk
  refine (avoids_iff e).mpr fun he => ?_
  refine (List.nodup_append.mp h).2.2 k (Decidable.byContradiction fun no => ?_) k he rfl
  rw [(avoids_iff d).mpr no] at hk; exact nomatch hk

/-! ## Programs put in for names -/

/-- The type of what a name stands for. -/
def _root_.Cleap.Trace.Bind.ty : Bind → Ty
  | .shared a => a
  | .code a => a

/-- A name as a program. -/
def name : (c : Bind) → Tm (c :: Γ) c.ty
  | .shared _ => .var .here
  | .code _ => .call .here

/-- Under a binder. -/
def lift (r : ∀ c, Var Γ c → Var Δ c) (b : Bind) : ∀ c, Var (b :: Γ) c → Var (b :: Δ) c
  | _, .here => .here
  | c, .there x => .there (r c x)

/-- The program with other names. -/
def rename : {Γ Δ : Ctx} → {a : Ty} → (∀ c, Var Γ c → Var Δ c) → Tm Γ a → Tm Δ a
  | _, _, _, _, .lit b => .lit b
  | _, _, _, r, .choice i e₀ e₁ => .choice i (rename r e₀) (rename r e₁)
  | _, _, _, r, .ite c e₀ e₁ => .ite (rename r c) (rename r e₀) (rename r e₁)
  | _, _, _, r, .pair e₁ e₂ => .pair (rename r e₁) (rename r e₂)
  | _, _, _, r, .fst e => .fst (rename r e)
  | _, _, _, r, .snd e => .snd (rename r e)
  | _, _, _, r, .var x => .var (r _ x)
  | _, _, _, r, .call x => .call (r _ x)
  | _, _, _, r, .letS e e' => .letS (rename r e) (rename (lift r _) e')
  | _, _, _, r, .letN e e' => .letN (rename r e) (rename (lift r _) e')

/-- What is put in for each name. -/
abbrev Filling (Γ Δ : Ctx) : Type := ∀ c, Var Γ c → Tm Δ c.ty

def Filling.under (σ : Filling Γ Δ) (b : Bind) : Filling (b :: Γ) (b :: Δ)
  | _, .here => name b
  | c, .there x => rename (fun _ => .there) (σ c x)

/-- **Programs put in for the names**, at each use a copy. -/
def fill : {Γ Δ : Ctx} → {a : Ty} → Filling Γ Δ → Tm Γ a → Tm Δ a
  | _, _, _, _, .lit b => .lit b
  | _, _, _, σ, .choice i e₀ e₁ => .choice i (fill σ e₀) (fill σ e₁)
  | _, _, _, σ, .ite c e₀ e₁ => .ite (fill σ c) (fill σ e₀) (fill σ e₁)
  | _, _, _, σ, .pair e₁ e₂ => .pair (fill σ e₁) (fill σ e₂)
  | _, _, _, σ, .fst e => .fst (fill σ e)
  | _, _, _, σ, .snd e => .snd (fill σ e)
  | _, _, _, σ, .var x => σ _ x
  | _, _, _, σ, .call x => σ _ x
  | _, _, _, σ, .letS e e' => .letS (fill σ e) (fill (σ.under _) e')
  | _, _, _, σ, .letN e e' => .letN (fill σ e) (fill (σ.under _) e')

theorem rename_labels : ∀ {Γ Δ : Ctx} {a : Ty} (r : ∀ c, Var Γ c → Var Δ c) (t : Tm Γ a),
    labels (rename r t) = labels t
  | _, _, _, _, .lit _ => rfl
  | _, _, _, r, .choice _ e₀ e₁ => by rw [rename, labels, labels, rename_labels r e₀, rename_labels r e₁]
  | _, _, _, r, .ite c e₀ e₁ => by
    rw [rename, labels, labels, rename_labels r c, rename_labels r e₀, rename_labels r e₁]
  | _, _, _, r, .pair e₁ e₂ => by rw [rename, labels, labels, rename_labels r e₁, rename_labels r e₂]
  | _, _, _, r, .fst e => rename_labels r e
  | _, _, _, r, .snd e => rename_labels r e
  | _, _, _, _, .var _ => rfl
  | _, _, _, _, .call _ => rfl
  | _, _, _, r, .letS e e' => by rw [rename, labels, labels, rename_labels r e, rename_labels _ e']
  | _, _, _, r, .letN e e' => by rw [rename, labels, labels, rename_labels r e, rename_labels _ e']

/-- **No new label**: what holds of all labels of a piece, and of all that are put in, holds of those of the result. -/
theorem fill_labels {S : Nat → Prop} : ∀ {Γ Δ : Ctx} {a : Ty} {σ : Filling Γ Δ} (t : Tm Γ a),
    (∀ i ∈ labels t, S i) → (∀ c x, ∀ i ∈ labels (σ c x), S i) → ∀ i ∈ labels (fill σ t), S i
  | _, _, _, _, .lit _, _, _ => fun _ h => absurd h List.not_mem_nil
  | _, _, _, _, .choice i e₀ e₁, h, hσ => fun j hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h _ List.mem_cons_self
    · rcases List.mem_append.mp hj with hj | hj
      · exact fill_labels e₀ (fun j hj => h j (List.mem_cons_of_mem _ (List.mem_append_left _ hj))) hσ j hj
      · exact fill_labels e₁ (fun j hj => h j (List.mem_cons_of_mem _ (List.mem_append_right _ hj))) hσ j hj
  | _, _, _, _, .ite c e₀ e₁, h, hσ => fun j hj => by
    rcases List.mem_append.mp hj with hj | hj
    · exact fill_labels c (fun j hj => h j (List.mem_append_left _ hj)) hσ j hj
    · rcases List.mem_append.mp hj with hj | hj
      · exact fill_labels e₀ (fun j hj => h j (List.mem_append_right _ (List.mem_append_left _ hj))) hσ j hj
      · exact fill_labels e₁ (fun j hj => h j (List.mem_append_right _ (List.mem_append_right _ hj))) hσ j hj
  | _, _, _, _, .pair e₁ e₂, h, hσ => fun j hj => (List.mem_append.mp hj).elim
      (fill_labels e₁ (fun j hj => h j (List.mem_append_left _ hj)) hσ j)
      (fill_labels e₂ (fun j hj => h j (List.mem_append_right _ hj)) hσ j)
  | _, _, _, _, .fst e, h, hσ => fill_labels e h hσ
  | _, _, _, _, .snd e, h, hσ => fill_labels e h hσ
  | _, _, _, _, .var x, _, hσ => hσ _ x
  | _, _, _, _, .call x, _, hσ => hσ _ x
  | _, _, _, _, .letS e e', h, hσ => fun j hj => (List.mem_append.mp hj).elim
      (fill_labels e (fun j hj => h j (List.mem_append_left _ hj)) hσ j)
      (fill_labels e' (fun j hj => h j (List.mem_append_right _ hj)) (fun
        | _, .here => fun _ hi => absurd hi List.not_mem_nil
        | c, .there x => fun i hi => hσ c x i (by rwa [Filling.under, rename_labels] at hi)) j)
  | _, _, _, _, .letN e e', h, hσ => fun j hj => (List.mem_append.mp hj).elim
      (fill_labels e (fun j hj => h j (List.mem_append_left _ hj)) hσ j)
      (fill_labels e' (fun j hj => h j (List.mem_append_right _ hj)) (fun
        | _, .here => fun _ hi => absurd hi List.not_mem_nil
        | c, .there x => fun i hi => hσ c x i (by rwa [Filling.under, rename_labels] at hi)) j)

/-- **The discipline is kept.** So is `Tm.Avoids`, with `S` the numbers other than `k`. -/
theorem fill_within {S : Nat → Bool} {σ : Filling Γ Δ} {t : Tm Γ a} (h : Within S t = true)
    (hσ : ∀ c x, Within S (σ c x) = true) : Within S (fill σ t) = true :=
  within_iff.mpr (fill_labels t (within_iff.mp h) fun c x => within_iff.mp (hσ c x))

theorem fill_avoids {k : Nat} {σ : Filling Γ Δ} {t : Tm Γ a} (h : Tm.Avoids k t = true)
    (hσ : ∀ c x, Tm.Avoids k (σ c x) = true) : Tm.Avoids k (fill σ t) = true :=
  (avoids_iff _).mpr fun hk => fill_labels (S := (· ≠ k)) t (fun _ hi e => (avoids_iff t).mp h (e ▸ hi))
    (fun c x _ hi e => (avoids_iff _).mp (hσ c x) (e ▸ hi)) k hk rfl

/-! ## A label that isn't there -/

/-- One more than all of them. -/
def next : List Nat → Nat
  | [] => 0
  | i :: l => max (i + 1) (next l)

theorem lt_next : ∀ {l : List Nat} {i : Nat}, i ∈ l → i < next l
  | _ :: _, _, .head _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
  | _ :: _, _, .tail _ h => Nat.lt_of_lt_of_le (lt_next h) (Nat.le_max_right ..)

theorem next_avoids {t : Tm Γ a} {l : List Nat} (h : ∀ i ∈ labels t, i ∈ l) : Tm.Avoids (next l) t = true :=
  (avoids_iff t).mpr fun hk => Nat.lt_irrefl _ (lt_next (h _ hk))

/-- **Step REP18's one test, for any two pieces.** The environment of the test is ours, so its label can be computed. -/
theorem one_test_next (e e' : Tm [.shared .bit] .bit) :
    Agree (.letS (coinAt (next (labels e ++ labels e'))) e) (.letS (coinAt (next (labels e ++ labels e'))) e') ↔
    (∀ (d : Tm [] .bit) {b : Ty} (t : Tm [.shared .bit, .shared .bit] b),
      Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) ∧
    (∀ (d : Tm [] .bit) {b : Ty} (t : Tm [.code .bit, .shared .bit] b),
      Agree (.letS d (.letN e t)) (.letS d (.letN e' t))) :=
  one_test (next_avoids fun _ => List.mem_append_left _) (next_avoids fun _ => List.mem_append_right _)

/-! ## A piece moved to labels of its own -/

/-- The piece with all labels `n` higher. -/
def apart (n : Nat) (t : Tm Γ a) : Tm Γ a := relabel (· + n) t

/-- It has no label below `n`, whatever it had. -/
theorem apart_avoids {n k : Nat} (h : k < n) (t : Tm Γ a) : Tm.Avoids k (apart n t) = true := by
  refine (avoids_iff _).mpr fun hk => ?_
  rw [apart, labels_relabel] at hk
  obtain ⟨i, _, e⟩ := List.mem_map.mp hk
  have : i + n = k := e
  omega

/-- So for each environment there is a place to move to. -/
theorem apart_next (d : Tm Δ b) (e : Tm Γ a) :
    ∀ k, Tm.Avoids k d = false → Tm.Avoids k (apart (next (labels d)) e) = true := fun k h =>
  apart_avoids (lt_next (Decidable.byContradiction fun no => by
    rw [(avoids_iff d).mpr no] at h; exact nomatch h)) e

/-- The way back. -/
def back (n i : Nat) : Nat := if i < n then i else i - n

theorem back_apart (n : Nat) (t : Tm Γ a) : relabel (back n) (apart n t) = t := by
  rw [apart, relabel_relabel]
  refine relabel_fixed t fun i _ => ?_
  show (if i + n < n then i + n else i + n - n) = i
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left ..)), Nat.add_sub_cancel]

theorem back_low {n : Nat} {t : Tm Γ a} (h : ∀ i ∈ labels t, i < n) : relabel (back n) t = t :=
  relabel_fixed t fun i hi => ite_eq_left (h i hi)

/-- **Agreement with labels of their own is agreement with the labels as they are.** Labels can be made equal without
loss (step REP20). The environment and the client keep theirs, which are below `n`. -/
theorem of_apart {n : Nat} {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] a} {t : Tm [.shared a, .shared c] b}
    (hd : ∀ i ∈ labels d, i < n) (ht : ∀ i ∈ labels t, i < n)
    (h : Agree (.letS d (.letS (apart n e) t)) (.letS d (.letS (apart n e') t))) :
    Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) := by
  have h := See.relabel_agree_of (ρ := back n) h
  simp only [relabel, back_apart, back_low hd, back_low ht] at h
  exact h

/-- The same for a client that runs the piece at each use. -/
theorem of_apart_code {n : Nat} {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] a} {t : Tm [.code a, .shared c] b}
    (hd : ∀ i ∈ labels d, i < n) (ht : ∀ i ∈ labels t, i < n)
    (h : Agree (.letS d (.letN (apart n e) t)) (.letS d (.letN (apart n e') t))) :
    Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) := by
  have h := See.relabel_agree_of (ρ := back n) h
  simp only [relabel, back_apart, back_low hd, back_low ht] at h
  exact h

end Cleap.Trace.Obs.Supplied
