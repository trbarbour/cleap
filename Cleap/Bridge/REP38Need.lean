import Cleap.Bridge.REP38Link
import Cleap.Bridge.REP38Parity

/-!
# Cleap.Bridge.REP38Need: one witness for every nesting and every naming (step REP38)

doc/TASK-LEAN-AFTER-654.md; doc/DESIGN.md D24, Q22.

* `Wit`: an environment and two pieces over the four labels `0` to `3`, with some fields hidden behind coins of their
  own. `Wit.agrees` computes in which orders the pieces agree.
* **`Wit.move`**: any list `p` of the four fields of a nesting `c` gives the witness the names in `p`. The programs agree
  in an order of the fields exactly if `Wit.agrees` says so of its labels. This is the relabelling that the symmetry
  between orders needs. It holds in every nesting.
* `labels`: all orders over the labels that can be meant, with the fields before the result in any order.
* `hits`: a list that meets each of some disjoint blocks is as long as their number.
-/

namespace Cleap.Trace.Obs.Coins

open KicsLean
open FieldsEnv

-- With this instance `i ∈ l` for labels would be decided by an equality whose laws use the axiom of choice.
attribute [-instance] Fin.instLinearOrderPackage

/-- An order over the labels: the fields before the result, and those after it. -/
abbrev Label : Type := List (Fin 4) × List (Fin 4)

/-! ## Several hidden fields -/

section Hidden

variable {α : Type} [DecidableEq α]

/-- The two pieces behind all of the fields `H`: only those who ask for all of these first see `e` or `e'`. -/
def hidden : List α → Piece α × Piece α → Piece α × Piece α
  | [], p => p
  | i :: H, p => (first i (hidden H p).1 (hidden H p).2, last i (hidden H p).1 (hidden H p).2)

theorem hidden_iff {F : α → Field} {κ : α → Fin 4} (p : Piece α × Piece α) (g t : List α) : ∀ (H : List α),
    (∀ i ∈ H, Own F i (κ i)) →
    (obs F (hidden H p).1 g t = obs F (hidden H p).2 g t ↔ ((∀ i ∈ H, i ∈ g) → obs F p.1 g t = obs F p.2 g t))
  | [], _ => ⟨fun h _ => h, fun h => h fun _ h => (List.not_mem_nil h).elim⟩
  | i :: H, o => by
    refine (hide_iff (o i List.mem_cons_self) _ _ g t).trans ?_
    rw [hidden_iff p g t H fun j hj => o j (List.mem_cons_of_mem _ hj), List.forall_mem_cons]
    exact ⟨fun h hi => h hi.1 hi.2, fun h hi hH => h ⟨hi, hH⟩⟩

end Hidden

/-! ## Witnesses -/

/-- An environment and two pieces over the labels. -/
structure Wit where
  /-- The fields that must come before the result, each with a coin of its own. -/
  behind : List (Fin 4)
  own : Fin 4 → Fin 4
  field : Fin 4 → Field
  pieces : Piece (Fin 4) × Piece (Fin 4)
  hides : ∀ i ∈ behind, field i = .wait (own i) ∧ ∀ j, j ≠ i → (field j).Avoids (own i)

/-- Whether the two pieces agree in this order. -/
def Wit.agrees (w : Wit) (o : Label) : Bool :=
  !(w.behind.all fun i => decide (i ∈ o.1)) || decide (obs w.field w.pieces.1 o.1 o.2 = obs w.field w.pieces.2 o.1 o.2)

theorem Wit.agrees_iff (w : Wit) (o : Label) : w.agrees o = true ↔
    obs w.field (hidden w.behind w.pieces).1 o.1 o.2 = obs w.field (hidden w.behind w.pieces).2 o.1 o.2 := by
  rw [hidden_iff (κ := w.own) _ _ _ _ fun i hi => ⟨(w.hides i hi).1, (w.hides i hi).2⟩]
  unfold agrees
  rw [Bool.or_eq_true_iff, decide_eq_true_iff, Bool.not_eq_true']
  constructor
  · rintro (h | h) hi
    · rw [List.all_eq_true.mpr fun i h => decide_eq_true (hi i h)] at h
      cases h
    · exact h
  · intro h
    cases ha : w.behind.all fun i => decide (i ∈ o.1) with
    | false => exact .inl rfl
    | true => exact .inr (h fun i hi => of_decide_eq_true (List.all_eq_true.mp ha i hi))

/-! ## Names for the labels -/

/-- The four fields of `c` in some order. -/
structure Names (c : Ty) where
  name : Fin 4 → Leaf c
  label : Leaf c → Fin 4
  label_name : ∀ i, label (name i) = i
  name_label : ∀ l, name (label l) = l

/-- The names in a list. -/
def Names.ofList {c : Ty} (p : List (Leaf c)) (hp : p.Nodup) (h₄ : p.length = 4) (all : ∀ l, l ∈ p) : Names c where
  name i := p[i.val]'(h₄.symm ▸ i.isLt)
  label l := ⟨p.idxOf l, h₄ ▸ List.idxOf_lt_length_of_mem (all l)⟩
  label_name i := Fin.ext (hp.idxOf_getElem i.val (h₄.symm ▸ i.isLt))
  name_label l := List.getElem_idxOf (List.idxOf_lt_length_of_mem (all l))

/-- **The witness with other names, in any nesting.** -/
theorem Wit.move {c : Ty} (w : Wit) (π : Names c) : ∃ (d : Tm [] c) (e e' : Tm [.shared c] .bit), ∀ o : Label,
    SameOn d e e' (order (o.1.map π.name) (o.2.map π.name)) ↔ w.agrees o = true := by
  refine ⟨env fun l => w.field (π.label l), ((hidden w.behind w.pieces).1.map π.name).tm,
    ((hidden w.behind w.pieces).2.map π.name).tm, fun o => ?_⟩
  have e : (fun i => w.field (π.label (π.name i))) = w.field := funext fun i => congrArg _ (π.label_name i)
  rw [same_iff, obs_map, obs_map, e, w.agrees_iff]

/-! ## All labelled orders -/

/-- Up to four fields, the result, and others of the fields: at most one, or not all that are left. -/
def labels : List Label := (seqs [0, 1, 2, 3] 4).flatMap fun g =>
  ((seqs ([0, 1, 2, 3].filter fun i => !decide (i ∈ g)) 4).filter fun t =>
    decide (t.length ≤ 1) || decide (t.length + g.length < 4)).map (g, ·)

theorem mem_labels {g t : List (Fin 4)} (hg : g.Nodup) (ht : t.Nodup) (hr : ∀ i ∈ t, i ∉ g)
    (hl : t.length ≤ 1 ∨ t.length + g.length < 4) : (g, t) ∈ labels := by
  have all : ∀ i : Fin 4, i ∈ [0, 1, 2, 3] := by decide
  have len : ∀ {s : List (Fin 4)}, s.Nodup → s.length ≤ 4 := fun hs =>
    length_le_of_nodup (xs := [0, 1, 2, 3]) hs fun i _ => all i
  refine List.mem_flatMap.mpr ⟨g, mem_seqs_of hg (fun i _ => all i) (len hg), List.mem_map.mpr ⟨t,
    List.mem_filter.mpr ⟨mem_seqs_of ht (fun i hi => List.mem_filter.mpr ⟨all i, ?_⟩) (len ht), ?_⟩, rfl⟩⟩
  · rw [decide_eq_false (hr i hi)]; rfl
  · rcases hl with hl | hl
    · rw [decide_eq_true hl]; rfl
    · rw [decide_eq_true hl]; exact Bool.or_true _

/-! ## Counting -/

/-- **A list that meets each of some disjoint blocks** has at least as many members as there are blocks. -/
theorem hits {α : Type} [DecidableEq α] {F : List α} {bs : List (List α)} (hn : bs.flatten.Nodup)
    (h : ∀ b ∈ bs, ∃ x ∈ b, x ∈ F) : bs.length ≤ F.length := by
  have : ∃ xs : List α, xs.length = bs.length ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ bs.flatten ∧ x ∈ F := by
    induction bs with
    | nil => exact ⟨[], rfl, .nil, fun _ h => (List.not_mem_nil h).elim⟩
    | cons b bs ih =>
      obtain ⟨_, h₂, h₃⟩ := List.nodup_append.mp hn
      obtain ⟨xs, hl, hx, hm⟩ := ih h₂ fun b hb => h b (List.mem_cons_of_mem _ hb)
      obtain ⟨x, hxb, hxF⟩ := h b List.mem_cons_self
      refine ⟨x :: xs, congrArg (· + 1) hl, List.nodup_cons.mpr ⟨fun hx => h₃ x hxb x (hm x hx).1 rfl, hx⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨List.mem_append_left _ hxb, hxF⟩
      · exact ⟨List.mem_append_right _ (hm y hy).1, (hm y hy).2⟩
  obtain ⟨xs, hl, hx, hm⟩ := this
  exact hl ▸ length_le_of_nodup hx fun x h => (hm x h).2

end Cleap.Trace.Obs.Coins
