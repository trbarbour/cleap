import Cleap.Bridge.REP109Rest
import Cleap.Bridge.REP112Weigh

/-!
# Cleap.Bridge.REP117Final: a table with two tails too many, with all that is known of its two extra lists (step REP117)

doc/TASK-LEAN-AFTER-1147.md; doc/REVIEW-LEAN-AFTER-1147.md; doc/DESIGN.md D24, D33, Q22. Steps REP109 to REP112 each say
something about two extra lists. Here one statement holds it all, about the same table and the same two lists.

* `sevenSizes`: seven triples of the longer length, the shorter one, and the number of common fields. **`size_cases`**: no
  others are possible with seven fields, at least four in each list, and at most three in common.
* **`Final ws xs p q`**: the lists `p` and `q` account for the surplus of `ws`, all tails are different, neither list is a tail,
  the empty tail is there, and the sizes are one of the seven. `p` is the longer one.
* **`Final.unique`**: no other two lists do, but for their order. So two statements about "the" lists are about the same.
* `Final.map`: other names for the fields. `Final.table`: the tails meet the condition of step REP46.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

variable {α β : Type} [DecidableEq α] [DecidableEq β] {ws : List (List α)} {xs p q : List α}

/-- **The seven sizes**: the length of `p`, the length of `q`, and how many fields they have in common. -/
def sevenSizes : List (Nat × Nat × Nat) := [(4, 4, 1), (4, 4, 2), (4, 4, 3), (5, 4, 2), (5, 4, 3), (5, 5, 3), (6, 4, 3)]

/-- The two lengths and the number of common fields. -/
def size (p q : List α) : Nat × Nat × Nat := (p.length, q.length, (common p q).length)

/-- **Exactly these are possible** with at least four fields each, at most three in common, and seven in all. -/
theorem size_cases {a b c : Nat} : (a, b, c) ∈ sevenSizes ↔ b ≤ a ∧ 4 ≤ b ∧ c ≤ 3 ∧ a + b ≤ 7 + c := by
  constructor
  · intro h
    have all : ∀ s ∈ sevenSizes, s.2.1 ≤ s.1 ∧ 4 ≤ s.2.1 ∧ s.2.2 ≤ 3 ∧ s.1 + s.2.1 ≤ 7 + s.2.2 := by decide
    exact all _ h
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have key : ∀ a < 7, ∀ b < 7, ∀ c < 4, b ≤ a ∧ 4 ≤ b ∧ a + b ≤ 7 + c →
        sevenSizes.contains (a, b, c) = true := by decide +kernel
    exact List.contains_iff_mem.mp (key a (by omega) b (by omega) c (by omega) ⟨h₁, h₂, h₄⟩)

/-- **All that is known.** The two lists are the same in every field. -/
structure Final (ws : List (List α)) (xs p q : List α) : Prop where
  /-- Without any field, the tails are the lists over the other fields, once each, and `p` and `q` once more. -/
  surplus : Surplus ws xs [p, q]
  /-- The empty tail is there. -/
  empty : [] ∈ ws
  /-- No tail is there twice. -/
  distinct : ws.Nodup
  hp : p.Nodup ∧ ∀ x ∈ p, x ∈ xs
  hq : q.Nodup ∧ ∀ x ∈ q, x ∈ xs
  /-- Neither list is a tail. -/
  absent : p ∉ ws ∧ q ∉ ws
  /-- `p` isn't shorter, and the sizes are one of the seven. -/
  size : size p q ∈ sevenSizes

/-- The two lists can change places in the count of common fields. -/
theorem common_swap (hp : p.Nodup) (hq : q.Nodup) : (common p q).length = (common q p).length := by
  have le {p q : List α} (hp : p.Nodup) : (common p q).length ≤ (common q p).length :=
    length_le_of_nodup (hp.sublist List.filter_sublist) fun _ h => mem_common.mpr (mem_common.mp h).symm
  exact Nat.le_antisymm (le hp) (le hq)

namespace Final

/-- The tails are enough, and two more than the least number. -/
theorem table (h : Final ws xs p q) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) : TwoMore ws xs :=
  h.surplus.twoMore hn h₂ h.empty

/-- **The two lists are determined by the table**, as each other's partner and in this order unless they have one length. -/
theorem unique {p' q' : List α} (h : Final ws xs p q) (S : Surplus ws xs [p', q']) (hn : xs.Nodup) (h₅ : 5 ≤ xs.length) :
    (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p) := by
  have P := surplus_unique S h.surplus hn h₅
  rcases List.mem_cons.mp (P.mem_iff.mp List.mem_cons_self) with rfl | e
  · exact .inl ⟨rfl, List.singleton_perm_singleton.mp P.cons_inv⟩
  · cases List.mem_singleton.mp e
    exact .inr ⟨rfl, List.singleton_perm_singleton.mp (P.trans (List.Perm.swap ..)).cons_inv⟩

/-- **With other names for the fields.** -/
theorem map (h : Final ws xs p q) (hn : xs.Nodup) {f : α → β} (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    Final (ws.map (List.map f)) (xs.map f) (p.map f) (q.map f) := by
  have word {w : List α} (hw : ∀ x ∈ w, x ∈ xs) {v : List α} (hv : v ∈ ws) (e : v.map f = w.map f) : v = w :=
    Bij.word_inj inj (h.surplus.over v hv) hw e
  have list {w : List α} (hw : w.Nodup ∧ ∀ x ∈ w, x ∈ xs) : (w.map f).Nodup ∧ ∀ x ∈ w.map f, x ∈ xs.map f :=
    ⟨nodup_map hw.1 fun x hx y hy => inj x (hw.2 x hx) y (hw.2 y hy), fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (hw.2 y hy)⟩
  refine ⟨h.surplus.map hn (fun r hr => ?_) inj, List.mem_map.mpr ⟨[], h.empty, rfl⟩, nodup_map h.distinct fun v hv w hw e =>
    word (h.surplus.over w hw) hv e, list h.hp, list h.hq, ⟨fun a => ?_, fun a => ?_⟩, ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact h.hp.2
    · exact List.mem_singleton.mp hr ▸ h.hq.2
  · obtain ⟨v, hv, e⟩ := List.mem_map.mp a
    exact h.absent.1 (word h.hp.2 hv e ▸ hv)
  · obtain ⟨v, hv, e⟩ := List.mem_map.mp a
    exact h.absent.2 (word h.hq.2 hv e ▸ hv)
  · have e : common (p.map f) (q.map f) = (common p q).map f := by
      unfold common
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun x hx => decide_eq_decide.mpr ?_)
      refine ⟨fun h' => ?_, List.mem_map_of_mem⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.mp h'
      exact inj y (h.hq.2 y hy) x (h.hp.2 x hx) e ▸ hy
    have := h.size
    unfold Rest.size at this ⊢
    rwa [e, List.length_map, List.length_map, List.length_map]

end Final

end Cleap.Trace.Obs.FieldsEnv.Rest
