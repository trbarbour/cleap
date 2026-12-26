import Cleap.Bridge.M42Thin
import Cleap.Bridge.M68Reuse

/-!
# Cleap.Bridge.M68Thin: failures after thinning (step M68, an experiment)

doc/TASK-LEAN-AFTER-726.md M68; doc/reports/REPORT-M68.md. Step M42 takes rows out that say nothing new, before and after each elimination. An added row can then
take another one out, and with it the coefficient that was in the way. So `M68Reuse` doesn't carry over by itself.

* **For the rule `simple` it does** (`thin_reuse`): a row goes there only for one with the same coefficients. So a coefficient that is in the way stays in the way.
* **For `pointwise` it doesn't**: `M68Tests.stronger_helps` has the example.
-/

namespace Cleap.Bridge.M68Thin

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop Reply
open Cleap.Bridge.M35Chain (leaves)
open Cleap.Bridge.M42Thin
open Cleap.Bridge.M68Reuse (Small having lefts split_parts split_small)

/-- **Each row of `as` has one in `bs` with the same coefficients that asks for as much**, or for more. -/
def Under (as bs : List Row) : Prop := ∀ r ∈ as, ∃ s ∈ bs, s.1 = r.1 ∧ r.2 ≤ s.2

/-- No two rows have the same coefficients. -/
def Once (rows : List Row) : Prop := rows.Pairwise fun r s => r.1 ≠ s.1

theorem Under.of_subset {as bs : List Row} (h : ∀ r ∈ as, r ∈ bs) : Under as bs := fun r hr => ⟨r, h r hr, rfl, Int.le_refl _⟩

/-- **Thinning keeps this.** A row that is left can fail, so the one above it can too, and that one is left or gives way to a still higher one. -/
theorem Under.clean {as bs : List Row} (h : Under as bs) : Under (simple.clean as) (simple.clean bs) := fun r hr => by
  obtain ⟨hr, hn, -⟩ := mem_simple.mp hr
  obtain ⟨s, hs, e, hl⟩ := h r hr
  rcases simple_covers s hs with h | ⟨t, ht, e', hl'⟩
  · have hs := negative_iff.mp h
    rw [negative_iff.mpr ⟨e ▸ hs.1, Int.le_trans hl hs.2⟩] at hn; cases hn
  · exact ⟨t, ht, e'.trans e, Int.le_trans hl hl'⟩

theorem mem_having {i : Nat} {c : Int} {rows : List Row} {s : Row} : s ∈ having i c rows ↔ ∃ r ∈ rows, cAt r.1 i = c ∧ (without i r.1, r.2) = s := by
  unfold having
  rw [List.mem_map]
  exact exists_congr fun r => by rw [List.mem_filter, decide_eq_true_iff, and_assoc]

theorem Under.having {as bs : List Row} (h : Under as bs) (i : Nat) (c : Int) : Under (having i c as) (having i c bs) := fun s hs => by
  obtain ⟨r, hr, hc, rfl⟩ := mem_having.mp hs
  obtain ⟨t, ht, e, hl⟩ := h r hr
  exact ⟨_, mem_having.mpr ⟨t, ht, e ▸ hc, rfl⟩, congrArg (without i) e, hl⟩

theorem Under.project {p q : Parts} (h0 : Under p.free q.free) (h1 : Under p.lowers q.lowers) (h2 : Under p.uppers q.uppers) : Under p.project q.project := fun r hr => by
  unfold Parts.project at hr ⊢
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨s, hs, h⟩ := h0 r hr; exact ⟨s, List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hs))), h⟩
    · obtain ⟨s, hs, h⟩ := h2 r hr; exact ⟨s, List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hs))), h⟩
  · obtain ⟨l, hl, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨l', hl', e, he⟩ := h1 l hl
    obtain ⟨u', hu', f, hf⟩ := h2 u hu
    refine ⟨meet l' u', List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨l', hl', List.mem_map.mpr ⟨u', hu', rfl⟩⟩)), ?_, Int.add_le_add he hf⟩
    show M29Range.plus l'.1 u'.1 = M29Range.plus l.1 u.1
    rw [e, f]

/-! ## The number of rows -/

/-- Different rows of `as`, each with one in `bs`: there are at least as many in `bs`. -/
theorem Under.length_le : ∀ {as bs : List Row}, Once as → Under as bs → as.length ≤ bs.length
  | [], _, _, _ => Nat.zero_le _
  | r :: as, bs, ho, h => by
    obtain ⟨ho1, ho2⟩ := List.pairwise_cons.mp ho
    obtain ⟨s, hs, e, -⟩ := h r (.head _)
    obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hs
    have ih : as.length ≤ (xs ++ ys).length := Under.length_le ho2 fun r' hr' => by
      obtain ⟨t, ht, e', hl⟩ := h r' (.tail _ hr')
      refine ⟨t, ?_, e', hl⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact List.mem_append.mpr (.inl ht)
      · cases ht with
        | head => exact absurd (e.symm.trans e') (ho1 r' hr')
        | tail _ ht => exact List.mem_append.mpr (.inr ht)
    rw [List.length_append] at ih ⊢
    rw [List.length_cons, List.length_cons]; omega

/-- The same for the rows with one coefficient. They are counted before the unknown goes, since two rows can become alike without it. -/
theorem Under.having_length {as bs : List Row} (ho : Once as) (h : Under as bs) (i : Nat) (c : Int) :
    (M68Reuse.having i c as).length ≤ (M68Reuse.having i c bs).length := by
  unfold M68Reuse.having
  rw [List.length_map, List.length_map]
  refine Under.length_le (ho.sublist List.filter_sublist) fun r hr => ?_
  obtain ⟨hr, hc⟩ := List.mem_filter.mp hr
  obtain ⟨s, hs, e, hl⟩ := h r hr
  exact ⟨s, List.mem_filter.mpr ⟨hs, by rw [e]; exact hc⟩, e, hl⟩

/-! ## The driver -/

/-- One link of step M42's driver, and the rest. -/
theorem thin_cons {R : Rule} {limit : Nat} {names order : List Nat} {x after : Nat} {rows : List Row} :
    (∃ r, go R limit names (x :: order) after rows = .ok r) ↔ x ∈ names ∧ ∃ p, split (names.idxOf x) 0 rows = .ok p ∧ leaves p ≤ limit ∧
      ∃ r, go R limit (names.erase x) order (after + 1) (R.clean p.project) = .ok r := by
  constructor
  · rintro ⟨r, h⟩
    unfold go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i p hp
        split at h
        · rename_i hl
          split at h
          · cases h
          · rename_i r' hr; exact ⟨hx, p, hp, hl, r', hr⟩
        · cases h
    · cases h
  · rintro ⟨hx, p, hp, hl, r, hr⟩
    unfold go
    rw [ite_eq_left hx]
    split
    · rename_i h; rw [hp] at h; cases h
    · rename_i q hq
      rw [hp] at hq; cases hq
      rw [ite_eq_left hl, hr]
      exact ⟨_, rfl⟩

theorem thin_fewer {limit limit' : Nat} (hl : limit' ≤ limit) : ∀ {order names : List Nat} {after : Nat} {as bs : List Row}, Once as → Under as bs →
    (∃ r, go simple limit' names order after bs = .ok r) → ∃ r, go simple limit names order after as = .ok r
  | [], _, _, _, _, _, _, _ => ⟨_, rfl⟩
  | x :: _, names, _, as, bs, ho, h, hr => by
    obtain ⟨hx, q, hq, hn, hr⟩ := thin_cons.mp hr
    obtain ⟨hs, q0, q1, q2⟩ := split_parts hq
    obtain ⟨p, hp⟩ := split_small (rows := as) (i := names.idxOf x) 0 fun l hm => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      obtain ⟨s, hs', e, -⟩ := h r hr
      exact e ▸ hs _ (List.mem_map.mpr ⟨s, hs', rfl⟩)
    obtain ⟨-, p0, p1, p2⟩ := split_parts hp
    have key : Under p.project q.project := Under.project (p0 ▸ q0 ▸ h.having _ _) (p1 ▸ q1 ▸ h.having _ _) (p2 ▸ q2 ▸ h.having _ _)
    refine thin_cons.mpr ⟨hx, p, hp, Nat.le_trans ?_ (Nat.le_trans hn hl), thin_fewer hl (simple_lefts _) key.clean hr⟩
    unfold leaves
    rw [p0, p1, p2, q0, q1, q2]
    exact Nat.add_le_add (Nat.add_le_add (h.having_length ho _ _) (h.having_length ho _ _)) (Nat.mul_le_mul (h.having_length ho _ _) (h.having_length ho _ _))

/-- **With step M42's rule `simple`, more rows don't help either**: an order that is refused is refused after rows are added, with the same limit or a smaller one.
It is enough that each old row has a new one with the same coefficients that asks for as much. -/
theorem thin_reuse {limit limit' n : Nat} {order : List Nat} {fewer more : List Row} (h : ¬ ∃ r, run simple limit n order fewer = .ok r)
    (hm : Under fewer more) (hl : limit' ≤ limit) : ¬ ∃ r, run simple limit' n order more = .ok r := by
  rintro ⟨r, hr⟩
  obtain ⟨r', hr'⟩ := thin_fewer hl (simple_lefts _) hm.clean ⟨_, go_of_run hr⟩
  exact h ⟨⟨r'.1, r'.2⟩, by unfold run; rw [hr']⟩

end Cleap.Bridge.M68Thin
