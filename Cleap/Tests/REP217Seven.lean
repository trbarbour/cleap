import Cleap.Bridge.REP217Order
import Cleap.Tests.REP194Five
import Cleap.Tests.REP195Count
import Cleap.Tests.REP217Kinds
import Cleap.Tests.REP217Names

/-!
# Cleap.Tests.REP217Seven: class F has no table (step REP217)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP217"; results in doc/reports/REPORT-REP217.md. Class F has the absent lists with the fields `456`,
`23456`, `1236` and `01456`. Here these are `p`, `r`, `q` and `s`, with the names of `REP217Check`.

* **`no_table`**: no table for seven fields lacks just four lists with this pattern, whatever their orders and the names of the fields are.
  No premise.
* `placed_both`: two faces give eight orders of `r` and sixteen of `s` (step REP194). So 576 choices of `r` and `q` are left, or 288 if
  reading backwards counts once. `each`: 284 of these have no face without field `6`, and the last four have `endings`.
* Controls: in `REP217Controls`.
-/

namespace Cleap.Tests.REP217

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Absent (Word pos)
open Rest.Lists (mask pattern Extras)
open Orders (orders mem_orders arranged no_order)
open Two (common)
open Three (Refuted turns)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The face without field 6 -/

/-- **The choices of `r` and `q`**, if `p = 0 1 2`. -/
def choices : List (Word × Word) := (placed 3 4).flatMap fun r => thirds.map fun q => (r, q)

theorem counted : choices.length = 576 ∧ kinds.length = 284 ∧ endings.length = 10 := by decide +kernel

/-- The refuted choices are lists of different fields below `6`. -/
theorem kinds_good : ∀ k ∈ kinds, (k.1.Nodup ∧ k.2.Nodup) ∧ ∀ x ∈ k.1 ++ k.2, x < 6 := by decide +kernel

/-- Whether each choice with this `r` is refuted, perhaps read backwards, or has endings for all orders of `s`. The pairs with this `r` are
found first, which saves the kernel most of the work. -/
def eachOf (r : Word) : Bool := (fun near : List (Word × Word) => thirds.all fun q =>
  near.any (fun k => Absent.same k.2 q) || fourth.all fun s => endings.any fun e => decide (e.r = r ∧ e.q = q) && e.covers s)
    ((kinds.flatMap (turns 3)).filter fun k => Absent.same k.1 r)

/-- **Each choice is refuted**, perhaps read backwards, **or it has endings for all orders of `s`.** -/
theorem each : (placed 3 4).all eachOf = true := by decide +kernel

/-- **No table for seven fields lacks just four lists with these names.** -/
theorem none_named {t : Word × Word} (ht : t ∈ choices) {s : Word} (hs : s ∈ fourth) {ws : List Word}
    (S : Lacks ws [[0, 1, 2], t.1, t.2, s] (List.range 7)) : False := by
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp ht
  obtain ⟨q, hq, e⟩ := List.mem_map.mp h
  have h := List.all_eq_true.mp (List.all_eq_true.mp each r hr) q hq
  obtain ⟨rfl, rfl⟩ : r = t.1 ∧ q = t.2 := e ▸ ⟨rfl, rfl⟩
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨k', hk', b⟩ := List.any_eq_true.mp h
    obtain ⟨hm, a⟩ := List.mem_filter.mp hk'
    obtain rfl : k' = t := Prod.ext (Absent.same_iff.mp a) (Absent.same_iff.mp b)
    obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp hm
    obtain ⟨n, o⟩ := kinds_good k hk
    have no : 6 ∉ k'.1 ∧ 6 ∉ k'.2 := (by decide +kernel : ∀ t ∈ choices, 6 ∉ t.1 ∧ 6 ∉ t.2) k' ht
    have l : Rest.left 6 [[0, 1, 2], k'.1, k'.2, s] = [[0, 1, 2], k'.1, k'.2] := by
      rw [Rest.left_cons_of (by decide), Rest.left_cons_of no.1, Rest.left_cons_of no.2,
        Rest.left_cons_not ((by decide : ∀ s ∈ fourth, 6 ∈ s) s hs)]; rfl
    have A := S.leave (x := 6)
    rw [l] at A
    exact (refuted k hk).of_turn (by decide) n.1 n.2 (fun x h => o x (List.mem_append_left _ h)) (fun x h => o x (List.mem_append_right _ h)) h _ A
  · obtain ⟨e, he, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h s hs)
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a₁, a₂⟩ := of_decide_eq_true a
    exact (ended e he).sound hs b (a₁ ▸ a₂ ▸ S)

/-! ## The names -/

/-- **The two faces with two lists**, where step REP194 applies. -/
theorem placed_both {p r q s : Word} (hp : p ∈ orders [0, 1, 2]) (hr : r ∈ orders [0, 1, 2, 3, 4]) (hq : q ∈ orders [0, 3, 4, 5])
    (hs : s ∈ orders [0, 1, 2, 5, 6]) {ws : List Word} (S : Lacks ws [p, r, q, s] (List.range 7)) :
    Two.placed p r = true ∧ Two.placed p s = true := by
  obtain ⟨⟨np, lp, op⟩, ⟨⟨nr, lr⟩, r₃, r₅, or⟩, ⟨q₃, q₅, _⟩, ⟨ns, ls⟩, s₃, s₅, os⟩ :=
    (⟨orders_are.1 p hp, orders_are.2.1 r hr, orders_are.2.2.1 q hq, orders_are.2.2.2 s hs⟩ : _ ∧ _ ∧ _ ∧ _)
  have three : 3 ∉ p := fun h => absurd (op 3 h) (by decide)
  have five : 5 ∉ p := fun h => absurd (op 5 h) (by decide)
  have in₅ : ∀ x ∈ p, x ∈ without 5 (List.range 7) := fun x h => (by decide : ∀ x ∈ [0, 1, 2], x ∈ without 5 (List.range 7)) x (op x h)
  have in₃ : ∀ x ∈ p, x ∈ without 3 (List.range 7) := fun x h => (by decide : ∀ x ∈ [0, 1, 2], x ∈ without 3 (List.range 7)) x (op x h)
  have A := S.leave (x := 5)
  rw [Rest.left_cons_of five, Rest.left_cons_of r₅, Rest.left_cons_not q₅, Rest.left_cons_not s₅] at A
  have B := S.leave (x := 3)
  rw [Rest.left_cons_of three, Rest.left_cons_not r₃, Rest.left_cons_not q₃, Rest.left_cons_of s₃] at B
  exact ⟨REP194.where_ A (by decide) (by decide) np nr in₅ or lp lr, REP194.where_ B (by decide) (by decide) np ns in₃ os lp ls⟩

/-- **No table for seven fields lacks just four lists with these fields.** -/
theorem none_orders {p r q s : Word} (hp : p ∈ orders [0, 1, 2]) (hr : r ∈ orders [0, 1, 2, 3, 4]) (hq : q ∈ orders [0, 3, 4, 5])
    (hs : s ∈ orders [0, 1, 2, 5, 6]) {ws : List Word} (S : Lacks ws [p, r, q, s] (List.range 7)) : False := by
  obtain ⟨a, b⟩ := placed_both hp hr hq hs S
  have h := List.all_eq_true.mp (List.all_eq_true.mp (names_ok p hp) p (.head _)) r hr
  rw [a, Bool.not_true, Bool.false_or] at h
  obtain ⟨e, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨f, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨c, h⟩ := Bool.and_eq_true_iff.mp h
  have h := List.all_eq_true.mp h s hs
  rw [b, Bool.not_true, Bool.false_or] at h
  have e := of_decide_eq_true e
  have f := of_decide_eq_true f
  obtain ⟨c₁, c₂⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨r', hr', c₁⟩ := List.any_eq_true.mp c₁
  obtain ⟨q', hq', c₂⟩ := List.any_eq_true.mp (List.all_eq_true.mp c₂ q hq)
  obtain ⟨s', hs', d⟩ := List.any_eq_true.mp h
  have T := S.rename (f := name p r) (fun x hx => (f x hx).2) (List.forall_mem_cons.mpr
    ⟨fun x h => List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp (show x ∈ List.range 3 from (orders_are.1 p hp).2.2 x h)) (by decide)),
      List.forall_mem_cons.mpr ⟨fun x h => (mem_without.mp ((orders_are.2.1 r hr).2.2.2 x h)).1, List.forall_mem_cons.mpr
        ⟨(orders_are.2.2.1 q hq).2.2, List.forall_mem_singleton.mpr fun x h => (mem_without.mp ((orders_are.2.2.2 s hs).2.2.2 x h)).1⟩⟩⟩)
  have all : ∀ x, x ∈ (List.range 7).map (name p r) ↔ x ∈ List.range 7 := by
    have sub : ∀ x ∈ (List.range 7).map (name p r), x ∈ List.range 7 := fun x h => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact List.mem_range.mpr (f y hy).1
    have n : ((List.range 7).map (name p r)).Nodup := List.pairwise_map.mpr ((Absent.range_nodup 7).imp_of_mem
      fun ha hb ne e => ne ((f _ ha).2 _ hb e))
    exact fun x => (Rest.same_fields n sub (by rw [List.length_map]; exact Nat.le_refl _) x).symm
  have T := T.congr all
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, e] at T
  rw [Absent.same_iff.mp c₁, Absent.same_iff.mp c₂, Absent.same_iff.mp d] at T
  exact none_named (t := (r', q')) (List.mem_flatMap.mpr ⟨r', hr', List.mem_map_of_mem hq'⟩) hs' T

/-! ## Any fields, any order -/

/-- **The pattern of class F.** -/
def pattern_ : List (List Bool) := REP195.of fields

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- The lists and fields in this order. -/
theorem none_pattern (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ [])
    (hy : ys.Perm xs) : pattern ys rs ≠ pattern_ := fun h => by
  let f := fun x => pos x ys
  have ny := hy.nodup_iff.mpr hx
  have hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := fun x hx y hy' e =>
    Absent.pos_inj (hy.mem_iff.mpr hx) (hy.mem_iff.mpr hy') e
  have all : ys.map f = List.range 7 := by rw [Three.pos_all ny, hy.length_eq, h₇]
  have S : Lacks ws rs xs := Lacks.of_surplus E.surplus hx E.empty E.distinct fun r hr => E.absent r hr (ne r hr)
  have T := (S.rename hf fun r hr => (E.clean r hr).2).congr (ys := List.range 7) fun x => by
    rw [← all]; exact (hy.map f).mem_iff.symm
  have same : ∀ x ∈ List.range 7, mask (rs.map (List.map f)) x = mask fields x := by
    refine List.map_inj_left.mp ?_
    show _ = pattern_
    rw [← h, ← all, List.map_map]
    refine List.map_congr_left fun y hy' => ?_
    show (rs.map (List.map f)).map _ = rs.map _
    rw [List.map_map]
    exact List.map_congr_left fun r hr => decide_eq_decide.mpr (Two.mem_map_on hf (E.clean r hr).2 (hy.mem_iff.mp hy'))
  have good : ∀ r ∈ rs.map (List.map f), r.Nodup ∧ ∀ x ∈ r, x ∈ List.range 7 := fun _ hr => by
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨n, o⟩ := E.clean r hr'
    refine ⟨List.pairwise_map.mpr (n.imp_of_mem fun ha hb ne e => ne (hf _ (o _ ha) _ (o _ hb) e)), fun x h => ?_⟩
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp h
    exact all ▸ List.mem_map_of_mem (hy.mem_iff.mpr (o y hy'))
  have four : (rs.map (List.map f)).length = 4 := (List.length_map _).trans h₄
  generalize rs.map (List.map f) = ts at T same good four
  match ts, four with
  | [p, r, q, s], _ =>
    have has {t u : Word} (ht : t ∈ [p, r, q, s]) (nu : u.Nodup) (ou : ∀ x ∈ u, x ∈ List.range 7)
        (e : ∀ x ∈ List.range 7, decide (x ∈ t) = decide (x ∈ u)) : t ∈ orders u :=
      mem_orders (good t ht).1 nu fun x => ⟨fun h => (decide_eq_decide.mp (e x ((good t ht).2 x h))).mp h,
        fun h => (decide_eq_decide.mp (e x (ou x h))).mpr h⟩
    have e₁ x hx := List.cons.inj (same x hx)
    have e₂ x hx := List.cons.inj (e₁ x hx).2
    have e₃ x hx := List.cons.inj (e₂ x hx).2
    have e₄ x hx := List.cons.inj (e₃ x hx).2
    exact none_orders (has (.head _) (by decide) (by decide) fun x hx => (e₁ x hx).1)
      (has (.tail _ (.head _)) (by decide) (by decide) fun x hx => (e₂ x hx).1)
      (has (.tail _ (.tail _ (.head _))) (by decide) (by decide) fun x hx => (e₃ x hx).1)
      (has (.tail _ (.tail _ (.tail _ (.head _)))) (by decide) (by decide) fun x hx => (e₄ x hx).1) T

/-- **No table for seven fields has four absent lists with the pattern of class F**, in any order of the lists and fields. -/
theorem no_table (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ [])
    (hy : ys.Perm xs) : arranged pattern_ (pattern ys rs) ≠ true :=
  no_order (fun _ _ E h₄ sub hz => none_pattern E hx h₇ h₄ (fun r hr => ne r (sub r hr)) hz) E h₄ hy

end

end Cleap.Tests.REP217
