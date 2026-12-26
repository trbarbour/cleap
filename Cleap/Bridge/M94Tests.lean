import Cleap.Bridge.M94Again

/-!
# Cleap.Bridge.M94Tests: which failures can be used again after step M78's cleaning, and which can't (step M94)

doc/TASK-LEAN-AFTER-811.md M94; doc/reports/REPORT-M94.md. The first unknown `a` stays, `t` is at 1 and `s` at 2. A row `(cs, k)` says `cs · x + k ≤ 0`.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M42Thin (pointwise)
open Cleap.Bridge.M43Order (Found inOrder fewest)
open Cleap.Bridge.M52Norm (run ofRule)
open Cleap.Bridge.M78Compare (cleaner impossible)
open Cleap.Bridge.M94Again

namespace Cleap.Bridge.M94Tests

/-- A full search with at most `limit` rows. -/
def full (n : Nat) (rows : List Row) (limit : Nat := 100) : Found := (seek cleaner inOrder .all limit 100 n ((List.range n).drop 1) rows).1

/-- What the theorems take, from a search that the kernel has run. -/
theorem dead {t : Cleap.Bridge.M43Order.Reach} {limit links n u w : Nat} {hidden : List Nat} {rows : List Row} (h : (seek cleaner inOrder t limit links n hidden rows).1 = .dead u w) :
    ∃ l, seek cleaner inOrder t limit links n hidden rows = (.dead u w, l) := ⟨_, Prod.ext h rfl⟩

/-! ## The same cleaned rows -/

/-- `2t ≤ a` and `s ≤ t`. -/
def halves : List Row := [([-1, 2, 0], 0), ([0, -1, 1], 0)]

theorem halves_fails : full 3 halves = .dead 2 0 := by decide +kernel

/-- **Rows that change nothing**: `6t ≤ 3a`, the weaker `2t ≤ a + 1`, the sum `t + s ≤ a`, and `0 ≤ s`, which always holds. -/
theorem idle_rows : ([([-3, 6, 0], 0), ([-1, 2, 0], -1), ([-1, 1, 1], 0), ([0, 0, -1], 0)] : List Row).map (idle · (cleaner.clean halves)) = [true, true, false, true] ∧
    full 3 (([-1, 1, 1], 0) :: halves) = .dead 2 0 := by decide +kernel

/-- **So no order for the larger system, with any limit on rows, and without a search.** -/
theorem halves_more (limit : Nat) {order : List Nat} (h : order.Perm [1, 2]) : ¬ ∃ r, run cleaner limit 3 order [([-1, 2, 0], 0), ([-3, 6, 0], 0), ([0, -1, 1], 0)] = .ok r :=
  let ⟨_, hd⟩ := dead halves_fails
  seek_same hd (idle_same (as := [([-1, 2, 0], 0)]) (bs := [([0, -1, 1], 0)]) (by decide +kernel)) (.inr rfl) h

/-- **The key** doesn't change with the order of the rows, with factors and with rows that say nothing new. It does with a constant that matters. -/
theorem keys : key [([0, -2, 2], 0), ([-1, 2, 0], 0), ([-3, 6, 0], -2)] = key halves ∧ key [([-1, 2, 0], 1), ([0, -1, 1], 0)] ≠ key halves := by decide +kernel

/-! ## A row more can help -/

/-- `2t ≤ a`. -/
def one : List Row := [([-1, 2], 0)]

/-- **The smallest repair**: `t ≤ 0` covers `2t ≤ a`, and then `t` can go. One old row and one new one. -/
theorem repaired : full 2 one = .dead 1 0 ∧ cleaner.clean (([0, 1], 0) :: one) = [([0, 1], 0)] ∧ full 2 (([0, 1], 0) :: one) = .order [1] := by decide +kernel

/-- **So a failure can't be used for more rows**, whatever the counts in the reply. -/
theorem no_inclusion : ¬ ∀ (rows : List Row) (r : Row) (limit : Nat), (¬ ∃ q, run cleaner limit 2 [1] rows = .ok q) → ¬ ∃ q, run cleaner limit 2 [1] (r :: rows) = .ok q := fun h =>
  let ⟨_, hd⟩ := dead repaired.1
  h one ([0, 1], 0) 100 (seek_dead hd (.inl (Nat.le_refl _)) (.refl _)) (seek_order (xs := [1]) (by decide) (by decide) (Prod.ext repaired.2.2 rfl)).2

/-- **It is the smallest.** With one unknown every row can go: after the division its coefficient is 0, 1 or -1. With two, all single rows whose coefficients add up to at most 2 can go, here
for constants from -3 to 3. No row at all is no failure. -/
theorem smaller_goes : ((List.range 5).all fun c => (List.range 5).all fun d => (List.range 7).all fun k =>
    let r : Row := ([(c : Int) - 2, (d : Int) - 2], (k : Int) - 3)
    decide (2 < (r.1.map Int.natAbs).sum) || decide (full 2 [r] = .order [1])) = true ∧ full 2 [] = .order [1] := by decide +kernel

theorem single_goes (r : Row) (c k : Int) (h : r = ([c], k)) (limit : Nat) (hl : 1 ≤ limit) : ∃ q, run cleaner limit 1 [0] [r] = .ok q := by
  subst h
  have hz : cAt (M52Norm.norm ([c], k)).1 0 = 0 ∨ cAt (M52Norm.norm ([c], k)).1 0 = -1 ∨ cAt (M52Norm.norm ([c], k)).1 0 = 1 := by
    by_cases h0 : M52Norm.common [c] = 0
    · left
      have hc : c = 0 := M52Norm.common_zero.mp h0 c (.head _)
      rw [M52Norm.norm_zero (by rw [hc]; exact List.forall_mem_cons.mpr ⟨rfl, nofun⟩)]; exact hc
    · have h1 : M52Norm.common (M52Norm.norm ([c], k)).1 = 1 := M52Norm.common_norm h0
      have hlen := M52Norm.norm_length ([c], k)
      generalize M52Norm.norm ([c], k) = q at h1 hlen
      obtain ⟨cs, k'⟩ := q
      match cs with
      | [d] =>
        have h2 : d.natAbs = 1 := (Nat.gcd_zero_right _).symm.trans h1
        show d = 0 ∨ d = -1 ∨ d = 1
        omega
  have hs : (cleaner.clean [([c], k)]).Sublist [M52Norm.norm ([c], k)] := M42Thin.clean_sublist _
  obtain ⟨p, hp⟩ := M68Reuse.split_small (i := 0) (rows := cleaner.clean [([c], k)]) 0 fun l hm => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    rw [List.mem_singleton.mp (hs.subset hq)]; exact hz
  refine run_go.mpr (go_cons.mpr ⟨.head _, p, hp, Nat.le_trans ?_ hl, _, rfl⟩)
  obtain ⟨-, p0, p1, p2⟩ := M68Reuse.split_parts hp
  have hlen := hs.length_le
  unfold M35Chain.leaves
  rw [p0, p1, p2]
  generalize cleaner.clean [([c], k)] = rows at hlen
  match rows with
  | [] => exact Nat.zero_le _
  | [q] =>
    rw [M68Reuse.having_cons, M68Reuse.having_cons, M68Reuse.having_cons]
    by_cases h0 : cAt q.1 0 = 0
    · rw [h0]; exact Nat.le_refl 1
    · by_cases h1 : cAt q.1 0 = 1
      · rw [h1]; exact Nat.le_refl 1
      · by_cases h2 : cAt q.1 0 = -1
        · rw [h2]; exact Nat.zero_le 1
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; exact Nat.zero_le _
  | _ :: _ :: _ => exact absurd hlen (by rw [List.length_cons, List.length_cons, List.length_singleton]; omega)

/-- `t + 2s ≤ a`. -/
def two : List Row := [([-1, 1, 2], 0)]

/-- **All cleaned rows are still there, and an order appears.** `s ≤ 0` covers nothing at the start. After `t` the old row is `2s ≤ a`, and now it does. -/
theorem late_repair : full 3 two = .dead 2 0 ∧ cleaner.clean (([0, 0, 1], 0) :: two) = [([0, 0, 1], 0), ([-1, 1, 2], 0)] ∧ full 3 (([0, 0, 1], 0) :: two) = .order [1, 2] := by
  decide +kernel

/-- With one hidden unknown that can't happen (`one_hidden`). Here `s` alone is hidden, and `a ≤ 5` is added. -/
theorem one_hidden_here : ¬ ∃ r, run cleaner 100 3 [2] (([1, 0, 0], -5) :: two) = .ok r :=
  one_hidden (rows := two) (by decide +kernel) (Nat.le_refl _) fun hr =>
    let ⟨_, hd⟩ : ∃ l, seek cleaner inOrder .all 100 100 3 [2] two = (.dead 1 0, l) := dead (by decide +kernel)
    seek_dead hd (.inl (Nat.le_refl _)) (.refl _) hr

/-- **Step M42's `pointwise` has the same defect**, and the cleaner `sameOnly` hasn't. -/
theorem other_cleaners : (seek (ofRule pointwise) inOrder .all 100 100 2 [1] (([0, 1], 0) :: ([-1, 2], 0) :: [])).1 = .dead 1 0 ∧
    (seek (ofRule pointwise) inOrder .all 100 100 2 [1] [([-1, -2], 1)]).1 = .dead 1 0 ∧ (seek (ofRule pointwise) inOrder .all 100 100 2 [1] [([-1, -1], 1), ([-1, -2], 1)]).1 = .order [1] ∧
    (seek sameOnly inOrder .all 100 100 2 [1] (([0, 1], 0) :: one)).1 = .dead 1 0 := by decide +kernel

theorem one_same (rows : List Row) (limit : Nat) (hl : limit ≤ 100) : ¬ ∃ r, run sameOnly limit 2 [1] (([-1, 2], 3) :: rows) = .ok r :=
  same_reuse (limit := 100) (fewer := one) (fun hr => by
    have h : (seek sameOnly inOrder .all 100 100 2 [1] one).1 = .dead 1 0 := by decide +kernel
    exact seek_dead (Prod.ext h rfl) (.inl (Nat.le_refl _)) (.refl _) hr) (fun r hr => by
      cases List.mem_singleton.mp hr
      exact ⟨_, .head _, rfl, by decide⟩) hl

/-! ## The limit on rows -/

/-- `t ≤ a`, `a ≤ t`, `a ≤ 1`. -/
def capped : List Row := [([-1, 1], 0), ([1, -1], 0), ([1, 0], -1)]

/-- **A failure for too many rows, and a row more helps**: three rows are made, and only two are allowed. `a ≤ 0` covers two of the old rows. -/
theorem cap_repaired : full 2 capped 2 = .dead 0 1 ∧ full 2 (([1, 0], 0) :: capped) 2 = .order [1] := by decide +kernel

/-- **And a larger limit helps** for the very same rows, since the count of such refusals isn't 0. So the key alone isn't enough: the limit belongs to it. -/
theorem cap_larger : full 2 capped 3 = .order [1] := by decide +kernel

/-- Step M68's `find_reuse_any` has the case without such refusals. Here it needs the same cleaned rows. -/
theorem any_limit (limit : Nat) : ¬ ∃ r, run cleaner limit 2 [1] (([-2, 4], -1) :: one) = .ok r :=
  let ⟨_, hd⟩ := dead repaired.1
  seek_same hd (idle_same (as := []) (by decide +kernel)) (.inr rfl) (.refl _)

/-! ## Greedy searches, and searches that ran out of links -/

/-- `a + t + s ≤ 0` and `s + 3 ≤ t`. -/
def turns : List Row := [([1, 1, 1], 0), ([0, -1, 1], 3)]

/-- **A greedy failure is about its own choice**: it takes `t` first and is left with `a + 2s + 3 ≤ 0`. A stop for links is about their number. For both systems there is an order. -/
theorem not_failures : (seek cleaner fewest .one 100 100 3 [1, 2] turns).1 = .dead 1 0 ∧ full 3 turns = .order [2, 1] ∧
    (seek cleaner inOrder .all 100 1 3 [1, 2] [([-1, 1, 0], 0), ([0, -1, 1], 0)]).1 = .links ∧ full 3 [([-1, 1, 0], 0), ([0, -1, 1], 0)] = .order [1, 2] := by decide +kernel

/-! ## Contradictions -/

/-- `a + 2t + 1 ≤ 0`, which no numbers satisfy. -/
def never : List Row := [([1, 2], 1)]

/-- **There the failure is lost, and the contradiction isn't.** The search fails, for the 2. With `1 ≤ 0` added it finds an order. Neither says that there is no solution, and
`impossible_only` does, before any search. -/
theorem never_failed : full 2 never = .dead 1 0 ∧ full 2 (([0, 0], 1) :: never) = .order [1] := by decide +kernel

theorem never_empty (more : List Row) (y : List Nat) : ¬ Holds (more ++ never) y :=
  empty_more ((impossible_only (r := ([1, 2], 1)) (.head _) (by decide +kernel)).2 y) fun _ hr => List.mem_append_right _ hr

/-- **A failure isn't an answer**: `halves` has the solution 0, 0, 0. -/
theorem halves_holds : Holds halves [0, 0, 0] := by unfold Holds; decide +kernel

/-- `1 ≤ t`, `t ≤ s`, `s ≤ 0`: **the contradiction shows up after a link**, and it is one of the original rows. -/
theorem later : ∀ z : List Nat, z.length = 3 → ¬ Holds [([0, -1, 0], 1), ([0, 1, -1], 0), ([0, 0, 1], 0)] z := by
  have h : ((run cleaner 100 3 [1, 2] [([0, -1, 0], 1), ([0, 1, -1], 0), ([0, 0, 1], 0)]).toOption.any fun r => r.out.any impossible) = true := by decide +kernel
  intro z hz
  cases hr : run cleaner 100 3 [1, 2] [([0, -1, 0], 1), ([0, 1, -1], 0), ([0, 0, 1], 0)] with
  | error _ => rw [hr] at h; cases h
  | ok r =>
    rw [hr] at h
    obtain ⟨s, hs, hi⟩ := List.any_eq_true.mp h
    exact impossible_out hr hs hi hz

/-- **All unknowns are blocked**: seen without a search, for any cleaner and any limit. -/
theorem halves_blocked : blocked 3 [1, 2] (cleaner.clean [([-1, 2, 0], 0), ([-1, 0, 3], 0)]) = true ∧ blocked 3 [1, 2] (cleaner.clean halves) = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M94Again.seek_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.seek_order

/-- info: 'Cleap.Bridge.M94Again.seek_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.seek_dead

/-- info: 'Cleap.Bridge.M94Again.seek_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.seek_same

/-- info: 'Cleap.Bridge.M94Again.seek_idle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.seek_idle

/-- info: 'Cleap.Bridge.M94Again.pushNew_idle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.pushNew_idle

/-- info: 'Cleap.Bridge.M94Again.key_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.key_iff

/-- info: 'Cleap.Bridge.M94Again.same_reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.same_reuse

/-- info: 'Cleap.Bridge.M94Again.one_hidden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.one_hidden

/-- info: 'Cleap.Bridge.M94Again.blocked_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.blocked_none

/-- info: 'Cleap.Bridge.M94Again.impossible_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.impossible_only

/-- info: 'Cleap.Bridge.M94Again.impossible_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Again.impossible_out

/-- info: 'Cleap.Bridge.M94Tests.no_inclusion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Tests.no_inclusion

/-- info: 'Cleap.Bridge.M94Tests.single_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M94Tests.single_goes

end Cleap.Bridge.M94Tests
