import Cleap.Tests.REP176Data
import Cleap.Tests.REP187First
import Cleap.Tests.REP187Rest

/-!
# Cleap.Tests.REP187Five: five cases of the region from one walk (step REP187)

doc/TASK-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP187.md. Step REP176 showed four cases for 1,055 tails in the region, each with
a walk of its own. Its 558 cases for 1,059 would need 558 walks.

* **`lane_least`**: the bound of a case, from a walk that many cases share.
* **`five`**: the four cases of step REP176 have 1,984 tails or more, and a deep case of the 558 has 1,988.
* **`region`**: the four cases together, again without a hypothesis on the tails that may be exchanged.
* Controls. `wrong_weight`: one weight of one case is too large by 4 of 65,535, and the walk refuses. `left_out`: without the third case,
  the others don't cover all lists.
-/

namespace Cleap.Tests.REP187

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163
open Cleap.Tests.REP176 (frozen all_nil all_cons)

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-- **The one walk.** -/
theorem walked : pass usual 7 [] (start table fields) masks = all + 1 :=
  (pass_parts root_fine (Nat.eq_of_beq_eq_true root_sum) (Nat.eq_of_beq_eq_true part0) (Nat.eq_of_beq_eq_true part1)
    (Nat.eq_of_beq_eq_true part2) (Nat.eq_of_beq_eq_true part3) (Nat.eq_of_beq_eq_true part4) (Nat.eq_of_beq_eq_true part5)
    (Nat.eq_of_beq_eq_true part6)).trans (Nat.eq_of_beq_eq_true (by decide +kernel))

/-- No lane allows more than the noise. -/
theorem usual_le (i : Nat) : lane i usual ≤ 524287 := by
  match i with
  | 0 => decide +kernel
  | i + 1 =>
    have e : usual / Wide = lanes 65535 8 := by decide +kernel
    show lane i (usual / Wide) ≤ _
    exact e ▸ Nat.le_trans (lane_lanes (by decide)) (by decide)

/-- No tail with a mask of its own is a frozen one. This is the same for all cases. -/
theorem apart : named.all (fun p => !decide (p.1 ∈ frozen)) = true := by decide +kernel

/-- **The bound of a case, from the shared walk.** The case has the lane `i`, and `n` tails are not enough. -/
theorem lane_least (i : Nat) {stay omit_ : List (List (Fin 7))} {n : Nat}
    (own : (Nat.beq (lane i 524287) 0 && Nat.ble (lane i usual) 65535) = true)
    (known : stay.all (fun w => decide (w ∈ named.map Prod.fst)) = true)
    (allowed : named.all (fun p => (Nat.ble (lane i p.2) 65535 || decide (p.1 ∈ omit_)) &&
      (Nat.beq (lane i p.2) 0 || !decide (p.1 ∈ stay))) = true)
    (different : fresh (fun w => Open.place [1957, 326, 65, 16, 5, 2, 1] [] (w.map Fin.val)) (frozen ++ stay) 0 = true)
    (big : Nat.blt (65535 * n) (lane i all + 65535 * (frozen ++ stay).length) = true)
    {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) (there : ∀ w ∈ stay, w ∈ ws) (no : ∀ w ∈ omit_, w ∉ ws) :
    n + 1 ≤ ws.length := by
  obtain ⟨own₀, own₁⟩ := (Bool.and_eq_true _ _).mp own
  have quiet := Nat.eq_of_beq_eq_true own₀
  obtain ⟨loads, all⟩ := pass_sound walked fields_nodup (Nat.le_refl 7) usual_le (by decide +kernel) i
  have know (v : List (Fin 7)) (hv : v.Nodup) := loads (v.map Fin.val) (nodup_map hv fun x _ y _ => Fin.eq_of_val_eq) fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact mem_fields y
  -- What the mask of a tail in the list says in this lane.
  have listed {v : List (Fin 7)} {m : Nat} (hm : (v.map Fin.val, m) ∈ masks) :
      lane i m = 0 ∨ (v, m) ∈ named := by
    unfold masks at hm
    refine (List.mem_append.mp hm).imp (fun hm => ?_) fun hm => ?_
    · obtain ⟨w, _, e⟩ := List.mem_map.mp hm
      exact (Prod.mk.inj e).2 ▸ quiet
    · obtain ⟨⟨w, k⟩, hw, e⟩ := List.mem_map.mp hm
      cases plain_inj (Prod.mk.inj e).1
      cases (Prod.mk.inj e).2
      exact hw
  have checked {p : List (Fin 7) × Nat} (hp : p ∈ named) := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp allowed p hp)
  have := least (D := 65535) (K := plain (frozen ++ stay)) (serves h) fields_nodup (plain_nodup (fresh_nodup different).1)
    (List.map_subset _ fun w hw => (List.mem_append.mp hw).elim (kept w) (there w))
    (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      refine Nat.le_trans (know v (h.nodup v hv)) ?_
      rcases mask_or (usual := usual) (w := v.map Fin.val) (E := masks) with e | e
      · rw [e]
        exact Nat.le_of_ble_eq_true own₁
      · rcases listed e with z | hn
        · exact z ▸ Nat.zero_le _
        · exact ((Bool.or_eq_true _ _).mp (checked hn).1).elim Nat.le_of_ble_eq_true fun ho => absurd hv (no v (of_decide_eq_true ho)))
    all fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have hin : v.map Fin.val ∈ masks.map Prod.fst := by
        unfold masks
        rw [List.map_append, List.map_map, List.map_map]
        exact List.mem_append.mpr ((List.mem_append.mp hv).imp (fun hv => List.mem_map.mpr ⟨v, hv, rfl⟩)
          fun hv => by
            obtain ⟨p, hp, e⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp known v hv))
            exact List.mem_map.mpr ⟨p, hp, congrArg (List.map Fin.val) e⟩)
      refine Nat.le_zero.mp (Nat.le_trans (know v (h.nodup v ((List.mem_append.mp hv).elim (kept v) (there v)))) (Nat.le_of_eq ?_))
      rcases listed (mask_mem (usual := usual) hin) with z | hn
      · exact z
      · refine ((Bool.or_eq_true _ _).mp (checked hn).2).elim Nat.eq_of_beq_eq_true fun ho => ?_
        exact (List.mem_append.mp hv).elim (fun hf => absurd hf (of_decide_eq_false ((Bool.not_eq_true' _).mp (List.all_eq_true.mp apart _ hn))))
          fun hs => absurd hs (of_decide_eq_false ((Bool.not_eq_true' _).mp ho))
  unfold plain at this
  rw [List.length_map, List.length_map] at this
  exact Nat.lt_of_not_le fun few =>
    Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true big) this) (Nat.mul_le_mul_left 65535 few)

/-- What a case says: a full list with the frozen tails and with these, and without those, has `n` tails or more. -/
def Bound (c : Case) (n : Nat) : Prop :=
  ∀ {ws : List (List (Fin 7))}, Full ws → (∀ w ∈ frozen, w ∈ ws) → (∀ w ∈ c.stay, w ∈ ws) → (∀ w ∈ c.omit_, w ∉ ws) → n ≤ ws.length

/-- The case with this number. -/
def case (i : Nat) : Case := cases.getD i ⟨[], []⟩

theorem case0 : Bound (case 0) 1984 :=
  lane_least 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem case1 : Bound (case 1) 1984 :=
  lane_least 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem case2 : Bound (case 2) 1984 :=
  lane_least 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem case3 : Bound (case 3) 1984 :=
  lane_least 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- **The held-out case**: 56 tails that are named, and 1,059 tails in the region. -/
theorem held_out : Bound (case 4) 1988 :=
  lane_least 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **All five bounds, from one walk.** -/
theorem five : Bound (case 0) 1984 ∧ Bound (case 1) 1984 ∧ Bound (case 2) 1984 ∧ Bound (case 3) 1984 ∧ Bound (case 4) 1988 :=
  ⟨case0, case1, case2, case3, held_out⟩

/-- **The bound of step REP176 again**: the first four cases are all there are. -/
theorem region {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) : 1984 ≤ ws.length := by
  by_cases h53126 : ([4, 2, 0, 1, 5] : List (Fin 7)) ∈ ws
  · by_cases h427653 : ([3, 1, 6, 5, 4, 2] : List (Fin 7)) ∈ ws
    · by_cases h5423 : ([4, 3, 1, 2] : List (Fin 7)) ∈ ws
      · exact case0 h kept (all_cons h53126 (all_cons h427653 (all_cons h5423 all_nil))) all_nil
      · exact case1 h kept (all_cons h53126 (all_cons h427653 all_nil)) (all_cons h5423 all_nil)
    · exact case2 h kept (all_cons h53126 all_nil) (all_cons h427653 all_nil)
  · exact case3 h kept all_nil (all_cons h53126 all_nil)

/-! ## Controls -/

/-- The weights with 4 more for one demand of the first case: the field 3, asked with the tail 0, 1, 2. -/
def corrupted : List Nat := packed.set 5875 (packed.getD 5875 0 + 4 * 65536)

/-- **The corrupted weight is refused.** The tail 0, 1, 2, 3 had a load of 65,532, and now it has one more than allowed. -/
theorem wrong_weight : corrupted.length = packed.length ∧
    part usual 6 (trie (corrupted.map spread)) masks 0 [] [1, 2, 3, 4, 5, 6] = 0 := by decide +kernel

/-- **Without the third case the others leave a list out.** So the join needs each case. -/
theorem left_out : ∃ ws : List (List (Fin 7)), (∀ w ∈ frozen, w ∈ ws) ∧
    ∀ c ∈ [case 0, case 1, case 3], ¬((∀ w ∈ c.stay, w ∈ ws) ∧ ∀ w ∈ c.omit_, w ∉ ws) := by
  refine ⟨[4, 2, 0, 1, 5] :: frozen, fun w hw => List.mem_cons_of_mem _ hw, ?_⟩
  have no : ([3, 1, 6, 5, 4, 2] : List (Fin 7)) ∉ [4, 2, 0, 1, 5] :: frozen := by decide +kernel
  exact all_cons (fun h => no (h.1 _ (.tail _ (.head _)))) (all_cons (fun h => no (h.1 _ (.tail _ (.head _))))
    (all_cons (fun h => h.2 _ (.head _) (.head _)) all_nil))

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.lane_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.lane_lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.lane_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.lane_zero
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.lane_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.lane_add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.lane_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.lane_sum
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.lane_and' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.lane_and
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.lane_under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.lane_under
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.lane_lanes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.lane_lanes
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.mask_ends' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.mask_ends
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.thin_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.thin_all
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.beyond_find' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.beyond_find
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.mask_find' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.mask_find
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.find_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.find_mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.mask_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.mask_or
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.mask_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.mask_mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.pass_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.pass_from
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.pass_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.pass_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Weights.pass_parts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Weights.pass_parts
/-- info: 'Cleap.Tests.REP187.root_fine' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.root_fine
/-- info: 'Cleap.Tests.REP187.root_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.root_sum
/-- info: 'Cleap.Tests.REP187.part0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.part0
/-- info: 'Cleap.Tests.REP187.part1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.part1
/-- info: 'Cleap.Tests.REP187.part2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.part2
/-- info: 'Cleap.Tests.REP187.part3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.part3
/-- info: 'Cleap.Tests.REP187.part4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.part4
/-- info: 'Cleap.Tests.REP187.part5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.part5
/-- info: 'Cleap.Tests.REP187.part6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.part6
/-- info: 'Cleap.Tests.REP187.walked' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.walked
/-- info: 'Cleap.Tests.REP187.usual_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.usual_le
/-- info: 'Cleap.Tests.REP187.apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.apart
/-- info: 'Cleap.Tests.REP187.lane_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.lane_least
/-- info: 'Cleap.Tests.REP187.case0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.case0
/-- info: 'Cleap.Tests.REP187.case1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.case1
/-- info: 'Cleap.Tests.REP187.case2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.case2
/-- info: 'Cleap.Tests.REP187.case3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.case3
/-- info: 'Cleap.Tests.REP187.held_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.held_out
/-- info: 'Cleap.Tests.REP187.five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.five
/-- info: 'Cleap.Tests.REP187.region' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.region
/-- info: 'Cleap.Tests.REP187.wrong_weight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.wrong_weight
/-- info: 'Cleap.Tests.REP187.left_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP187.left_out

end Cleap.Tests.REP187
