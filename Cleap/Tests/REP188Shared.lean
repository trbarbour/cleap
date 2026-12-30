import Cleap.Bridge.REP187Lanes
import Cleap.Tests.REP163Data

/-!
# Cleap.Tests.REP188Shared: the bound of a case, for any region and any cases (step REP188)

doc/TASK-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP188.md. Step REP187 has `lane_least` for its own five cases. Here the tails
that stay, the masks and the walk are arguments, so another region needs its weights only.
-/

namespace Cleap.Tests.REP188

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-- The masks of a walk: the tails that stay in each case have the mask `noise`, and those of `named` have their own. -/
def masks (frozen : List (List (Fin 7))) (noise : Nat) (named : List (List (Fin 7) × Nat)) : Masked :=
  (frozen.map fun w => (w.map Fin.val, noise)) ++ named.map fun p => (p.1.map Fin.val, p.2)

/-- **The bound of a case, from a walk that many cases share.** The case has the lane `i`, and `n` tails are not enough. -/
theorem shared_least {frozen : List (List (Fin 7))} {noise usual all : Nat} {named : List (List (Fin 7) × Nat)} {N : Place}
    (walked : pass usual 7 [] (start N fields) (masks frozen noise named) = all + 1) (room : ∀ i, lane i usual ≤ 524287)
    (apart : named.all (fun p => !decide (p.1 ∈ frozen)) = true) (i : Nat) {stay omit_ : List (List (Fin 7))} {n : Nat}
    (own : (Nat.beq (lane i noise) 0 && Nat.ble (lane i usual) 65535) = true)
    (known : stay.all (fun w => decide (w ∈ named.map Prod.fst)) = true)
    (allowed : named.all (fun p => (Nat.ble (lane i p.2) 65535 || decide (p.1 ∈ omit_)) &&
      (Nat.beq (lane i p.2) 0 || !decide (p.1 ∈ stay))) = true)
    (different : fresh (fun w => Open.place [1957, 326, 65, 16, 5, 2, 1] [] (w.map Fin.val)) (frozen ++ stay) 0 = true)
    (big : Nat.blt (65535 * n) (lane i all + 65535 * (frozen ++ stay).length) = true)
    {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) (there : ∀ w ∈ stay, w ∈ ws) (no : ∀ w ∈ omit_, w ∉ ws) :
    n + 1 ≤ ws.length := by
  obtain ⟨own₀, own₁⟩ := (Bool.and_eq_true _ _).mp own
  have quiet := Nat.eq_of_beq_eq_true own₀
  obtain ⟨loads, all⟩ := pass_sound walked fields_nodup (Nat.le_refl 7) room (by decide +kernel) i
  have know (v : List (Fin 7)) (hv : v.Nodup) := loads (v.map Fin.val) (nodup_map hv fun x _ y _ => Fin.eq_of_val_eq) fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact mem_fields y
  -- What the mask of a tail in the list says in this lane.
  have listed {v : List (Fin 7)} {m : Nat} (hm : (v.map Fin.val, m) ∈ masks frozen noise named) :
      lane i m = 0 ∨ (v, m) ∈ named := by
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
      rcases mask_or (usual := usual) (w := v.map Fin.val) (E := masks frozen noise named) with e | e
      · rw [e]
        exact Nat.le_of_ble_eq_true own₁
      · rcases listed e with z | hn
        · exact z ▸ Nat.zero_le _
        · exact ((Bool.or_eq_true _ _).mp (checked hn).1).elim Nat.le_of_ble_eq_true fun ho => absurd hv (no v (of_decide_eq_true ho)))
    all fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have hin : v.map Fin.val ∈ (masks frozen noise named).map Prod.fst := by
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

end Cleap.Tests.REP188
