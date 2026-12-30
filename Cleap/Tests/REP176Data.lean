import Cleap.Bridge.REP176Bids
import Cleap.Tests.REP176Frozen

/-!
# Cleap.Tests.REP176Data: one case of a lower bound (step REP176)

doc/TASK-LEAN-AFTER-1440.md; results in doc/reports/REPORT-REP176.md. A case says of some tails that they are in the list, and of others
that they aren't. **`case_least`**: weights for the demands show how many tails a full list has in this case, if the tails `frozen` stay.
-/

namespace Cleap.Tests.REP176

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163

/-- **The bound of a case.** The tails that are there carry no weight, so each of them counts as a whole one. -/
theorem case_least {N : Place} {stay omit_ : List (List (Fin 7))} {k n : Nat}
    (done : Nat.beq (walk cap 7 [] (start N fields) (plain omit_) (plain (frozen ++ stay))) (k + 1) = true)
    (different : fresh (fun w => Open.place [1957, 326, 65, 16, 5, 2, 1] [] (w.map Fin.val)) (frozen ++ stay) 0 = true)
    (big : Nat.blt (cap * n) (k + cap * (frozen ++ stay).length) = true)
    {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) (there : ∀ w ∈ stay, w ∈ ws) (no : ∀ w ∈ omit_, w ∉ ws) :
    n + 1 ≤ ws.length := by
  obtain ⟨loads, all⟩ := walk_sound (Nat.eq_of_beq_eq_true done) fields_nodup (Nat.le_refl 7)
  have know (v : List (Fin 7)) (hv : v.Nodup) := loads (v.map Fin.val) (nodup_map hv fun x _ y _ => Fin.eq_of_val_eq) fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact mem_fields y
  have := least (D := cap) (K := plain (frozen ++ stay)) (serves h) fields_nodup (plain_nodup (fresh_nodup different).1)
    (List.map_subset _ fun w hw => (List.mem_append.mp hw).elim (kept w) (there w))
    (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      refine (know v (h.nodup v hv)).1 fun ho => ?_
      obtain ⟨u, hu, e⟩ := List.mem_map.mp ho
      exact no u hu (plain_inj e ▸ hv)) all fun w hw => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact (know v (h.nodup v ((List.mem_append.mp hv).elim (kept v) (there v)))).2 hw
  unfold plain at this
  rw [List.length_map, List.length_map] at this
  exact Nat.lt_of_not_le fun few =>
    Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true big) this) (Nat.mul_le_mul_left cap few)

/-- Nothing to show. -/
theorem all_nil {β : Type} {p : β → Prop} : ∀ x ∈ ([] : List β), p x := nofun

/-- One more. -/
theorem all_cons {β : Type} {p : β → Prop} {a : β} {l : List β} (h : p a) (t : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x :=
  fun x hx => (List.mem_cons.mp hx).elim (· ▸ h) (t x)

end Cleap.Tests.REP176
