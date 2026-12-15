import KicsLean.Transport
import KicsLean.RigidProofs

/-!
# KicsLean.MonoGeneric: monotonicity lemmas over any target type (step 3i, I3)

The hand-written monotonicity lemmas of `Proofs.lean` are stated for `N.L` results. Generated
code calls the same runtime combinators at generated result types, so the evidence that the
generator emits (decision J2 of doc/TASK-3i.md) needs them for any target `R` with the
congruences of `MonoTarget`:

* `ensure.G_le`, `ensure.L_le`: `b &> x` is monotone in fuel, in `b` and in `x`;
* `Transport.lawfulProbeOf`: `LawfulProbe` for a type whose order is its own (a generated
  native `Approx`), given that `toRef` and `ofRef` preserve the order.
-/

namespace KicsLean

section Ensure

variable {R : Type} [NonDet R] [ApproxOrder R] [MonoTarget R]

theorem ensure.G_le {x x' : R} {k k' : Bool.L → R} (hx : ApproxOrder.le x x')
    (hk : ∀ z, ApproxOrder.le (k z) (k' z)) :
    ∀ {b b' : Bool.L}, b ⊑ᵇ b' → ApproxOrder.le (ensure.G x k b) (ensure.G x' k' b') := by
  intro b b' hb
  induction hb with
  | cut => exact MonoTarget.cut_le _
  | false => exact MonoTarget.fail_le
  | true => exact hx
  | choice _ ih => exact MonoTarget.choice_le ih
  | fail => exact MonoTarget.fail_le
  | hole i => exact Bool.L.narrow_le i hk
  | guard _ ih => exact MonoTarget.guard_le ih

/-- `b &> x` is monotone in fuel, in the guard and in the value, at any target type. -/
theorem ensure.L_le : ∀ {n m : Nat}, n ≤ m → ∀ {b b' : Bool.L} {x x' : R}, b ⊑ᵇ b' →
    ApproxOrder.le x x' → ApproxOrder.le (ensure.L n b x) (ensure.L m b' x')
  | 0, 0, _, _, _, _, _, hb, hx => ensure.G_le hx (fun _ => MonoTarget.cut_le _) hb
  | 0, _ + 1, _, _, _, _, _, hb, hx => ensure.G_le hx (fun _ => MonoTarget.cut_le _) hb
  | _ + 1, 0, h, _, _, _, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, _, _, _, _, hb, hx =>
    ensure.G_le hx (fun z => ensure.L_le (Nat.le_of_succ_le_succ h) (.refl z) hx) hb

end Ensure

namespace Transport

variable {α ρ : Type} [Normalize ρ] [ApproxOrder ρ] [LawfulProbe ρ]

/-- `LawfulProbe` for a type with its own order `le`, when `toRef` and `ofRef` preserve it. -/
theorem lawfulProbeOf (I : RefIso α ρ) (le : α → α → Prop)
    (hto : ∀ {a b : α}, le a b → ApproxOrder.le (I.toRef a) (I.toRef b)) :
    @LawfulProbe α (normalize I.toRefMaps) ⟨le⟩ :=
  @LawfulProbe.mk α (normalize I.toRefMaps) ⟨le⟩ fun D t t' h => by
    rcases LawfulProbe.probe_approx (α := ρ) D (hto h) with h | h
    · exact .inl (by rw [probe_eq, h]; rfl)
    · exact .inr (by rw [probe_eq, probe_eq, h])

end Transport

end KicsLean
