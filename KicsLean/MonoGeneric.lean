import KicsLean.Transport
import KicsLean.RigidProofs
theorem CleapLibraryModule.KicsLean.MonoGeneric.runtime : True := trivial

/-!
# KicsLean.MonoGeneric: monotonicity lemmas over any target type (step 3i, I3)

The hand-written monotonicity lemmas of `Proofs.lean` are stated for `N.L` results. Generated
code calls the same runtime combinators at generated result types, so the evidence that the
generator emits (decision J2 of doc/TASK-3i.md) needs them for any target `R` with the
congruences of `MonoTarget`:

* `ensure.G_le`, `ensure.L_le`: `b &> x` is monotone in fuel, in `b` and in `x`;
* `Transport.lawfulProbeOf`: `LawfulProbe` for a type whose order is its own (a generated
  native `Approx`), given that `toRef` and `ofRef` preserve the order.

It also holds `NonDetHom` (step 3i, I5): a map between `NonDet` types that commutes with
`choice`, `fail`, `guard` and `cut` commutes with every runtime combinator written over
`NonDet` alone (`narrow`, `ensure`). A generated `toRef` is one, by `rfl`, so a generated
query can be read as a reference program.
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

/-! ## `NonDet` homomorphisms (step 3i, I5) -/

/-- A map that commutes with the `NonDet` constructors. -/
structure NonDetHom {α β : Type} [NonDet α] [NonDet β] (h : α → β) : Prop where
  choice : ∀ (i : ID) (ars : List Nat) (alts : Nat → α),
    h (NonDet.choice i ars alts) = NonDet.choice i ars (fun q => h (alts q))
  fail : h NonDet.fail = NonDet.fail
  guard : ∀ (g : ID) (c : Constraint) (x : α), h (NonDet.guard g c x) = NonDet.guard g c (h x)
  cut : h NonDet.cut = NonDet.cut

namespace NonDetHom

variable {α β : Type} [NonDet α] [NonDet β] {h : α → β}

theorem bool_narrow (H : NonDetHom h) (i : ID) (k : Bool.L → α) :
    h (Bool.L.narrow i k) = Bool.L.narrow i (fun z => h (k z)) := by
  unfold Bool.L.narrow
  rw [H.choice]; congr 1; funext q
  rcases q with _ | _ | q
  · rfl
  · rfl
  · exact H.fail

theorem ensure_G (H : NonDetHom h) (x : α) (k : Bool.L → α) :
    ∀ b : Bool.L, h (ensure.G x k b) = ensure.G (h x) (fun z => h (k z)) b
  | .false => H.fail
  | .true => rfl
  | .choice i ars alts => by
    simp only [ensure.G]; rw [H.choice]; congr 1; funext q; exact ensure_G H x k (alts q)
  | .fail => H.fail
  | .hole i => bool_narrow H i k
  | .guard g c b => by simp only [ensure.G]; rw [H.guard, ensure_G H x k b]
  | .cut => H.cut

/-- `h (b &> x) = b &> h x`, at every fuel. -/
theorem ensure_L (H : NonDetHom h) : ∀ (n : Nat) (b : Bool.L) (x : α),
    h (ensure.L n b x) = ensure.L n b (h x)
  | 0, b, x => by
    simp only [ensure.L]; rw [ensure_G H]; congr 1; funext z; exact H.cut
  | n + 1, b, x => by
    simp only [ensure.L]; rw [ensure_G H]; congr 1; funext z; exact ensure_L H n z x

theorem n_narrow (H : NonDetHom h) (i : ID) (k : N.L → α) :
    h (N.L.narrow i k) = N.L.narrow i (fun z => h (k z)) := by
  unfold N.L.narrow
  rw [H.choice]; congr 1; funext q
  rcases q with _ | _ | q
  · rfl
  · rfl
  · exact H.fail

/-- `h` commutes with `N.L.knownG` when it commutes with the hole continuation (step N3). -/
theorem n_knownG (H : NonDetHom h) {k : N.L → (Nat → α) → α} {k' : N.L → (Nat → β) → β}
    (hk : ∀ t (κ : Nat → α), h (k t κ) = k' t (fun a => h (κ a))) :
    ∀ (x : N.L) (κ : Nat → α), h (N.L.knownG k x κ) = N.L.knownG k' x (fun a => h (κ a))
  | .zero, _ => rfl
  | .succ x, κ => n_knownG H hk x (fun a => κ (a + 1))
  | .choice i ars alts, κ => by
    simp only [N.L.knownG]; rw [H.choice]; congr 1; funext q; exact n_knownG H hk (alts q) κ
  | .fail, _ => H.fail
  | .hole i, κ => by
    simp only [N.L.knownG]; rw [n_narrow H]; congr 1; funext t; exact hk t κ
  | .guard g c x, κ => by simp only [N.L.knownG]; rw [H.guard, n_knownG H hk x κ]
  | .cut, _ => H.cut

/-- `h (known n x κ) = known n x (h ∘ κ)` for the reference numbers, at every fuel (step N3:
the generated `Known` reads through `toRef`, so a generated rigid call's reference reading is
the reference rigid call). -/
theorem n_known (H : NonDetHom h) : ∀ (n : Nat) (x : N.L) (κ : Nat → α),
    h (N.L.known n x κ) = N.L.known n x (fun a => h (κ a))
  | 0, x, κ => n_knownG H (fun _ _ => H.cut) x κ
  | n + 1, x, κ => n_knownG H (fun t κ => n_known H n t κ) x κ

end NonDetHom

end KicsLean
