import Cleap.Prelude
import KicsLean.GoodGeneric
theorem CleapLibraryModule.Cleap.PreludeProofs.runtime : True := trivial

/-!
# Cleap.PreludeProofs: laws of the prelude's combinators (TASK-3i I3)

Generated monotonicity proofs (`Cleap.Meta.Evidence`) use these for the combinators that
generated code calls from `Cleap.Prelude`.

It also holds the supply lemmas of J4 (T7): IDs created at different sites of one supply
never collide, and an argument hole is never a supply ID. They are proved here, next to the
other prelude laws, rather than in `Cleap.Prelude`, which must stay a definitions-only,
axiom-free target for generated code.
-/

namespace Cleap

/-- A program choice `a <|> b` is monotone in both suspended operands. -/
theorem choice2_mono {α : Type} [KicsLean.NonDet α] [KicsLean.ApproxOrder α] [KicsLean.MonoTarget α]
    (i : KicsLean.ID) {a a' b b' : Unit → α}
    (ha : ∀ u, KicsLean.ApproxOrder.le (a u) (a' u)) (hb : ∀ u, KicsLean.ApproxOrder.le (b u) (b' u)) :
    KicsLean.ApproxOrder.le (choice2 i a b) (choice2 i a' b') :=
  KicsLean.MonoTarget.choice_le fun
    | 0 => ha ()
    | 1 => hb ()
    | _ + 2 => KicsLean.MonoTarget.fail_le

/-! ## J4: supply discipline (T7) -/

/-- `t` is handed out below the supply `s`: every supply derived from `s` by `split` (which
conses) has the form `p ++ s`. -/
def Supply.Below (t s : KicsLean.Supply) : Prop := ∃ p, t = p ++ s

theorem Supply.below_refl (s : KicsLean.Supply) : Supply.Below s s := ⟨[], rfl⟩

theorem Supply.below_split_left {t s : KicsLean.Supply} (h : Supply.Below t s) :
    Supply.Below (KicsLean.Supply.split t).1 s := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨0 :: p, rfl⟩

theorem Supply.below_split_right {t s : KicsLean.Supply} (h : Supply.Below t s) :
    Supply.Below (KicsLean.Supply.split t).2 s := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨1 :: p, rfl⟩

theorem Supply.below_site {t : KicsLean.Supply} (n : Nat) {s : KicsLean.Supply}
    (h : Supply.Below t (Supply.site n s)) : Supply.Below t s := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p ++ [n], by simp [Supply.site]⟩

/-- `idAt` is injective in the site, and in the supply. -/
theorem Supply.idAt_inj {n m : Nat} {s t : KicsLean.Supply} (h : Supply.idAt n s = Supply.idAt m t) :
    n = m ∧ s = t := by
  simp only [Supply.idAt, Supply.site, KicsLean.Supply.id, KicsLean.ID.prog.injEq,
    List.cons.injEq] at h
  exact h

theorem Supply.idAt_injective (s : KicsLean.Supply) : Function.Injective (fun n => Supply.idAt n s) :=
  fun _ _ h => (Supply.idAt_inj h).1

/-- Supplies below two different sites of one supply are different: so are their IDs. -/
theorem Supply.below_sites_ne {n m : Nat} {s t u : KicsLean.Supply} (hnm : n ≠ m)
    (ht : Supply.Below t (Supply.site n s)) (hu : Supply.Below u (Supply.site m s)) : t ≠ u := by
  obtain ⟨p, rfl⟩ := ht
  obtain ⟨q, rfl⟩ := hu
  intro h
  have hl : p.length = q.length := by
    have := congrArg List.length h
    simp [Supply.site] at this
    omega
  have := (List.append_inj h hl).2
  simp [Supply.site] at this
  exact hnm this

/-- IDs created below two different sites of one supply never collide (J4). -/
theorem Supply.id_below_sites_ne {n m : Nat} {s t u : KicsLean.Supply} (hnm : n ≠ m)
    (ht : Supply.Below t (Supply.site n s)) (hu : Supply.Below u (Supply.site m s)) :
    KicsLean.Supply.id t ≠ KicsLean.Supply.id u := by
  intro h
  simp only [KicsLean.Supply.id, KicsLean.ID.prog.injEq] at h
  exact Supply.below_sites_ne hnm ht hu h

/-- An argument hole is never a supply ID (J4). -/
theorem Supply.arg_ne_id (k : Nat) (i : KicsLean.ID) (s : KicsLean.Supply) :
    KicsLean.ID.arg k i ≠ KicsLean.Supply.id s := by
  simp [KicsLean.Supply.id]

end Cleap

namespace Cleap

/-- A program choice `a <|> b` is good when both operands are, in the scope extended by the
choice (step E1, E1.3). Its ID comes from the supply, so it is in scope. -/
theorem choice2_sw {α : Type} [KicsLean.NonDet α] [KicsLean.ScopeShape α] {Γ : KicsLean.Scope}
    {i : KicsLean.ID} {a b : Unit → α} (hi : KicsLean.InScope Γ i)
    (ha : ∀ u, KicsLean.GoodS ((i, 0) :: Γ) (a u)) (hb : ∀ u, KicsLean.GoodS ((i, 0) :: Γ) (b u)) :
    KicsLean.GoodS Γ (choice2 i a b) :=
  KicsLean.ScopeShape.choice hi fun
    | 0, _, h => by cases h; exact ha ()
    | 1, _, h => by cases h; exact hb ()
    | _ + 2, _, h => by cases h

/-- A supply site's ID is in every scope. -/
theorem idAt_inScope (Γ : KicsLean.Scope) (n : Nat) (s : KicsLean.Supply) :
    KicsLean.InScope Γ (Supply.idAt n s) := trivial

end Cleap
