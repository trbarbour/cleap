import Cleap.Source.Semantics
theorem CleapLibraryModule.Cleap.Source.Renaming.source : True := trivial


/-!
# Stability under renaming and weakening (step S1, R1 and R2)

With intrinsic scoping (S1b), a "consistent renaming of variables" is a context morphism
`r : Ren Γ Δ`, and an environment `ρ'` for `Δ` *agrees with* `ρ` for `Γ` along `r` when every
variable keeps its value: `ρ'.get (r a x) = ρ.get x`. R2 says renaming preserves `Derives` in
both directions under that agreement; R1 (weakening) is the instance `r = Ren.skip`. The
renaming need not be injective, so contraction is covered as well.

Both directions are proved by structural induction on the term, using the inversion equations
of `Semantics.lean`, so the proof never needs to invert a derivation whose term is an
application of `rename`.
-/

namespace Cleap.Source

/-- `ρ'` agrees with `ρ` along the renaming `r`. -/
def Env.Agree {Γ Δ : Ctx} (r : Ren Γ Δ) (ρ : Env Γ) (ρ' : Env Δ) : Prop :=
  ∀ (a : Ty) (x : Var Γ a), ρ'.get (r a x) = ρ.get x

/-- Agreement survives binding the same value on both sides. -/
theorem Env.Agree.lift {Γ Δ : Ctx} {b : Ty} {r : Ren Γ Δ} {ρ : Env Γ} {ρ' : Env Δ}
    (h : Env.Agree r ρ ρ') (u : Val b) : Env.Agree r.lift (.cons u ρ) (.cons u ρ') := by
  intro a x
  cases x with
  | here => rfl
  | there x => exact h a x

/-- **R2.** A renaming, read against agreeing environments, preserves `Derives` both ways. -/
theorem Derives.rename_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) :
    ∀ {Δ : Ctx} {r : Ren Γ Δ} {ρ : Env Γ} {ρ' : Env Δ} {v : Val a},
      Env.Agree r ρ ρ' → (Derives ρ' (e.rename r) v ↔ Derives ρ e v) := by
  induction e with
  | var x =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.var_iff, h _ x]
  | let_ e₁ e₂ ih₁ ih₂ =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.let_iff]
    exact ⟨fun ⟨u, h₁, h₂⟩ => ⟨u, (ih₁ h).mp h₁, (ih₂ (h.lift u)).mp h₂⟩,
           fun ⟨u, h₁, h₂⟩ => ⟨u, (ih₁ h).mpr h₁, (ih₂ (h.lift u)).mpr h₂⟩⟩
  | choice e₁ e₂ ih₁ ih₂ =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.choice_iff, ih₁ h, ih₂ h]
  | failed =>
    intro Δ r ρ ρ' v _
    simp only [Tm.rename, Derives.failed_iff]
  | zero =>
    intro Δ r ρ ρ' v _
    simp only [Tm.rename, Derives.zero_iff]
  | one =>
    intro Δ r ρ ρ' v _
    simp only [Tm.rename, Derives.one_iff]
  | pair e₁ e₂ ih₁ ih₂ =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.pair_iff, ih₁ h, ih₂ h]
  | fst e ih =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.fst_iff, ih h]
  | snd e ih =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.snd_iff, ih h]
  | caseBit s t f ihs iht ihf =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.caseBit_iff, ihs h, iht h, ihf h]
  | nzero =>
    intro Δ r ρ ρ' v _
    simp only [Tm.rename, Derives.nzero_iff]
  | succ e ih =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.succ_iff, ih h]
  | caseNat s z f ihs ihz ihf =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.caseNat_iff, ihs h, ihz h]
    exact or_congr_right (or_congr_right
      ⟨fun ⟨u, h₁, h₂⟩ => ⟨u, h₁, (ihf (h.lift u)).mp h₂⟩,
       fun ⟨u, h₁, h₂⟩ => ⟨u, h₁, (ihf (h.lift u)).mpr h₂⟩⟩)
  | free =>
    intro Δ r ρ ρ' v _
    simp only [Tm.rename, Derives.free_iff]
  | eq e₁ e₂ ih₁ ih₂ =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.eq_iff, ih₁ h, ih₂ h]
  | guard c e ihc ihe =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.guard_iff, ihc h, ihe h]
  | atom rel ts k =>
    intro Δ r ρ ρ' v h
    have hl : ∀ ts : List (Int × Var _ .nat),
        linVal ρ' (ts.map fun p => (p.1, r _ p.2)) = linVal ρ ts := by
      intro ts
      induction ts with
      | nil => rfl
      | cons p ts ih => simp only [List.map_cons, linVal, h _ p.2, ih]
    simp only [Tm.rename, Derives.atom_iff, hl]
  | recNat s z f ihs ihz ihf =>
    intro Δ r ρ ρ' v h
    have hi : ∀ (n : Val .nat) (v : Val _),
        Iter ρ' (z.rename r) (f.rename r.lift.lift) n v ↔ Iter ρ z f n v := by
      intro n v
      constructor
      · intro hh
        induction hh with
        | bot => exact .bot
        | zero hz => exact .zero ((ihz h).mp hz)
        | succ _ hf ih => exact .succ ih ((ihf ((h.lift _).lift _)).mp hf)
      · intro hh
        induction hh with
        | bot => exact .bot
        | zero hz => exact .zero ((ihz h).mpr hz)
        | succ _ hf ih => exact .succ ih ((ihf ((h.lift _).lift _)).mpr hf)
    simp only [Tm.rename, Derives.recNat_iff, ihs h, hi]
  | checked o x y =>
    intro Δ r ρ ρ' v h
    simp only [Tm.rename, Derives.checked_iff, h _ x, h _ y]

/-- `cons u ρ` agrees with `ρ` along `Ren.skip`. -/
theorem Env.Agree.skip {Γ : Ctx} {b : Ty} (ρ : Env Γ) (u : Val b) :
    Env.Agree Ren.skip ρ (.cons u ρ) := fun _ _ => rfl

/-- **R1.** Adding an unused binding (of any value) preserves `Derives` both ways. -/
theorem Derives.weaken_iff {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (u : Val b) : Derives (.cons u ρ) (e.weaken (b := b)) v ↔ Derives ρ e v :=
  Derives.rename_iff e (Env.Agree.skip ρ u)

/-- **R1, as source syntax.** An unused `let` is invisible, whatever its bound expression —
even `failed` (compare E3) or a choice. -/
theorem Derives.let_unused_iff {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ b} {e : Tm Γ a}
    {v : Val a} : Derives ρ (.let_ e₁ e.weaken) v ↔ Derives ρ e v := by
  rw [Derives.let_iff]
  exact ⟨fun ⟨u, _, h⟩ => (Derives.weaken_iff u).mp h,
         fun h => ⟨.bot, .bot, (Derives.weaken_iff .bot).mpr h⟩⟩

end Cleap.Source
