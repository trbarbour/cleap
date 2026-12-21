import Cleap.Source.Semantics
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.DetBind: a deterministic binding, read by its one value (step G9.2)

doc/TASK-G9.md G9.2, D3, D5, C2, T2; Fable's ruling on G9 (1). A bound term `e` is **deterministic**
when it derives exactly the approximations of one value `f ρ` of its environment, `f` monotone
(`DetT e f`). Then `let z := e; t` derives exactly what `t` derives with `z := f ρ`
(`derives_let_det`): no syntactic substitution, and no strictness. The class is a **law**
(`DetT`), closed under variables, the successor, pairs and failure; the generator's recogniser only
picks instances of it.

* **D3, the demand condition.** `f ρ` is total exactly when the parts of `ρ` it reads are
  (`total_succ_iff`): the demand of `z` is the demand of `y` it implies, and nothing stricter. A body
  that never reads `z` demands nothing of it.
* **D5, laziness** (`derives_let_failed`, T2): `failed` is the instance `f = ⊥`, so a binding that is
  never read introduces no strictness even when its right side fails.

Lean core and the source semantics only.
-/

namespace Cleap.Bridge.DetBind

open Cleap.Source

/-- **A deterministic term** (D3): `e` derives exactly the approximations of `f ρ`, and `f` is
monotone in the environment. -/
structure DetT {Γ : Ctx} {a : Ty} (e : Tm Γ a) (f : Env Γ → Val a) : Prop where
  derives : ∀ ρ w, Derives ρ e w ↔ w ⊑ f ρ
  mono : ∀ ρ ρ', Env.Le ρ ρ' → f ρ ⊑ f ρ'

namespace DetT

variable {Γ : Ctx}

/-- A variable reads its one value. -/
theorem var {a : Ty} (x : Var Γ a) : DetT (.var x) (fun ρ => ρ.get x) :=
  ⟨fun _ _ => Derives.var_iff, fun _ _ h => h _ x⟩

/-- The successor of a deterministic term. -/
theorem succ {e : Tm Γ .nat} {f : Env Γ → Val .nat} (h : DetT e f) :
    DetT (.succ e) (fun ρ => .succ (f ρ)) := by
  refine ⟨fun ρ w => ?_, fun ρ ρ' hl => .succ (h.mono ρ ρ' hl)⟩
  rw [Derives.succ_iff, Le.succ_iff]
  constructor
  · rintro (rfl | ⟨w', rfl, d⟩)
    · exact .inl rfl
    · exact .inr ⟨w', rfl, (h.derives ρ w').mp d⟩
  · rintro (rfl | ⟨w', rfl, l⟩)
    · exact .inl rfl
    · exact .inr ⟨w', rfl, (h.derives ρ w').mpr l⟩

/-- A pair of deterministic terms. -/
theorem pair {a b : Ty} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {f₁ : Env Γ → Val a} {f₂ : Env Γ → Val b}
    (h₁ : DetT e₁ f₁) (h₂ : DetT e₂ f₂) : DetT (.pair e₁ e₂) (fun ρ => .pair (f₁ ρ) (f₂ ρ)) := by
  refine ⟨fun ρ w => ?_, fun ρ ρ' hl => .pair (h₁.mono ρ ρ' hl) (h₂.mono ρ ρ' hl)⟩
  rw [Derives.pair_iff, Le.pair_iff]
  constructor
  · rintro (rfl | ⟨w₁, w₂, rfl, d₁, d₂⟩)
    · exact .inl rfl
    · exact .inr ⟨w₁, w₂, rfl, (h₁.derives ρ w₁).mp d₁, (h₂.derives ρ w₂).mp d₂⟩
  · rintro (rfl | ⟨w₁, w₂, rfl, l₁, l₂⟩)
    · exact .inl rfl
    · exact .inr ⟨w₁, w₂, rfl, (h₁.derives ρ w₁).mpr l₁, (h₂.derives ρ w₂).mpr l₂⟩

/-- Zero. -/
theorem nzero : DetT (.nzero : Tm Γ .nat) (fun _ => .nzero) :=
  ⟨fun _ _ => Derives.nzero_iff, fun _ _ _ => Le.refl _⟩

/-- Failure: the value `⊥` (D5). -/
theorem failed {a : Ty} : DetT (.failed : Tm Γ a) (fun _ => .bot) :=
  ⟨fun _ _ => Derives.failed_iff.trans Le.bot_iff.symm, fun _ _ _ => .bot⟩

end DetT

/-- **D3, the binding of a deterministic term**: `let z := e; t` derives `v` exactly when `t`
derives it with `z` bound to `f ρ`. -/
theorem derives_let_det {Γ : Ctx} {a b : Ty} {e : Tm Γ a} {f : Env Γ → Val a} (h : DetT e f)
    {t : Tm (a :: Γ) b} {ρ : Env Γ} {v : Val b} :
    Derives ρ (.let_ e t) v ↔ Derives (.cons (f ρ) ρ) t v := by
  rw [Derives.let_iff]
  constructor
  · rintro ⟨u, du, dt⟩
    exact dt.env_mono (Env.Le.cons ((h.derives ρ u).mp du) (fun _ _ => Le.refl _))
  · intro dt
    exact ⟨f ρ, (h.derives ρ _).mpr (Le.refl _), dt⟩

/-- **D5 (T2), laziness**: a binding of `failed` that the body never reads changes nothing: the body
derives what it derives with `⊥` bound. -/
theorem derives_let_failed {Γ : Ctx} {a b : Ty} {t : Tm (a :: Γ) b} {ρ : Env Γ} {v : Val b} :
    Derives ρ (.let_ .failed t) v ↔ Derives (.cons .bot ρ) t v :=
  derives_let_det DetT.failed

/-- **D3, the demand condition** for the successor: `succ u` is total exactly when `u` is. -/
theorem total_succ_iff (u : Val .nat) : Total (Val.succ u) ↔ Total u := Total.succ_iff

end Cleap.Bridge.DetBind

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.DetBind.derives_let_det' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.DetBind.derives_let_det
/-- info: 'Cleap.Bridge.DetBind.DetT.succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.DetBind.DetT.succ
