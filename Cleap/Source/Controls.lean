import Cleap.Source.Examples

/-!
# Two wrong semantics as negative controls (step S1, N1 and N2)

Each control changes exactly one thing about `Derives` and is shown to disagree with it on one
of the distinguishing examples. They are what makes E1 and E3 *tests*: a semantics that fails
to distinguish them would pass the examples only by accident.

* **N1, eager `let`.** `DerivesEager` is `Derives` with one change: `let` demands a *total*
  value of its bound expression. It loses E3's observation (`let x := failed; zero`).
* **N2, substitution.** `DerivesSubst` evaluates `let x := e₁; e₂` as `e₂[e₁/x]`, so each use
  of `x` re-evaluates `e₁` (run-time choice, not call-time choice). It admits `(0, 1)` for E1.

The controls are defined independently of `Derives` (each rule written out again) rather than
by parameterising one judgement, so that an error in the real judgement cannot silently carry
over into its controls. Only closed terms are needed for N2: after substitution no variable is
ever looked up, so `DerivesSubst` has no environment and no variable rule.
-/

namespace Cleap.Source

/-! ## N1: eager `let` -/

/-- `Derives` with an eager `let`: the bound expression must produce a total value. Every other
rule is unchanged. -/
inductive DerivesEager : {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Val a → Prop where
  | bot {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : DerivesEager ρ e .bot
  | var {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ a} {v : Val a} :
      v ⊑ ρ.get x → DerivesEager ρ (.var x) v
  | let_ {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm (a :: Γ) b} {u : Val a}
      {v : Val b} :
      Total u → DerivesEager ρ e₁ u → DerivesEager (.cons u ρ) e₂ v →
        DerivesEager ρ (.let_ e₁ e₂) v
  | choiceL {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {v : Val a} :
      DerivesEager ρ e₁ v → DerivesEager ρ (.choice e₁ e₂) v
  | choiceR {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {v : Val a} :
      DerivesEager ρ e₂ v → DerivesEager ρ (.choice e₁ e₂) v
  | zero {Γ : Ctx} {ρ : Env Γ} : DerivesEager ρ .zero .zero
  | one {Γ : Ctx} {ρ : Env Γ} : DerivesEager ρ .one .one
  | pair {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {v₁ : Val a}
      {v₂ : Val b} :
      DerivesEager ρ e₁ v₁ → DerivesEager ρ e₂ v₂ → DerivesEager ρ (.pair e₁ e₂) (.pair v₁ v₂)
  | fst {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ (.pair a b)} {v : Val a} :
      DerivesEager ρ e (.pair v .bot) → DerivesEager ρ (.fst e) v
  | snd {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ (.pair a b)} {v : Val b} :
      DerivesEager ρ e (.pair .bot v) → DerivesEager ρ (.snd e) v
  | caseZero {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .bit} {t f : Tm Γ c} {v : Val c} :
      DerivesEager ρ s .zero → DerivesEager ρ t v → DerivesEager ρ (.caseBit s t f) v
  | caseOne {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .bit} {t f : Tm Γ c} {v : Val c} :
      DerivesEager ρ s .one → DerivesEager ρ f v → DerivesEager ρ (.caseBit s t f) v

/-- Observations under the eager `let`. -/
def ObsEager {a : Ty} (e : Tm [] a) (v : Val a) : Prop := Total v ∧ DerivesEager .nil e v

/-- **N1.** Under an eager `let`, E3 (`let x := failed; zero`) has no observation. -/
theorem eager_e3_no_obs (v : Val .bit) : ¬ ObsEager Examples.e3 v := by
  rintro ⟨ht, h⟩
  cases h with
  | bot => exact ht.ne_bot rfl
  | let_ hu h₁ _ => cases h₁; exact hu.ne_bot rfl

/-- N1 is a real disagreement: the source semantics observes `zero` for E3 (by E3), the eager
variant observes nothing. -/
theorem eager_disagrees_on_e3 :
    Obs Examples.e3 .zero ∧ ¬ ObsEager Examples.e3 .zero :=
  ⟨(Examples.e3_obs .zero).mpr rfl, eager_e3_no_obs .zero⟩

/-! ## N2: substitution (run-time choice) -/

/-- `Derives` on closed terms with `let` read as substitution: each use of the bound variable
re-evaluates the bound expression. -/
inductive DerivesSubst : {a : Ty} → Tm [] a → Val a → Prop where
  | bot {a : Ty} {e : Tm [] a} : DerivesSubst e .bot
  | let_ {a b : Ty} {e₁ : Tm [] a} {e₂ : Tm [a] b} {v : Val b} :
      DerivesSubst (e₂.subst0 e₁) v → DerivesSubst (.let_ e₁ e₂) v
  | choiceL {a : Ty} {e₁ e₂ : Tm [] a} {v : Val a} :
      DerivesSubst e₁ v → DerivesSubst (.choice e₁ e₂) v
  | choiceR {a : Ty} {e₁ e₂ : Tm [] a} {v : Val a} :
      DerivesSubst e₂ v → DerivesSubst (.choice e₁ e₂) v
  | zero : DerivesSubst .zero .zero
  | one : DerivesSubst .one .one
  | pair {a b : Ty} {e₁ : Tm [] a} {e₂ : Tm [] b} {v₁ : Val a} {v₂ : Val b} :
      DerivesSubst e₁ v₁ → DerivesSubst e₂ v₂ → DerivesSubst (.pair e₁ e₂) (.pair v₁ v₂)
  | fst {a b : Ty} {e : Tm [] (.pair a b)} {v : Val a} :
      DerivesSubst e (.pair v .bot) → DerivesSubst (.fst e) v
  | snd {a b : Ty} {e : Tm [] (.pair a b)} {v : Val b} :
      DerivesSubst e (.pair .bot v) → DerivesSubst (.snd e) v
  | caseZero {c : Ty} {s : Tm [] .bit} {t f : Tm [] c} {v : Val c} :
      DerivesSubst s .zero → DerivesSubst t v → DerivesSubst (.caseBit s t f) v
  | caseOne {c : Ty} {s : Tm [] .bit} {t f : Tm [] c} {v : Val c} :
      DerivesSubst s .one → DerivesSubst f v → DerivesSubst (.caseBit s t f) v

/-- Observations under substitution. -/
def ObsSubst {a : Ty} (e : Tm [] a) (v : Val a) : Prop := Total v ∧ DerivesSubst e v

/-- E1's body after substitution is E2: the substitution duplicates the choice. -/
theorem e1_subst_body : Tm.subst0 (.pair Examples.v0 Examples.v0) Tm.coin = Examples.e2 := rfl

/-- **N2.** Under substitution, E1 (`let x := coin; (x, x)`) admits `(0, 1)`. -/
theorem subst_e1_admits_01 : ObsSubst Examples.e1 (.pair .zero .one) :=
  ⟨.pair .zero .one, .let_ (.pair (.choiceL .zero) (.choiceR .one))⟩

/-- N2 is a real disagreement: the source semantics excludes `(0, 1)` for E1 (by E1). -/
theorem subst_disagrees_on_e1 :
    ¬ Obs Examples.e1 (.pair .zero .one) ∧ ObsSubst Examples.e1 (.pair .zero .one) := by
  refine ⟨fun h => ?_, subst_e1_admits_01⟩
  rcases (Examples.e1_obs _).mp h with h | h <;> cases h

/-- N2 on the bit-valued form: substitution admits `one` for E1b, which the source semantics
excludes (E1b). This is the mutant step S2 should reject on generated code. -/
theorem subst_disagrees_on_e1b :
    ¬ Obs Examples.e1b .one ∧ ObsSubst Examples.e1b .one := by
  refine ⟨fun h => ?_, ⟨.one, .let_ ?_⟩⟩
  · cases (Examples.e1b_obs _).mp h
  · exact .caseZero (.choiceL .zero) (.caseOne (.choiceR .one) .one)

end Cleap.Source
