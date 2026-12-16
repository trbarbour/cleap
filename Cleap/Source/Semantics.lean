import Cleap.Source.Value

/-!
# The source judgement (step S1, decisions S1d and S1e)

`Derives ρ e v`: under the environment `ρ`, which gives each variable *one* approximate value,
the expression `e` can produce `v` by a finite derivation. The rules follow call-time choice
with let-rewriting (CRWL style):

* every expression derives `⊥` (`bot`);
* a variable derives everything below its one value (`var`);
* `let` chooses *one* approximation `u` of its bound expression, possibly `⊥`, and the body
  sees that same `u` at every use (`let_`) — this is what makes two uses of one binding
  different from two evaluations of one expression;
* a choice takes a value from either arm (`choiceL`, `choiceR`);
* `failed` has no rule of its own, so it derives only `⊥`;
* constructors derive themselves; pairs derive their fields independently;
* a projection demands only the field it returns (the other field may be `⊥`);
* a case demands only the constructor it inspects.

Choices recorded in `doc/reports/REPORT-S1.md`: the choice rules carry no "non-bottom" side
condition (S1d says the arm's observation is non-bottom); since `bot` already derives `⊥`
for every expression, the side condition removes duplicate derivations but no derivable
judgement, and leaving it out shortens every proof by one case.
-/

namespace Cleap.Source

/-- Environments: one approximate value per variable of the context. -/
inductive Env : Ctx → Type where
  | nil : Env []
  | cons {Γ : Ctx} {a : Ty} : Val a → Env Γ → Env (a :: Γ)

/-- The value of a variable. -/
def Env.get : {Γ : Ctx} → {a : Ty} → Env Γ → Var Γ a → Val a
  | _, _, .cons v _, .here => v
  | _, _, .cons _ ρ, .there x => ρ.get x

/-- `Derives ρ e v` (S1d). -/
inductive Derives : {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Val a → Prop where
  | bot {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : Derives ρ e .bot
  | var {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ a} {v : Val a} :
      v ⊑ ρ.get x → Derives ρ (.var x) v
  | let_ {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm (a :: Γ) b} {u : Val a}
      {v : Val b} :
      Derives ρ e₁ u → Derives (.cons u ρ) e₂ v → Derives ρ (.let_ e₁ e₂) v
  | choiceL {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {v : Val a} :
      Derives ρ e₁ v → Derives ρ (.choice e₁ e₂) v
  | choiceR {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {v : Val a} :
      Derives ρ e₂ v → Derives ρ (.choice e₁ e₂) v
  | zero {Γ : Ctx} {ρ : Env Γ} : Derives ρ .zero .zero
  | one {Γ : Ctx} {ρ : Env Γ} : Derives ρ .one .one
  | pair {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {v₁ : Val a}
      {v₂ : Val b} :
      Derives ρ e₁ v₁ → Derives ρ e₂ v₂ → Derives ρ (.pair e₁ e₂) (.pair v₁ v₂)
  | fst {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ (.pair a b)} {v : Val a} :
      Derives ρ e (.pair v .bot) → Derives ρ (.fst e) v
  | snd {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e : Tm Γ (.pair a b)} {v : Val b} :
      Derives ρ e (.pair .bot v) → Derives ρ (.snd e) v
  | caseZero {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .bit} {t f : Tm Γ c} {v : Val c} :
      Derives ρ s .zero → Derives ρ t v → Derives ρ (.caseBit s t f) v
  | caseOne {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .bit} {t f : Tm Γ c} {v : Val c} :
      Derives ρ s .one → Derives ρ f v → Derives ρ (.caseBit s t f) v

/-- Observations of a closed expression (S1e): total values derivable in the empty
environment. There is no fuel and no timeout in this layer, so neither can be an observation. -/
def Obs {a : Ty} (e : Tm [] a) (v : Val a) : Prop := Total v ∧ Derives .nil e v

/-! ## R3: monotonicity -/

/-- **R3.** If `e` derives `v`, it derives everything below `v`. -/
theorem Derives.mono {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}
    (h : Derives ρ e v) : ∀ {v' : Val a}, v' ⊑ v → Derives ρ e v' := by
  induction h with
  | bot => intro v' hle; rw [Le.bot_iff.mp hle]; exact .bot
  | var hx => intro v' hle; exact .var (hle.trans hx)
  | let_ _ _ _ ih₂ => intro v' hle; exact .let_ ‹_› (ih₂ hle)
  | choiceL _ ih => intro v' hle; exact .choiceL (ih hle)
  | choiceR _ ih => intro v' hle; exact .choiceR (ih hle)
  | zero =>
    intro v' hle
    rcases Le.zero_iff.mp hle with rfl | rfl
    · exact .bot
    · exact .zero
  | one =>
    intro v' hle
    rcases Le.one_iff.mp hle with rfl | rfl
    · exact .bot
    · exact .one
  | pair _ _ ih₁ ih₂ =>
    intro v' hle
    rcases Le.pair_iff.mp hle with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
    · exact .bot
    · exact .pair (ih₁ h₁) (ih₂ h₂)
  | fst _ ih => intro v' hle; exact .fst (ih (.pair hle .bot))
  | snd _ ih => intro v' hle; exact .snd (ih (.pair .bot hle))
  | caseZero hs _ _ ih => intro v' hle; exact .caseZero hs (ih hle)
  | caseOne hs _ _ ih => intro v' hle; exact .caseOne hs (ih hle)

/-! ## Inversion: one equation per term former

These characterise `Derives` on each former. They are what the examples and the renaming
theorem are proved with, so no proof below inspects a derivation tree directly. -/

namespace Derives

variable {Γ : Ctx} {ρ : Env Γ}

theorem var_iff {a : Ty} {x : Var Γ a} {v : Val a} : Derives ρ (.var x) v ↔ v ⊑ ρ.get x :=
  ⟨fun h => by cases h with | bot => exact .bot | var h => exact h, .var⟩

theorem let_iff {a b : Ty} {e₁ : Tm Γ a} {e₂ : Tm (a :: Γ) b} {v : Val b} :
    Derives ρ (.let_ e₁ e₂) v ↔ ∃ u, Derives ρ e₁ u ∧ Derives (.cons u ρ) e₂ v := by
  constructor
  · intro h
    cases h with
    | bot => exact ⟨.bot, .bot, .bot⟩
    | let_ h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨u, h₁, h₂⟩
    exact .let_ h₁ h₂

theorem choice_iff {a : Ty} {e₁ e₂ : Tm Γ a} {v : Val a} :
    Derives ρ (.choice e₁ e₂) v ↔ Derives ρ e₁ v ∨ Derives ρ e₂ v := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl .bot
    | choiceL h => exact .inl h
    | choiceR h => exact .inr h
  · rintro (h | h)
    · exact .choiceL h
    · exact .choiceR h

theorem failed_iff {a : Ty} {v : Val a} : Derives ρ (.failed : Tm Γ a) v ↔ v = .bot :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .bot⟩

theorem zero_iff {v : Val .bit} : Derives ρ (.zero : Tm Γ .bit) v ↔ v ⊑ .zero := by
  constructor
  · intro h; cases h <;> constructor
  · intro h; rcases Le.zero_iff.mp h with rfl | rfl
    · exact .bot
    · exact .zero

theorem one_iff {v : Val .bit} : Derives ρ (.one : Tm Γ .bit) v ↔ v ⊑ .one := by
  constructor
  · intro h; cases h <;> constructor
  · intro h; rcases Le.one_iff.mp h with rfl | rfl
    · exact .bot
    · exact .one

theorem coin_iff {v : Val .bit} : Derives ρ (.coin : Tm Γ .bit) v ↔ v ⊑ .zero ∨ v ⊑ .one := by
  rw [Tm.coin, choice_iff, zero_iff, one_iff]

theorem pair_iff {a b : Ty} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {v : Val (.pair a b)} :
    Derives ρ (.pair e₁ e₂) v ↔
      v = .bot ∨ ∃ v₁ v₂, v = .pair v₁ v₂ ∧ Derives ρ e₁ v₁ ∧ Derives ρ e₂ v₂ := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | pair h₁ h₂ => exact .inr ⟨_, _, rfl, h₁, h₂⟩
  · rintro (rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩)
    · exact .bot
    · exact .pair h₁ h₂

/-- On a pair value, the pair former is exactly field-wise. -/
theorem pair_pair_iff {a b : Ty} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {v₁ : Val a} {v₂ : Val b} :
    Derives ρ (.pair e₁ e₂) (.pair v₁ v₂) ↔ Derives ρ e₁ v₁ ∧ Derives ρ e₂ v₂ := by
  rw [pair_iff]
  constructor
  · rintro (h | ⟨w₁, w₂, h, h₁, h₂⟩)
    · cases h
    · cases h; exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩; exact .inr ⟨_, _, rfl, h₁, h₂⟩

theorem fst_iff {a b : Ty} {e : Tm Γ (.pair a b)} {v : Val a} :
    Derives ρ (.fst e) v ↔ v = .bot ∨ Derives ρ e (.pair v .bot) := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | fst h => exact .inr h
  · rintro (rfl | h)
    · exact .bot
    · exact .fst h

theorem snd_iff {a b : Ty} {e : Tm Γ (.pair a b)} {v : Val b} :
    Derives ρ (.snd e) v ↔ v = .bot ∨ Derives ρ e (.pair .bot v) := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | snd h => exact .inr h
  · rintro (rfl | h)
    · exact .bot
    · exact .snd h

theorem caseBit_iff {c : Ty} {s : Tm Γ .bit} {t f : Tm Γ c} {v : Val c} :
    Derives ρ (.caseBit s t f) v ↔
      v = .bot ∨ (Derives ρ s .zero ∧ Derives ρ t v) ∨ (Derives ρ s .one ∧ Derives ρ f v) := by
  constructor
  · intro h
    cases h with
    | bot => exact .inl rfl
    | caseZero hs ht => exact .inr (.inl ⟨hs, ht⟩)
    | caseOne hs hf => exact .inr (.inr ⟨hs, hf⟩)
  · rintro (rfl | ⟨hs, ht⟩ | ⟨hs, hf⟩)
    · exact .bot
    · exact .caseZero hs ht
    · exact .caseOne hs hf

end Derives

end Cleap.Source
