import Cleap.Source.Semantics

/-!
# The seven distinguishing examples (step S1, E1–E7)

Each theorem states the exact set of observations (S1e) of one closed expression, as an
`iff`, so both inclusions are proved. Together they tell two uses of one binding (E1, E6)
from two evaluations of one expression (E2), and show that `let` demands nothing (E3, E5)
but that a demanded failure fails (E4), and that shadowing cannot capture (E7).

`coin` (`zero <|> one`) is written afresh at each occurrence. Variables are de Bruijn indices:
`#0` (`Var.here`) is the innermost binding.
-/

namespace Cleap.Source

namespace Examples

open Tm

/-- `#0`, the innermost variable. -/
abbrev v0 {Γ : Ctx} {a : Ty} : Tm (a :: Γ) a := .var .here

/-- E1: `let x := coin; (x, x)`. -/
def e1 : Tm [] (.pair .bit .bit) := .let_ coin (.pair v0 v0)
/-- E2: `(coin, coin)`. -/
def e2 : Tm [] (.pair .bit .bit) := .pair coin coin
/-- E3: `let x := failed; zero`. -/
def e3 : Tm [] .bit := .let_ (.failed : Tm [] .bit) .zero
/-- E4: `let x := failed; x`. -/
def e4 : Tm [] .bit := .let_ (.failed : Tm [] .bit) v0
/-- E5: `fst (zero, failed)`. -/
def e5 : Tm [] .bit := .fst (.pair .zero (.failed : Tm [] .bit))
/-- E6: `let p := (coin, failed); (fst p, fst p)`. -/
def e6 : Tm [] (.pair .bit .bit) :=
  .let_ (.pair coin (.failed : Tm [] .bit)) (.pair (.fst v0) (.fst v0))
/-- E7: `let x := coin; let x := one; x` — the inner `x` is `#0`, the binding of `one`. -/
def e7 : Tm [] .bit := .let_ coin (.let_ .one v0)

/-- A total value below a constructor's value is that value. -/
private theorem total_le {a : Ty} {v w : Val a} (ht : Total v) (h : v ⊑ w) : v = w :=
  ht.le_eq h

/-- The total `bit` values derivable from `coin`, in any environment. -/
private theorem coin_total {Γ : Ctx} {ρ : Env Γ} {v : Val .bit} (ht : Total v) :
    Derives ρ (.coin : Tm Γ .bit) v ↔ v = .zero ∨ v = .one := by
  rw [Derives.coin_iff]
  constructor
  · rintro (h | h)
    · exact .inl (total_le ht h)
    · exact .inr (total_le ht h)
  · rintro (rfl | rfl)
    · exact .inl (.refl _)
    · exact .inr (.refl _)

/-- **E1.** `let x := coin; (x, x)` observes exactly `(0, 0)` and `(1, 1)`. -/
theorem e1_obs (v : Val (.pair .bit .bit)) :
    Obs e1 v ↔ v = .pair .zero .zero ∨ v = .pair .one .one := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
    rcases Derives.pair_iff.mp hb with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
    · cases ht
    · obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
      have e₁ : v₁ = u := total_le t₁ (Derives.var_iff.mp h₁)
      have e₂ : v₂ = u := total_le t₂ (Derives.var_iff.mp h₂)
      subst e₁; subst e₂
      rcases (coin_total t₁).mp hu with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨.pair .zero .zero, .let_ (.choiceL .zero) (.pair (.var (.refl _)) (.var (.refl _)))⟩
    · exact ⟨.pair .one .one, .let_ (.choiceR .one) (.pair (.var (.refl _)) (.var (.refl _)))⟩

/-- **E2.** `(coin, coin)` observes all four pairs. -/
theorem e2_obs (v : Val (.pair .bit .bit)) :
    Obs e2 v ↔ ∃ b₁ b₂ : Val .bit, (b₁ = .zero ∨ b₁ = .one) ∧ (b₂ = .zero ∨ b₂ = .one) ∧
      v = .pair b₁ b₂ := by
  constructor
  · rintro ⟨ht, h⟩
    rcases Derives.pair_iff.mp h with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
    · cases ht
    · obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
      exact ⟨v₁, v₂, (coin_total t₁).mp h₁, (coin_total t₂).mp h₂, rfl⟩
  · rintro ⟨b₁, b₂, hb₁, hb₂, rfl⟩
    have t₁ : Total b₁ := Total.bit_iff.mpr hb₁
    have t₂ : Total b₂ := Total.bit_iff.mpr hb₂
    exact ⟨.pair t₁ t₂, .pair ((coin_total t₁).mpr hb₁) ((coin_total t₂).mpr hb₂)⟩

/-- E2 written out: the four pairs, including the off-diagonal ones E1 excludes. -/
theorem e2_obs_four (v : Val (.pair .bit .bit)) :
    Obs e2 v ↔ v = .pair .zero .zero ∨ v = .pair .zero .one ∨ v = .pair .one .zero ∨
      v = .pair .one .one := by
  rw [e2_obs]
  constructor
  · rintro ⟨b₁, b₂, hb₁ | hb₁, hb₂ | hb₂, rfl⟩ <;> subst hb₁ <;> subst hb₂ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, _, .inl rfl, .inl rfl, rfl⟩
    · exact ⟨_, _, .inl rfl, .inr rfl, rfl⟩
    · exact ⟨_, _, .inr rfl, .inl rfl, rfl⟩
    · exact ⟨_, _, .inr rfl, .inr rfl, rfl⟩

/-- **E3.** `let x := failed; zero` observes exactly `zero`: an undemanded failure is
harmless. -/
theorem e3_obs (v : Val .bit) : Obs e3 v ↔ v = .zero := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨_, _, hb⟩ := Derives.let_iff.mp h
    exact total_le ht (Derives.zero_iff.mp hb)
  · rintro rfl
    exact ⟨.zero, .let_ .bot .zero⟩

/-- **E4.** `let x := failed; x` has no observation: a demanded failure fails. -/
theorem e4_obs (v : Val .bit) : ¬ Obs e4 v := by
  rintro ⟨ht, h⟩
  obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
  have hu : u = .bot := Derives.failed_iff.mp hu
  subst hu
  exact ht.ne_bot (Le.bot_iff.mp (Derives.var_iff.mp hb))

/-- **E5.** `fst (zero, failed)` observes exactly `zero`: a projection demands only its
field. -/
theorem e5_obs (v : Val .bit) : Obs e5 v ↔ v = .zero := by
  constructor
  · rintro ⟨ht, h⟩
    rcases Derives.fst_iff.mp h with rfl | h
    · cases ht
    · exact total_le ht (Derives.zero_iff.mp (Derives.pair_pair_iff.mp h).1)
  · rintro rfl
    exact ⟨.zero, .fst (.pair .zero .bot)⟩

/-- **E6.** `let p := (coin, failed); (fst p, fst p)` observes exactly the diagonal: the two
projections read one shared approximation of the pair. -/
theorem e6_obs (v : Val (.pair .bit .bit)) :
    Obs e6 v ↔ v = .pair .zero .zero ∨ v = .pair .one .one := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
    rcases Derives.pair_iff.mp hb with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
    · cases ht
    · obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
      -- Each projection reads the pair through the one value `u` of `p`.
      have r₁ := Derives.fst_iff.mp h₁
      have r₂ := Derives.fst_iff.mp h₂
      rcases r₁ with rfl | r₁
      · cases t₁
      rcases r₂ with rfl | r₂
      · cases t₂
      have l₁ := Derives.var_iff.mp r₁
      have l₂ := Derives.var_iff.mp r₂
      -- `u` is `⊥` or a pair whose first field approximates `coin`.
      rcases Derives.pair_iff.mp hu with rfl | ⟨c, w, rfl, hc, _⟩
      · cases l₁
      · obtain ⟨_, _, he₁, l₁c, _⟩ := Le.pair_iff.mp l₁ |>.resolve_left nofun
        obtain ⟨_, _, he₂, l₂c, _⟩ := Le.pair_iff.mp l₂ |>.resolve_left nofun
        cases he₁; cases he₂
        have q₁ : v₁ = c := total_le t₁ l₁c
        have q₂ : v₂ = c := total_le t₂ l₂c
        subst q₁; subst q₂
        rcases (coin_total t₁).mp hc with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨.pair .zero .zero,
        .let_ (.pair (.choiceL .zero) .bot)
          (.pair (.fst (.var (.refl _))) (.fst (.var (.refl _))))⟩
    · exact ⟨.pair .one .one,
        .let_ (.pair (.choiceR .one) .bot)
          (.pair (.fst (.var (.refl _))) (.fst (.var (.refl _))))⟩

/-- **E7.** `let x := coin; let x := one; x` observes exactly `one`: the inner binding
shadows the outer one, and nothing captures. -/
theorem e7_obs (v : Val .bit) : Obs e7 v ↔ v = .one := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨_, _, hb⟩ := Derives.let_iff.mp h
    obtain ⟨w, hw, hx⟩ := Derives.let_iff.mp hb
    have l : v ⊑ w := Derives.var_iff.mp hx
    have q : v = w := total_le ht l
    subst q
    exact total_le ht (Derives.one_iff.mp hw)
  · rintro rfl
    exact ⟨.one, .let_ .bot (.let_ .one (.var (.refl _)))⟩

/-! ## Bit-valued forms of E1 and E2 (beyond the brief, for step S2)

Step 3i connects only Peano- and two-constant-shaped types to the runtime, not pairs, so a
paired source/target theorem for E1 and E2 (step S2) is easiest at type `bit`. `same a b`
tests two bits for equality by case analysis; it inspects each argument once. -/

/-- `same a b`: `zero` if the bits are equal, `one` otherwise. -/
def same {Γ : Ctx} (a b : Tm Γ .bit) : Tm Γ .bit :=
  .caseBit a (.caseBit b .zero .one) (.caseBit b .one .zero)

/-- E1b: `let x := coin; same x x`. -/
def e1b : Tm [] .bit := .let_ coin (same v0 v0)
/-- E2b: `same coin coin`. -/
def e2b : Tm [] .bit := same coin coin

/-- **E1b.** Two uses of one binding are always equal: the only observation is `zero`. -/
theorem e1b_obs (v : Val .bit) : Obs e1b v ↔ v = .zero := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
    rcases Derives.caseBit_iff.mp hb with rfl | ⟨hs, hi⟩ | ⟨hs, hi⟩
    · cases ht
    · -- the outer use saw `zero`, so `u` is `zero`; the inner use must see `zero` too
      have hu0 : Val.zero ⊑ u := Derives.var_iff.mp hs
      rcases Derives.caseBit_iff.mp hi with rfl | ⟨_, hz⟩ | ⟨h1, _⟩
      · cases ht
      · exact total_le ht (Derives.zero_iff.mp hz)
      · have hu1 : Val.one ⊑ u := Derives.var_iff.mp h1
        rw [← Total.zero.le_eq hu0] at hu1; cases hu1
    · have hu1 : Val.one ⊑ u := Derives.var_iff.mp hs
      rcases Derives.caseBit_iff.mp hi with rfl | ⟨h0, _⟩ | ⟨_, hz⟩
      · cases ht
      · have hu0 : Val.zero ⊑ u := Derives.var_iff.mp h0
        rw [← Total.one.le_eq hu1] at hu0; cases hu0
      · exact total_le ht (Derives.zero_iff.mp hz)
  · rintro rfl
    exact ⟨.zero, .let_ (.choiceL .zero)
      (.caseZero (.var (.refl _)) (.caseZero (.var (.refl _)) .zero))⟩

/-- **E2b.** Two evaluations of one expression may differ: both `zero` and `one` are
observed. -/
theorem e2b_obs (v : Val .bit) : Obs e2b v ↔ v = .zero ∨ v = .one := by
  constructor
  · rintro ⟨ht, _⟩
    exact Total.bit_iff.mp ht
  · rintro (rfl | rfl)
    · exact ⟨.zero, .caseZero (.choiceL .zero) (.caseZero (.choiceL .zero) .zero)⟩
    · exact ⟨.one, .caseZero (.choiceL .zero) (.caseOne (.choiceR .one) .one)⟩

end Examples

end Cleap.Source
