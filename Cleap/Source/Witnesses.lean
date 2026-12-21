import Cleap.Source.Semantics
theorem CleapLibraryModule.Cleap.Source.Witnesses.source : True := trivial

/-!
# Cleap.Source.Witnesses: the terms of the source semantics the library states facts against

Step E5.3 (doc/TASK-E5.md J8). Moved, names unchanged, from step S1's distinguishing examples
(`Cleap.Source.Examples`, now an example): the innermost variable `v0`, the bit test `same`, and two
of the examples with their observation sets, which library modules restate or prove against:

* E1, `let x := coin; (x, x)`: a shared choice (`e1_obs`; `Cleap.Bridge.PairSource`);
* E5, `fst (zero, failed)`: a projection demands only its field (`e5_obs`; `Cleap.Source.PairObs`).

`v0` is used by `Cleap.Source.PairObs`, `Cleap.Source.Unknowns` and `Cleap.Bridge.SourceTrees`;
`same` by `Cleap.Bridge.SourceTrees`. The declarations keep the namespace `Cleap.Source.Examples`:
renaming namespaces to match modules is a later step.
-/

namespace Cleap.Source

namespace Examples

open Tm

/-- `#0`, the innermost variable. -/
abbrev v0 {Γ : Ctx} {a : Ty} : Tm (a :: Γ) a := .var .here

/-- E1: `let x := coin; (x, x)`. -/
def e1 : Tm [] (.pair .bit .bit) := .let_ coin (.pair v0 v0)
/-- E5: `fst (zero, failed)`. -/
def e5 : Tm [] .bit := .fst (.pair .zero (.failed : Tm [] .bit))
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

/-- `same a b`: `zero` if the bits are equal, `one` otherwise. -/
def same {Γ : Ctx} (a b : Tm Γ .bit) : Tm Γ .bit :=
  .caseBit a (.caseBit b .zero .one) (.caseBit b .one .zero)

end Examples

end Cleap.Source
