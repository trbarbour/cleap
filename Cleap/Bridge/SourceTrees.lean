import Cleap.Source.Witnesses
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.SourceTrees: source terms that step S2 adds (doc/TASK-S2.md, P1, P4)

Two queries of step S2 are not among S1's examples, because a `match` on a pair is read as a
`let` of the scrutinee followed by projections (TASK-S2, V7): a `match` evaluates its scrutinee
once. Their observations are proved here from S1's inversion equations alone. This module
imports only `CleapSource`, so it says nothing about generated code.

* `e1p`: `let x := coin; let p := (x, x); same (fst p) (snd p)`, E1b through a pair;
* `e5m`: `let p := (zero, failed); fst p`, E5 read as a pair match.
-/

namespace Cleap.Bridge.SourceTrees

open Cleap.Source Cleap.Source.Examples

/-- E1p: `let x := coin; let p := (x, x); same (fst p) (snd p)`. -/
def e1p : Tm [] .bit :=
  .let_ .coin (.let_ (.pair v0 v0) (same (.fst v0) (.snd v0)))

/-- E5 as a pair match: `let p := (zero, failed); fst p`. -/
def e5m : Tm [] .bit := .let_ (.pair .zero (.failed : Tm [] .bit)) (.fst v0)

/-- A projection of a bound pair derives a non-bottom `c` only from a pair value. -/
private theorem fst_v0 {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {p : Val (.pair a b)} {c : Val a}
    (h : Derives (.cons p ρ) (.fst v0) c) (hc : c ≠ .bot) :
    ∃ w₁ w₂, p = .pair w₁ w₂ ∧ c ⊑ w₁ := by
  rcases Derives.fst_iff.mp h with h | h
  · exact absurd h hc
  · have hle : Val.pair c .bot ⊑ p := Derives.var_iff.mp h
    cases p with
    | bot => cases hle
    | pair w₁ w₂ => cases hle with | pair h₁ _ => exact ⟨w₁, w₂, rfl, h₁⟩

private theorem snd_v0 {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {p : Val (.pair a b)} {c : Val b}
    (h : Derives (.cons p ρ) (.snd v0) c) (hc : c ≠ .bot) :
    ∃ w₁ w₂, p = .pair w₁ w₂ ∧ c ⊑ w₂ := by
  rcases Derives.snd_iff.mp h with h | h
  · exact absurd h hc
  · have hle : Val.pair .bot c ⊑ p := Derives.var_iff.mp h
    cases p with
    | bot => cases hle
    | pair w₁ w₂ => cases hle with | pair _ h₂ => exact ⟨w₁, w₂, rfl, h₂⟩

/-- Two total bits below one value are equal. -/
private theorem bits_eq {c d u : Val .bit} (hc : Total c) (hd : Total d) (h₁ : c ⊑ u)
    (h₂ : d ⊑ u) : c = d := by
  rw [hc.le_eq h₁, hd.le_eq h₂]

/-- **E1p.** Sharing survives a pair: the only observation is `zero`. -/
theorem e1p_obs (v : Val .bit) : Obs e1p v ↔ v = .zero := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, _, h⟩ := Derives.let_iff.mp h
    obtain ⟨p, hp, hb⟩ := Derives.let_iff.mp h
    -- `p` is a pair of approximations of `u`
    have hpu : ∀ w₁ w₂, p = .pair w₁ w₂ → w₁ ⊑ u ∧ w₂ ⊑ u := by
      intro w₁ w₂ hpe
      subst hpe
      rcases Derives.pair_iff.mp hp with h | ⟨v₁, v₂, he, h₁, h₂⟩
      · cases h
      · cases he; exact ⟨Derives.var_iff.mp h₁, Derives.var_iff.mp h₂⟩
    -- the outer case sees `c` in the first field, the inner one `d` in the second
    have key : ∀ (c d : Val .bit), Total c → Total d → Derives (.cons p (.cons u .nil)) (.fst v0) c →
        Derives (.cons p (.cons u .nil)) (.snd v0) d → c = d := by
      intro c d tc td hc hd
      obtain ⟨w₁, w₂, rfl, hc'⟩ := fst_v0 hc tc.ne_bot
      obtain ⟨w₁', w₂', he, hd'⟩ := snd_v0 hd td.ne_bot
      cases he
      obtain ⟨h₁, h₂⟩ := hpu _ _ rfl
      exact bits_eq tc td (hc'.trans h₁) (hd'.trans h₂)
    rcases Derives.caseBit_iff.mp hb with rfl | ⟨hs, hi⟩ | ⟨hs, hi⟩
    · cases ht
    · rcases Derives.caseBit_iff.mp hi with rfl | ⟨_, hz⟩ | ⟨h1, _⟩
      · cases ht
      · exact ht.le_eq (Derives.zero_iff.mp hz)
      · cases key _ _ .zero .one hs h1
    · rcases Derives.caseBit_iff.mp hi with rfl | ⟨h0, _⟩ | ⟨_, hz⟩
      · cases ht
      · cases key _ _ .one .zero hs h0
      · exact ht.le_eq (Derives.zero_iff.mp hz)
  · rintro rfl
    refine ⟨.zero, .let_ (u := .zero) (.choiceL .zero) (.let_ (u := .pair .zero .zero)
      (.pair (.var (Le.refl _)) (.var (Le.refl _))) ?_)⟩
    exact .caseZero (.fst (.var (.pair (Le.refl _) .bot)))
      (.caseZero (.snd (.var (.pair .bot (Le.refl _)))) .zero)

/-- **E5 as a pair match.** `let p := (zero, failed); fst p` observes exactly `zero`. -/
theorem e5m_obs (v : Val .bit) : Obs e5m v ↔ v = .zero := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨p, hp, hb⟩ := Derives.let_iff.mp h
    obtain ⟨w₁, w₂, rfl, hv⟩ := fst_v0 hb ht.ne_bot
    rcases Derives.pair_iff.mp hp with h | ⟨v₁, v₂, he, h₁, _⟩
    · cases h
    · cases he
      exact ht.le_eq (hv.trans (Derives.zero_iff.mp h₁))
  · rintro rfl
    exact ⟨.zero, .let_ (u := .pair .zero .bot) (.pair .zero .bot)
      (.fst (.var (.pair (Le.refl _) .bot)))⟩

end Cleap.Bridge.SourceTrees
