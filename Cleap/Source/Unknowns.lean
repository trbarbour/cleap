import Cleap.Source.Witnesses
theorem CleapLibraryModule.Cleap.Source.Unknowns.source : True := trivial

/-!
# Unknowns, equality and guards in the source layer alone (step S3, U1–U8)

doc/TASK-S3.md, S3.1 and S3.2; decisions G5–G7. Each theorem states the exact set of
observations of one closed expression, as an `iff`, so both inclusions are proved.

| Id | Expression | Observations |
| --- | --- | --- |
| U1 | `let x := free; (x =:= zero) &> x` | exactly `zero` |
| U2 | `let x := free; (x, x)` at `bit` | the diagonal |
| U3 | `(free, free)` at `bit` | all four pairs |
| U4 | `let x := free; let y := free; (x =:= succ y) &> x` | exactly the successors |
| U5 | `let x := free; (x =:= succ x) &> x` | none |
| U6 | `let x := free; let y := free; (x =:= succ y) &> ((x =:= zero) &> x)` | none |
| U7 | `let x := free; zero` | exactly `zero` |
| U8 | `let x := failed; let y := free; (y =:= zero) &> y` | exactly `zero` |

U4 is `positive` of step R1 and U5 is `cyclic`; U6 is the source side of TASK-C1b's
regression. The proofs use only the inversion equations of `Semantics.lean`.
-/

namespace Cleap.Source

namespace Unknowns

open Tm
open Examples (v0)

/-- `#1`, the second innermost variable. -/
abbrev v1 {Γ : Ctx} {a b : Ty} : Tm (b :: a :: Γ) a := .var (.there .here)

/-- U1: `let x := free; (x =:= zero) &> x`. -/
def u1 : Tm [] .nat := .let_ .free (.guard (.eq v0 .nzero) v0)
/-- U2: `let x := free; (x, x)`. -/
def u2 : Tm [] (.pair .bit .bit) := .let_ .free (.pair v0 v0)
/-- U3: `(free, free)`. -/
def u3 : Tm [] (.pair .bit .bit) := .pair .free .free
/-- U4: `let x := free; let y := free; (x =:= succ y) &> x` (`positive`). -/
def u4 : Tm [] .nat := .let_ .free (.let_ .free (.guard (.eq v1 (.succ v0)) v1))
/-- U5: `let x := free; (x =:= succ x) &> x` (`cyclic`). -/
def u5 : Tm [] .nat := .let_ .free (.guard (.eq v0 (.succ v0)) v0)
/-- U6: `let x := free; let y := free; (x =:= succ y) &> ((x =:= zero) &> x)`. -/
def u6 : Tm [] .nat :=
  .let_ .free (.let_ .free (.guard (.eq v1 (.succ v0)) (.guard (.eq v1 .nzero) v1)))
/-- U7: `let x := free; zero`. -/
def u7 : Tm [] .nat := .let_ (.free : Tm [] .nat) .nzero
/-- U8: `let x := failed; let y := free; (y =:= zero) &> y`. -/
def u8 : Tm [] .nat :=
  .let_ (.failed : Tm [] .nat) (.let_ .free (.guard (.eq v0 .nzero) v0))

/-! ## Lemmas -/

/-- A total value read from the innermost variable is that variable's value. -/
theorem v0_total {Γ : Ctx} {a : Ty} {ρ : Env Γ} {u w : Val a} (ht : Total w)
    (h : Derives (.cons u ρ) v0 w) : w = u :=
  ht.le_eq (Derives.var_iff.mp h)

theorem v1_total {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {u : Val a} {u' : Val b} {w : Val a}
    (ht : Total w) (h : Derives (.cons u' (.cons u ρ)) v1 w) : w = u :=
  ht.le_eq (Derives.var_iff.mp h)

/-- A variable derives its own value. -/
theorem var_self {Γ : Ctx} {a : Ty} {ρ : Env Γ} (x : Var Γ a) : Derives ρ (.var x) (ρ.get x) :=
  .var (Le.refl _)

/-- A guard derives a total value only through its rule. -/
theorem guard_total {Γ : Ctx} {a : Ty} {ρ : Env Γ} {c : Tm Γ .bit} {e : Tm Γ a} {v : Val a}
    (ht : Total v) (h : Derives ρ (.guard c e) v) : Derives ρ c .one ∧ Derives ρ e v := by
  rcases Derives.guard_iff.mp h with rfl | h
  · exact absurd rfl ht.ne_bot
  · exact h

/-- A total value of `nzero` is `nzero`. -/
theorem nzero_total {Γ : Ctx} {ρ : Env Γ} {w : Val .nat} (ht : Total w)
    (h : Derives ρ (.nzero : Tm Γ .nat) w) : w = .nzero :=
  ht.le_eq (Derives.nzero_iff.mp h)

/-- A total value of `succ e` is the successor of a total value of `e`. -/
theorem succ_total {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {w : Val .nat} (ht : Total w)
    (h : Derives ρ (.succ e) w) : ∃ w', w = .succ w' ∧ Total w' ∧ Derives ρ e w' := by
  rcases Derives.succ_iff.mp h with rfl | ⟨w', rfl, h'⟩
  · exact absurd rfl ht.ne_bot
  · exact ⟨w', rfl, Total.succ_iff.mp ht, h'⟩

/-! ## U1–U8 -/

/-- **U1.** `let x := free; (x =:= zero) &> x` observes exactly `zero`. -/
theorem u1_obs (v : Val .nat) : Obs u1 v ↔ v = .nzero := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, -, hb⟩ := Derives.let_iff.mp h
    obtain ⟨hc, hx⟩ := guard_total ht hb
    obtain ⟨w, tw, hw₁, hw₂⟩ := Derives.eq_one_iff.mp hc
    have h₁ : w = u := v0_total tw hw₁
    have h₂ : w = .nzero := nzero_total tw hw₂
    rw [v0_total ht hx, ← h₁, h₂]
  · rintro rfl
    exact ⟨.nzero, .let_ (u := .nzero) .free
      (.guard (.eq .nzero (var_self _) .nzero) (var_self _))⟩

/-- **U2.** `let x := free; (x, x)` observes exactly the diagonal: two uses of one unknown
see one value. -/
theorem u2_obs (v : Val (.pair .bit .bit)) :
    Obs u2 v ↔ v = .pair .zero .zero ∨ v = .pair .one .one := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, -, hb⟩ := Derives.let_iff.mp h
    rcases Derives.pair_iff.mp hb with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
    · cases ht
    · obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
      have e₁ := v0_total t₁ h₁
      have e₂ := v0_total t₂ h₂
      subst e₁; subst e₂
      rcases Total.bit_iff.mp t₁ with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨.pair .zero .zero, .let_ (u := .zero) .free (.pair (var_self _) (var_self _))⟩
    · exact ⟨.pair .one .one, .let_ (u := .one) .free (.pair (var_self _) (var_self _))⟩

/-- **U3.** `(free, free)` observes all four pairs: two unknowns are independent. -/
theorem u3_obs (v : Val (.pair .bit .bit)) :
    Obs u3 v ↔ v = .pair .zero .zero ∨ v = .pair .zero .one ∨ v = .pair .one .zero ∨
      v = .pair .one .one := by
  constructor
  · rintro ⟨ht, h⟩
    rcases Derives.pair_iff.mp h with rfl | ⟨v₁, v₂, rfl, -, -⟩
    · cases ht
    · obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
      rcases Total.bit_iff.mp t₁ with rfl | rfl <;> rcases Total.bit_iff.mp t₂ with rfl | rfl <;>
        simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨.pair (by constructor) (by constructor), .pair .free .free⟩

/-- **U4.** `let x := free; let y := free; (x =:= succ y) &> x` observes exactly the
successors (of total numbers). -/
theorem u4_obs (v : Val .nat) : Obs u4 v ↔ ∃ w, Total w ∧ v = .succ w := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨ux, -, h⟩ := Derives.let_iff.mp h
    obtain ⟨uy, -, hb⟩ := Derives.let_iff.mp h
    obtain ⟨hc, hx⟩ := guard_total ht hb
    obtain ⟨w, tw, hw₁, hw₂⟩ := Derives.eq_one_iff.mp hc
    obtain ⟨w', rfl, tw', -⟩ := succ_total tw hw₂
    have e₁ := v1_total tw hw₁
    have e₂ := v1_total ht hx
    exact ⟨w', tw', e₂.trans e₁.symm⟩
  · rintro ⟨w, tw, rfl⟩
    exact ⟨.succ tw, .let_ (u := .succ w) .free (.let_ (u := w) .free
      (.guard (.eq (.succ tw) (var_self _) (.succ (var_self _))) (var_self _)))⟩

/-- **U5.** `let x := free; (x =:= succ x) &> x` has no observation: no total number is its
own successor (the occurs check of the target). -/
theorem u5_obs (v : Val .nat) : ¬ Obs u5 v := by
  rintro ⟨ht, h⟩
  obtain ⟨u, -, hb⟩ := Derives.let_iff.mp h
  obtain ⟨hc, -⟩ := guard_total ht hb
  obtain ⟨w, tw, hw₁, hw₂⟩ := Derives.eq_one_iff.mp hc
  obtain ⟨w', rfl, tw', hw'⟩ := succ_total tw hw₂
  have e₁ : Val.succ w' = u := v0_total tw hw₁
  have e₂ : w' = u := v0_total tw' hw'
  exact Val.succ_ne_self w' (e₁.trans e₂.symm)

/-- **U6.** `let x := free; let y := free; (x =:= succ y) &> ((x =:= zero) &> x)` has no
observation: `x` is a successor and zero. -/
theorem u6_obs (v : Val .nat) : ¬ Obs u6 v := by
  rintro ⟨ht, h⟩
  obtain ⟨ux, -, h⟩ := Derives.let_iff.mp h
  obtain ⟨uy, -, hb⟩ := Derives.let_iff.mp h
  obtain ⟨hc, hb⟩ := guard_total ht hb
  obtain ⟨hc', -⟩ := guard_total ht hb
  obtain ⟨w, tw, hw₁, hw₂⟩ := Derives.eq_one_iff.mp hc
  obtain ⟨w', rfl, -, -⟩ := succ_total tw hw₂
  obtain ⟨z, tz, hz₁, hz₂⟩ := Derives.eq_one_iff.mp hc'
  have e₁ := v1_total tw hw₁
  have e₂ := v1_total tz hz₁
  have e₃ := nzero_total tz hz₂
  have : Val.succ w' = .nzero := e₁.trans (e₂.symm.trans e₃)
  cases this

/-- **U7.** `let x := free; zero` observes exactly `zero`: an unused unknown neither fails nor
multiplies (observations are a set). -/
theorem u7_obs (v : Val .nat) : Obs u7 v ↔ v = .nzero := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨_, _, hb⟩ := Derives.let_iff.mp h
    exact nzero_total ht hb
  · rintro rfl
    exact ⟨.nzero, .let_ .bot .nzero⟩

/-- **U8.** `let x := failed; let y := free; (y =:= zero) &> y` observes exactly `zero`: an
undemanded failure next to an unknown is harmless. -/
theorem u8_obs (v : Val .nat) : Obs u8 v ↔ v = .nzero := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨_, _, h⟩ := Derives.let_iff.mp h
    obtain ⟨u, -, hb⟩ := Derives.let_iff.mp h
    obtain ⟨hc, hy⟩ := guard_total ht hb
    obtain ⟨w, tw, hw₁, hw₂⟩ := Derives.eq_one_iff.mp hc
    rw [v0_total ht hy, ← v0_total tw hw₁, nzero_total tw hw₂]
  · rintro rfl
    exact ⟨.nzero, .let_ .bot (.let_ (u := .nzero) .free
      (.guard (.eq .nzero (var_self _) .nzero) (var_self _)))⟩

end Unknowns

end Cleap.Source
