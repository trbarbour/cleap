import Cleap.Source.Unknowns
theorem CleapLibraryModule.Cleap.Source.Recursion.source : True := trivial

/-!
# Structural recursion in the source (step N3, source function clauses)

doc/REPORT-S3.md §5, items 1–3; Fable's N3 design (doc/REPORT-N3.md). The source layer gets one
recursion former, the recursor `recNat s z f` (`Cleap.Source.Tm.recNat`): `z` on zero, and on a
successor `f` with the predecessor bound as `#1` and the recursive result as `#0`. Its rules
(`Derives.recZero`, `Derives.recSucc`) recurse on the *value* of `s`, quoted back as a numeral
(`Val.quote`), so a derivation is finite and `Obs` needs no fuel.

* `Tm.add e₁ e₂ := recNat e₁ e₂ (succ #0)`, addition by recursion on `e₁`, and its exact
  meaning on total values (`add_total`, `add_derives`).
* `sumToT u := let x := free; let y := free; (add x y =:= u) &> x`, the source term of the
  target query `sumTo` (step R1), and its exact observations `sumTo_obs`, with no fuel:
  the `x` of the solutions of `x + y = k`.
* The mutant M5, `addM`, whose step drops the successor, and `sumToM` (its source query): at
  `k = 0` it observes `1`, which `sumTo` excludes (`sumToM_obs_one`).

The rest of the pairing is in `Cleap.Bridge.RecPaired`.
-/

namespace Cleap.Source

open Tm

/-- `add e₁ e₂` by structural recursion on `e₁`: zero gives `e₂`, a successor the successor of
the recursive result. -/
def Tm.add {Γ : Ctx} (e₁ e₂ : Tm Γ .nat) : Tm Γ .nat := .recNat e₁ e₂ (.succ (.var .here))

/-- M5: the step forgets the successor, so `addM e₁ e₂` is `e₂` on every total `e₁`. -/
def Tm.addM {Γ : Ctx} (e₁ e₂ : Tm Γ .nat) : Tm Γ .nat := .recNat e₁ e₂ (.var .here)

theorem Val.ofNat_injective : ∀ {m n : Nat}, Val.ofNat m = Val.ofNat n → m = n
  | 0, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg (· + 1) (Val.ofNat_injective (Val.succ.inj h))
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h

/-- A total number is a numeral. -/
theorem Total.exists_ofNat {w : Val .nat} (h : Total w) : ∃ n, w = Val.ofNat n := by
  induction w using Val.nat_ind with
  | bot => exact absurd rfl h.ne_bot
  | nzero => exact ⟨0, rfl⟩
  | succ u ih =>
    obtain ⟨n, rfl⟩ := ih (Total.succ_iff.mp h)
    exact ⟨n + 1, rfl⟩

namespace Recursion

open Examples (v0)
open Unknowns (v1 v0_total v1_total var_self guard_total succ_total)

/-! ## Addition -/

/-- The recursor of `add` with a total result: the recursion argument is the numeral `a`, the
base derives the numeral `b`, and the result is `b + a`. -/
theorem iter_add_total {Γ : Ctx} {ρ : Env Γ} {e₂ : Tm Γ .nat} {n v : Val .nat}
    (h : Iter ρ e₂ (.succ (.var .here)) n v) (ht : Total v) :
    ∃ a b, n = Val.ofNat a ∧ Derives ρ e₂ (Val.ofNat b) ∧ v = Val.ofNat (b + a) := by
  induction h with
  | bot => exact absurd rfl ht.ne_bot
  | zero hz =>
    obtain ⟨b, rfl⟩ := ht.exists_ofNat
    exact ⟨0, b, rfl, hz, rfl⟩
  | succ _ hf ih =>
    obtain ⟨w', rfl, tw', hw'⟩ := succ_total ht hf
    have e := v0_total tw' hw'
    subst e
    obtain ⟨a, b, rfl, hb, rfl⟩ := ih tw'
    exact ⟨a + 1, b, rfl, hb, rfl⟩

/-- The recursor of `add` at numerals. -/
theorem iter_add_of {Γ : Ctx} {ρ : Env Γ} {e₂ : Tm Γ .nat} {b : Nat}
    (hb : Derives ρ e₂ (Val.ofNat b)) :
    ∀ a, Iter ρ e₂ (.succ (.var .here)) (Val.ofNat a) (Val.ofNat (b + a))
  | 0 => .zero hb
  | a + 1 => .succ (iter_add_of hb a) (.succ (var_self _))

/-- **Addition, soundness.** A total value of `add e₁ e₂` is `b + a` for numerals `a` of `e₁`
and `b` of `e₂`. -/
theorem add_total {Γ : Ctx} {ρ : Env Γ} {e₁ e₂ : Tm Γ .nat} {v : Val .nat}
    (h : Derives ρ (Tm.add e₁ e₂) v) (ht : Total v) :
    ∃ a b, Derives ρ e₁ (Val.ofNat a) ∧ Derives ρ e₂ (Val.ofNat b) ∧ v = Val.ofNat (b + a) := by
  obtain ⟨n, hn, hi⟩ := Derives.recNat_iff.mp h
  obtain ⟨a, b, rfl, hb, rfl⟩ := iter_add_total hi ht
  exact ⟨a, b, hn, hb, rfl⟩

/-- **Addition, completeness.** -/
theorem add_derives {Γ : Ctx} {ρ : Env Γ} {e₁ e₂ : Tm Γ .nat} {a b : Nat}
    (h₁ : Derives ρ e₁ (Val.ofNat a)) (h₂ : Derives ρ e₂ (Val.ofNat b)) :
    Derives ρ (Tm.add e₁ e₂) (Val.ofNat (b + a)) :=
  Derives.recNat_iff.mpr ⟨_, h₁, iter_add_of h₂ a⟩

/-! ## `sumTo` in the source -/

/-- The source term of `sumTo`: `let x := free; let y := free; (add x y =:= u) &> x`, the target
`u` quoted as a numeral. -/
def sumToT (u : Val .nat) : Tm [] .nat :=
  .let_ .free (.let_ .free (.guard (.eq (Tm.add v1 v0) u.quote) v1))

/-- **`sumTo_obs`.** For every target `k`, `sumToT k` observes exactly the `x` of the solutions
of `x + y = k`. No fuel: the recursor recurses on the value of `x`. -/
theorem sumTo_obs (k : Nat) (v : Val .nat) :
    Obs (sumToT (Val.ofNat k)) v ↔ ∃ a b, a + b = k ∧ v = Val.ofNat a := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨ux, -, h⟩ := Derives.let_iff.mp h
    obtain ⟨uy, -, hb⟩ := Derives.let_iff.mp h
    obtain ⟨hc, hx⟩ := guard_total ht hb
    obtain ⟨w, tw, hw₁, hw₂⟩ := Derives.eq_one_iff.mp hc
    have ek : w = Val.ofNat k := tw.le_eq (Derives.quote_iff.mp hw₂)
    obtain ⟨a, b, ha, -, rfl⟩ := add_total hw₁ tw
    have e₁ := v1_total (Total.ofNat a) ha
    have e₂ := v1_total ht hx
    exact ⟨a, b, (Nat.add_comm a b).trans (Val.ofNat_injective ek), e₂.trans e₁.symm⟩
  · rintro ⟨a, b, rfl, rfl⟩
    refine ⟨Total.ofNat a, .let_ (u := Val.ofNat a) .free (.let_ (u := Val.ofNat b) .free
      (.guard (.eq (w := Val.ofNat (a + b)) (Total.ofNat _) ?_
        (Derives.quote_iff.mpr (Le.refl _))) (var_self _)))⟩
    rw [Nat.add_comm a b]
    exact add_derives (var_self _) (var_self _)

/-! ## M5: the step without the successor -/

/-- The source query of the mutant: `sumTo` with `addM`. -/
def sumToM (u : Val .nat) : Tm [] .nat :=
  .let_ .free (.let_ .free (.guard (.eq (Tm.addM v1 v0) u.quote) v1))

/-- **M5.** At `k = 0` the mutant observes `1` (`x := 1`, `y := 0`: `addM 1 0 = 0`). -/
theorem sumToM_obs_one : Obs (sumToM (Val.ofNat 0)) (Val.ofNat 1) := by
  have hr : Derives (.cons (Val.ofNat 0) (.cons (Val.ofNat 1) .nil))
      (Tm.addM v1 v0 : Tm [.nat, .nat] .nat) (Val.ofNat 0) :=
    Derives.recNat_iff.mpr ⟨Val.ofNat 1, var_self _, .succ (.zero (var_self _)) (var_self _)⟩
  exact ⟨Total.ofNat 1, .let_ (u := Val.ofNat 1) .free (.let_ (u := Val.ofNat 0) .free
    (.guard (.eq (Total.ofNat 0) hr (Derives.quote_iff.mpr (Le.refl _))) (var_self _)))⟩

/-- `sumTo` at `k = 0` does not observe `1`. -/
theorem sumTo_not_obs_one : ¬ Obs (sumToT (Val.ofNat 0)) (Val.ofNat 1) := by
  rw [sumTo_obs]
  rintro ⟨a, b, h, e⟩
  have e' := Val.ofNat_injective e
  subst e'
  exact Nat.noConfusion (Nat.succ_add 0 b ▸ h : Nat.succ (0 + b) = 0)

end Recursion

end Cleap.Source
