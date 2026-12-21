import Cleap.Source.Unknowns
theorem CleapLibraryModule.Cleap.Source.Checked.source : True := trivial

/-!
# The checked conditional in the source (step N3, D35)

doc/REPORT-N3.md. A checked conditional `if h : b ≤ a then subP a b h else failed` is the
source former `checked monus a b` (`Cleap.Source.Tm.checked`): its rule (`Derives.checked`)
reads both variables at once and derives the result when both are total numbers and the
condition holds. The rule fixes no order between the variables. Which argument the runtime
makes known first is operational (D35): the bridge (`Cleap.Bridge.CheckedPaired`) pairs two
programs that differ only in that order with the same source term.

* `afbfT := let a := free; let b := failed; checked monus a b` has no observation
  (`afbf_obs`): `b` has no total value, whatever `a` is.
* `twoMinusOneT := let a := 2; let b := 1; checked monus a b` observes exactly `1`.
-/

namespace Cleap.Source

namespace Checked

/-- `let a := free; let b := failed; checked monus a b`. -/
def afbfT : Tm [] .nat := .let_ .free (.let_ .failed (.checked .monus (.there .here) .here))

/-- `let a := 2; let b := 1; checked monus a b`. -/
def twoMinusOneT : Tm [] .nat :=
  .let_ (.succ (.succ .nzero)) (.let_ (.succ .nzero) (.checked .monus (.there .here) .here))

/-- **`afbf_obs`.** No observation: the condition reads `b`, which has no total value. -/
theorem afbf_obs (v : Val .nat) : ¬ Obs afbfT v := by
  rintro ⟨ht, h⟩
  obtain ⟨_, -, h⟩ := Derives.let_iff.mp h
  obtain ⟨u, hu, h⟩ := Derives.let_iff.mp h
  have e : u = .bot := Derives.failed_iff.mp hu
  subst e
  rcases Derives.checked_iff.mp h with rfl | ⟨_, _, _, _, hy, _⟩
  · exact ht.ne_bot rfl
  · exact Option.noConfusion hy

theorem num_ofNat : ∀ k : Nat, (Val.ofNat k).num? = some k
  | 0 => rfl
  | k + 1 => by show Option.map (· + 1) _ = _; rw [num_ofNat k]; rfl

/-- A numeral term derives only approximations of its numeral, so a number it derives is that
numeral. -/
theorem num_of_quote {Γ : Ctx} {ρ : Env Γ} {u : Val .nat} {k m : Nat}
    (h : Derives ρ ((Val.ofNat k).quote : Tm Γ .nat) u) (hm : u.num? = some m) : m = k := by
  have h' := Val.num?_le hm (Derives.quote_iff.mp h)
  rw [num_ofNat] at h'
  exact (Option.some.inj h').symm

/-- **`twoMinusOne_obs`.** Exactly `1`. -/
theorem twoMinusOne_obs (v : Val .nat) : Obs twoMinusOneT v ↔ v = Val.ofNat 1 := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨ua, ha, h⟩ := Derives.let_iff.mp h
    obtain ⟨ub, hb, h⟩ := Derives.let_iff.mp h
    rcases Derives.checked_iff.mp h with rfl | ⟨m, n, k, hx, hy, he, hv⟩
    · exact absurd rfl ht.ne_bot
    · have em : m = 2 := num_of_quote (k := 2) ha hx
      have en : n = 1 := num_of_quote (k := 1) hb hy
      subst em; subst en
      have ek : k = 1 := (Option.some.inj he).symm
      subst ek
      exact ht.le_eq hv
  · rintro rfl
    exact ⟨Total.ofNat 1,
      .let_ (u := Val.ofNat 2) (Derives.quote_iff (u := Val.ofNat 2) |>.mpr (Le.refl _))
      (.let_ (u := Val.ofNat 1) (Derives.quote_iff (u := Val.ofNat 1) |>.mpr (Le.refl _))
        (.checked rfl rfl rfl (Le.refl _)))⟩

end Checked

end Cleap.Source
