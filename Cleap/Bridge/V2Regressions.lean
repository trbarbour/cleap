import Cleap.Bridge.AtomPaired
import Cleap.Tests.Constraints
import Cleap.Source.Recursion
open Cleap.Std (N)

/-!
# Cleap.Bridge.V2Regressions: three regressions pinned before step V2 (V2.0)

doc/TASK-V2.md, V2.0. Each test states what the source observes and what the generated program
answers, so that the per-former rules of V2.1 to V2.4 are checked against fixed behaviour.

* **T1, zero coefficient.** `let x : N := failed; atom!(0 * x = 0) &> zero` has no answer at
  source or target: the atom reads its operand even with coefficient 0 (the lifter keeps the
  term `(x, 0)`; the source's `linVal` needs a number). With `x` free it answers 0, `x`
  unconstrained.
* **T2, mixed histories.** Recursion on `one ? two` whose step returns the successor of the
  predecessor plus the recursive result: `g 1 = 1`, `g 2 = 3`. Pairing a predecessor of one
  branch with the recursive result of the other gives 2, which neither side answers.
* **T3, call-time choice.** The scrutinee bound once and used twice, `let s := one ? two;
  s + g s`: exactly 2 and 5 (a mixed use would give 3 or 4).
-/

namespace Cleap.Bridge.V2Regressions

set_option synthInstance.maxSize 512

open Cleap.Tests Cleap.Tests.AtomSurface
open Cleap.Std (val)
open KicsLean (num)

/-! ## T1: zero coefficient -/

@[logic] def zeroF : N := let x : N := failed; atom!(0 * x = 0) &> N.zero
@[logic] def zeroFree : N := let x : N := free; atom!(0 * x = 0) &> N.zero

/-- **T1, target.** `zeroF` has no candidate; the round is exhaustive. -/
theorem zeroF_row : run (zeroF.L 3 .root).toRef = ([], true, [], 1) := by decide +kernel

/-- **T1, target.** `zeroFree` posts the atom with the zero term kept, witnessed at `x = 0`. -/
theorem zeroFree_row : run (zeroFree.L 3 .root).toRef =
    ([([(.prog [1], ⟨[(.prog [0], 0)], 0, .eq⟩)], [0])], true, [], 2) := by decide +kernel

/-- **T1, target.** Under every valuation of `x` below 3 `zeroFree` gives 0, and `zeroF`
gives nothing. -/
theorem zero_sems : sems (zeroFree.L 3 .root).toRef 3 = [(0, 0), (0, 1), (0, 2)] ∧
    sems (zeroF.L 3 .root).toRef 3 = [] := by decide +kernel

open Cleap.Source

/-- **T1, source.** `zeroF` observes nothing: the atom needs a number for `x`. -/
theorem zeroF_no_obs (v : Val .nat) : ¬ Obs (source% zeroF) v := by
  rintro ⟨ht, h⟩
  obtain ⟨u, hu, h⟩ := Derives.let_iff.mp h
  obtain rfl := Derives.failed_iff.mp hu
  obtain ⟨hc, -⟩ := Unknowns.guard_total ht h
  obtain ⟨s, hs, -⟩ := Derives.atom_one_iff.mp hc
  cases hs

/-- **T1, source.** `zeroFree` observes exactly 0. -/
theorem zeroFree_obs (v : Val .nat) : Obs (source% zeroFree) v ↔ v = Val.ofNat 0 := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, -, h⟩ := Derives.let_iff.mp h
    obtain ⟨-, h⟩ := Unknowns.guard_total ht h
    exact ht.le_eq (Derives.nzero_iff.mp h) |>.trans rfl
  · rintro rfl
    exact ⟨Total.ofNat 0, .let_ (u := Val.ofNat 0) .free
      (.guard (Derives.atom_one_iff.mpr ⟨0, rfl, rfl⟩) (Derives.nzero_iff.mpr (Le.refl _)))⟩

/-! ## T2, T3: recursion on a choice -/

@[logic] def mixG : N → N
  | .zero => .zero
  | .succ p => .succ (Cleap.Std.add p (mixG p))

/-- T2's target: `g (one ? two)`. -/
@[logic] def mixQ : N := mixG (N.succ N.zero <|> N.succ (N.succ N.zero))

/-- T3's target: `let s := one ? two; s + g s`. -/
@[logic] def mixLet : N :=
  let s : N := N.succ N.zero <|> N.succ (N.succ N.zero)
  Cleap.Std.add s (mixG s)

/-- **T2, target.** Exactly 1 and 3. -/
theorem mixQ_answers :
    answersAre (mixQ.L 40 []) [N.succ .zero, N.succ (N.succ (N.succ .zero))] = true := by
  decide +kernel

/-- **T3, target.** Exactly 2 and 5. -/
theorem mixLet_answers : answersAre (mixLet.L 40 [])
    [N.succ (N.succ .zero), N.succ (N.succ (N.succ (N.succ (N.succ .zero))))] = true := by
  decide +kernel

open Cleap.Source.Examples (v0)
open Cleap.Source.Unknowns (v1 v0_total v1_total var_self succ_total)
open Cleap.Source.Recursion (add_total add_derives)

/-- The step: the successor of the predecessor plus the recursive result (`add` recurses on the
predecessor, as the target's `Cleap.Std.add p (mixG p)` does). -/
abbrev stepT {Γ : Ctx} : Tm (.nat :: .nat :: Γ) .nat := .succ (Tm.add v1 v0)

/-- What the recursion computes: `g 0 = 0`, `g (k+1) = (g k + k) + 1`. -/
def g : Nat → Nat
  | 0 => 0
  | k + 1 => (g k + k) + 1

/-- A total result of the recursion is `g k` at the numeral `k`. -/
theorem iter_total {Γ : Ctx} {ρ : Env Γ} {n v : Val .nat} (h : Iter ρ .nzero stepT n v) (ht : Total v) :
    ∃ k, n = Val.ofNat k ∧ v = Val.ofNat (g k) := by
  induction h with
  | bot => exact absurd rfl ht.ne_bot
  | zero hz =>
    have := ht.le_eq (Derives.nzero_iff.mp hz)
    exact ⟨0, rfl, this⟩
  | succ _ hf ih =>
    obtain ⟨w', rfl, tw', hw'⟩ := succ_total ht hf
    obtain ⟨a, b, ha, hb, rfl⟩ := add_total hw' tw'
    have eu := v1_total (Total.ofNat a) ha
    have er := v0_total (Total.ofNat b) hb
    subst er; subst eu
    obtain ⟨k, hk, hg⟩ := ih (Total.ofNat _)
    obtain rfl := Val.ofNat_injective hk
    obtain rfl := Val.ofNat_injective hg
    exact ⟨a + 1, rfl, rfl⟩

/-- The recursion computes `g`. -/
theorem iter_of {Γ : Ctx} {ρ : Env Γ} : ∀ k, Iter ρ .nzero stepT (Val.ofNat k) (Val.ofNat (g k))
  | 0 => .zero (Derives.nzero_iff.mpr (Le.refl _))
  | k + 1 => .succ (iter_of k) (.succ (add_derives (a := k) (b := g k) (var_self _) (var_self _)))

/-- T2's source: recursion on a choice of two numerals. -/
def mixT : Tm [] .nat :=
  .recNat (.choice (Val.ofNat 1).quote (Val.ofNat 2).quote) .nzero stepT

/-- **T2, source.** Exactly 1 and 3. -/
theorem mix_obs (v : Val .nat) : Obs mixT v ↔ v = Val.ofNat 1 ∨ v = Val.ofNat 3 := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨n, hs, hi⟩ := Derives.recNat_iff.mp h
    obtain ⟨k, rfl, rfl⟩ := iter_total hi ht
    rcases Derives.choice_iff.mp hs with h1 | h2
    · have := (Total.ofNat k).le_eq (Derives.quote_iff.mp h1)
      obtain rfl := Val.ofNat_injective this
      exact .inl rfl
    · have := (Total.ofNat k).le_eq (Derives.quote_iff.mp h2)
      obtain rfl := Val.ofNat_injective this
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Total.ofNat 1, Derives.recNat_iff.mpr
        ⟨Val.ofNat 1, .choiceL (Derives.quote_iff.mpr (Le.refl _)), iter_of 1⟩⟩
    · exact ⟨Total.ofNat 3, Derives.recNat_iff.mpr
        ⟨Val.ofNat 2, .choiceR (Derives.quote_iff.mpr (Le.refl _)), iter_of 2⟩⟩

/-- **T2.** The mixed value 2 (predecessor of one branch, recursive result of the other) is not
observed. -/
theorem mix_unmixed : ¬ Obs mixT (Val.ofNat 2) := fun h => by
  rcases (mix_obs _).mp h with h | h <;> cases h

/-- T3's source: the scrutinee bound once and used twice, `let s := 1 ? 2; rec s + s`. -/
def mixLetT : Tm [] .nat :=
  .let_ (.choice (Val.ofNat 1).quote (Val.ofNat 2).quote) (Tm.add v0 (.recNat v0 .nzero stepT))

/-- **T3, source.** Exactly 2 and 5. -/
theorem mixLet_obs (v : Val .nat) : Obs mixLetT v ↔ v = Val.ofNat 2 ∨ v = Val.ofNat 5 := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hs, h⟩ := Derives.let_iff.mp h
    obtain ⟨a, b, ha, hb, rfl⟩ := add_total h ht
    have eu := v0_total (Total.ofNat a) ha
    subst eu
    obtain ⟨n, hn, hi⟩ := Derives.recNat_iff.mp hb
    obtain ⟨k, rfl, hk⟩ := iter_total hi (Total.ofNat b)
    have en := v0_total (Total.ofNat k) hn
    obtain rfl := Val.ofNat_injective en
    obtain rfl := Val.ofNat_injective hk
    rcases Derives.choice_iff.mp hs with h1 | h2
    · obtain rfl := Val.ofNat_injective ((Total.ofNat k).le_eq (Derives.quote_iff.mp h1))
      exact .inl rfl
    · obtain rfl := Val.ofNat_injective ((Total.ofNat k).le_eq (Derives.quote_iff.mp h2))
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Total.ofNat 2, .let_ (.choiceL (Derives.quote_iff.mpr (Le.refl _)))
        (add_derives (a := 1) (b := g 1) (var_self _)
          (Derives.recNat_iff.mpr ⟨_, var_self _, iter_of 1⟩))⟩
    · exact ⟨Total.ofNat 5, .let_ (.choiceR (Derives.quote_iff.mpr (Le.refl _)))
        (add_derives (a := 2) (b := g 2) (var_self _)
          (Derives.recNat_iff.mpr ⟨_, var_self _, iter_of 2⟩))⟩


/-! ## Axioms -/

/-- info: 'Cleap.Bridge.V2Regressions.zeroF_no_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms zeroF_no_obs
/-- info: 'Cleap.Bridge.V2Regressions.zeroFree_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms zeroFree_obs
/-- info: 'Cleap.Bridge.V2Regressions.mix_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms mix_obs
/-- info: 'Cleap.Bridge.V2Regressions.mix_unmixed' depends on axioms: [propext] -/
#guard_msgs in #print axioms mix_unmixed
/-- info: 'Cleap.Bridge.V2Regressions.mixLet_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms mixLet_obs
/-- info: 'Cleap.Bridge.V2Regressions.zero_sems' does not depend on any axioms -/
#guard_msgs in #print axioms zero_sems
/-- info: 'Cleap.Bridge.V2Regressions.mixQ_answers' does not depend on any axioms -/
#guard_msgs in #print axioms mixQ_answers
/-- info: 'Cleap.Bridge.V2Regressions.mixLet_answers' does not depend on any axioms -/
#guard_msgs in #print axioms mixLet_answers

end Cleap.Bridge.V2Regressions
