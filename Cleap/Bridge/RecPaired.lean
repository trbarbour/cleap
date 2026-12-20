import Cleap.Bridge.OpenPaired
import Cleap.Tests.SumTo
import Cleap.Source.Recursion
import Cleap.Meta.Audit
open Cleap.Std (N)

/-!
# Cleap.Bridge.RecPaired: `sumTo` paired with its recursive source (step N3)

doc/REPORT-N3.md; doc/REPORT-S3.md §5. The target query `sumTo k` (step R1) calls the
recursive `@[logic] def add`; its source term `Recursion.sumToT` calls the source recursor
(`Tm.add`). The reader does not read calls (`source%` is unchanged in N3), so the source term is
written by hand and the theorems register as `paired`, not `source`.

* **`sumTo_paired`.** For every target `k`, `SourceLevelRaw (sumToT (encN k)) Faithful.enc
  (sumTo.R k).run`: the source observations at `enc b` are exactly the answers `b`. Neither
  side mentions fuel: the source by `sumTo_obs`, the target by `SumTo.answers_iff`.
* **`sumTo_sound`, `sumTo_complete`.** The two directions, stated against the runs. Only
  completeness names a fuel bound, the addition's demand `m₀ v = v + 1` (`SumTo.sem_sumTo`).
* **`sumTwo_paired`.** Step 3i's milestone query `sumTwo` with `sumToT 2`, registered as
  `paired` (a hand-written term is not `source% sumTwo`).
* **M5.** The source mutant `sumToM` (addition without the successor) observes `1` at `k = 0`,
  which `sumTo 0` does not answer: no pairing holds (`m5`).
-/

namespace Cleap.Bridge

namespace RecPaired

open Cleap.Tests
open Cleap.Source (Obs Val Total)
open Cleap.Source.Recursion (sumToT sumToM sumTo_obs)

/-- The source value of a Peano number is the numeral of its reference number. -/
theorem encN_eq : ∀ k : N, encN k = Val.ofNat (N.L.toVal k)
  | .zero => rfl
  | .succ k => congrArg Val.succ (encN_eq k)

/-- The arithmetic of the two sides: the source's `a + b = k` over numerals is the target's
`addS b w = k` over Peano numbers. -/
theorem obs_iff_add (k b : N) :
    (∃ a c, a + c = N.L.toVal k ∧ encN b = Val.ofNat a) ↔ ∃ w, Correspondence.addS b w = k := by
  constructor
  · rintro ⟨a, c, hk, hb⟩
    rw [encN_eq] at hb
    have ha := Cleap.Source.Val.ofNat_injective hb
    subst ha
    refine ⟨N.L.ofVal c, ?_⟩
    rw [← N.L.ofVal_toVal b, Correspondence.addS_ofVal, hk, N.L.ofVal_toVal]
  · rintro ⟨w, hw⟩
    exact ⟨N.L.toVal b, N.L.toVal w, SumTo.toVal_add hw, encN_eq b⟩

/-- **`sumTo_paired`.** For every target `k`, the recursive source term pairs with the
generated refining program, with no fuel on either side. -/
theorem sumTo_paired (k : N) :
    SourceLevelRaw (sumToT (encN k)) Faithful.enc (SumTo.sumTo.R k).run := by
  intro b
  show Obs (sumToT (encN k)) (encN b) ↔ _
  rw [SumTo.answers_iff, encN_eq k, sumTo_obs]
  exact obs_iff_add k b

/-- **Soundness.** Every answer of `sumTo k` is a source observation. -/
theorem sumTo_sound {k v : N} (h : KicsLean.answersRaw (SumTo.sumTo.R k).run v) :
    Obs (sumToT (encN k)) (encN v) :=
  (sumTo_paired k v).mpr h

/-- **Completeness, with the fuel bound.** Every source observation `encN v` of `sumTo k` is
the target's value at every fuel `m ≥ m₀ v`, under one coherent valuation. -/
theorem sumTo_complete {k v : N} (h : Obs (sumToT (encN k)) (encN v)) :
    ∃ σ, KicsLean.Coherent σ ∧ ∀ m, SumTo.m₀ v ≤ m →
      KicsLean.Semantics.sem σ (SumTo.sumTo.L m KicsLean.Supply.root (N.L.embed k)) = .value v := by
  rw [encN_eq k, sumTo_obs] at h
  obtain ⟨w, hw⟩ := (obs_iff_add k v).mp h
  exact ⟨SumTo.σS v w, SumTo.σS_coherent v w, fun _ hm => SumTo.sem_sumTo hw hm⟩

/-- **`sumTwo_paired`.** The milestone query `sumTwo` with `sumToT 2`. -/
@[logic_capability Cleap.Tests.Milestone.sumTwo paired]
theorem sumTwo_paired :
    SourceLevelRaw (sumToT (Val.ofNat 2)) Faithful.enc Milestone.sumTwo.R.run := by
  intro b
  show Obs (sumToT (Val.ofNat 2)) (encN b) ↔ _
  rw [SumTo.t1_searchFree, sumTo_obs]
  exact obs_iff_add (n 2) b

/-! ## M5 -/

/-- `sumTo 0` does not answer `1`. -/
theorem sumTo_zero_not_one : ¬ KicsLean.answersRaw (SumTo.sumTo.R N.zero).run (N.succ N.zero) := by
  intro h
  exact Cleap.Source.Recursion.sumTo_not_obs_one (sumTo_sound h)

/-- **M5.** The mutant source term observes `1` at `k = 0`, and `sumTo 0` does not answer
`1`, so the mutant does not pair with `sumTo`'s program. -/
theorem m5 : Obs (sumToM (encN N.zero)) (encN (N.succ N.zero)) ∧
    ¬ KicsLean.answersRaw (SumTo.sumTo.R N.zero).run (N.succ N.zero) ∧
    ¬ SourceLevelRaw (sumToM (encN N.zero)) Faithful.enc (SumTo.sumTo.R N.zero).run :=
  ⟨Cleap.Source.Recursion.sumToM_obs_one, sumTo_zero_not_one,
    fun h => sumTo_zero_not_one ((h (N.succ N.zero)).mp Cleap.Source.Recursion.sumToM_obs_one)⟩

/-! ## Pins -/

/-- info: 'Cleap.Bridge.RecPaired.sumTo_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumTo_paired

/-- info: 'Cleap.Bridge.RecPaired.sumTo_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumTo_complete

/-- info: 'Cleap.Bridge.RecPaired.sumTwo_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumTwo_paired

/-- info: 'Cleap.Bridge.RecPaired.m5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m5

end RecPaired

end Cleap.Bridge
