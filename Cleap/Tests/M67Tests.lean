import Cleap.Bridge.M67Miss
import Cleap.Bridge.M12Client

/-!
# Cleap.Tests.M67Tests: evidence that a table's rules failed, and evidence that must not pass (step M67)

doc/TASK-LEAN-AFTER-726.md M67; doc/reports/REPORT-M67.md. The evidence is written out here. `scripts/m67` finds it for other requests.
-/

open Cleap.Source (Ctx Ty Tm Val Env Derives Total)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.ValRule (libXV libXVChecker)
open Cleap.Bridge.M67Miss

namespace Cleap.Tests.M67Tests

/-! ## Two terms -/

/-- `let x free; 2x = 1 &> x`: no result, by cases and not by a sum. -/
def half : Tm [] .nat := .let_ .free (.guard (.atom .eq [(2, .here)] (-1)) (.var .here))

/-- `let x, y, z free; 2z = 2y + 2x + 1 &> z`: no result, and neither rule sees it. -/
def odd : Tm [] .nat :=
  .let_ .free (.let_ .free (.let_ .free (.guard (.atom .eq [(2, .here), (-2, .there .here), (-2, .there (.there .here))] (-1)) (.var .here))))

/-- `let x free; 1 ≤ x &> x`: any number from 1 is a result. -/
def some_ : Tm [] .nat := .let_ .free (.guard (.atom .le [(-1, .here)] 1) (.var .here))

/-- `let x free; 1 ≤ x &> x ≤ 0 &> x`: no result, by a sum. -/
def none_ : Tm [] .nat := .let_ .free (.guard (.atom .le [(-1, .here)] 1) (.guard (.atom .le [(1, .here)] 0) (.var .here)))

def rules : Table libXV.Root := ⟨[.inl .freeN, .inr .guardsClash], by decide⟩

abbrev fails (e : Tm [] .nat) (ws : List Failure) : Bool := absentFails rules .nil e ws

/-- Fractions for `odd`: 1/2, 0 and 0, where all three unknowns are peeled off. -/
def halves : List (Nat × List Nat) := [(1, []), (1, []), (1, []), (2, [1, 0, 0])]

/-! ## Accepted -/

/-- Nothing is run again here: fractions for the sum, and a way of a hundred cases. -/
theorem odd_fails : fails odd [.sum halves, .case (List.replicate 100 0)] = true := by decide +kernel

theorem odd_missed : libXVChecker.absent rules .nil odd = none := absent_none odd_fails

/-- **A result isn't excluded, and the miss doesn't say that there is one**: the fractions are whole here, and the way is empty. -/
theorem some_missed : libXVChecker.absent rules .nil some_ = none := absent_none (ws := [.sum [(1, []), (1, [1])], .case []]) (by decide +kernel)

/-- **The displayed reply** for a request of step M12: one rule has evidence, two are run again. -/
theorem gap_missed : M12Client.gap.negChecker.absent M12Client.gap.negTable (Inp.env M12Client.gap.input) M12Client.gap.negQuery.body = none :=
  absent_none (ws := [.run, .run, .case (List.replicate 100 0)]) (by decide +kernel)

/-- The same with the search by cases run again, without its trials. -/
theorem gap_search : absentFails M12Client.gap.negTable (Inp.env M12Client.gap.input) M12Client.gap.negQuery.body [.run, .run, .search] = true := by
  decide +kernel

/-- **What the way says of the reason**: the search ends because its budget is spent, or with numbers. How many cases are left isn't known from it. -/
theorem gap_reason : Keeps .spent (LeastPoint.shareOf (Inp.env M12Client.gap.input) M12Client.gap.negQuery.body) := by
  have h : (follow (LeastPoint.system (SumFibre.numIx (Inp.env M12Client.gap.input)) 0 M12Client.gap.negQuery.body).2 (List.replicate LeastPoint.points 0)
      (List.replicate (LeastPoint.system (SumFibre.numIx (Inp.env M12Client.gap.input)) 0 M12Client.gap.negQuery.body).1 0)).isSome = true := by decide +kernel
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp h
  exact reason_spent h

/-! ## A miss is no exclusion -/

/-- The rule that adds up the guards fails, with the fraction 1/2, though there is no result. -/
theorem half_sum : sumOk .nil half [(1, []), (2, [1])] = true := by decide +kernel

/-- The other rule finds that. So no list passes. -/
theorem half_found : (libXVChecker.absent rules .nil half).isSome = true := by decide +kernel

theorem half_none (ws : List Failure) : fails half ws = false := by
  cases h : fails half ws with
  | false => rfl
  | true => have := half_found; rw [absent_none h] at this; cases this

/-- **Both rules fail for `odd`, which has no result either**: the rule about even and odd sums finds that. -/
theorem odd_excl : Excl .nil odd := by
  have h : (libXVChecker.absent ⟨[.inl .parity], by decide⟩ .nil odd).isSome = true := by decide +kernel
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp h
  have ⟨_, hs, ha⟩ := libXVChecker.absent_sound h
  exact libXV.noResult hs (ha .bot)

/-! ## Refused -/

/-- An entry left out, one entry twice, no entries. -/
theorem skipped : fails odd [.sum halves] = false ∧ fails odd [.case (List.replicate 100 0)] = false ∧ fails odd [] = false := by
  decide +kernel
theorem twice : fails odd [.sum halves, .case (List.replicate 100 0), .case (List.replicate 100 0)] = false ∧
    fails odd [.case (List.replicate 100 0), .case (List.replicate 100 0)] = false := by decide +kernel
/-- The entries in the other order. -/
theorem exchanged : fails odd [.case (List.replicate 100 0), .sum halves] = false := by decide +kernel
/-- **An early cutoff**: after 99 cases the search would go on. -/
theorem cutoff : fails odd [.sum halves, .case (List.replicate 99 0)] = false := by decide +kernel
/-- No fractions where an unknown needs one, and the divisor zero. -/
theorem fractions : fails odd [.sum [], .case (List.replicate 100 0)] = false ∧
    fails odd [.sum [(1, []), (1, []), (1, []), (0, [1, 0, 0])], .case (List.replicate 100 0)] = false := by decide +kernel
/-- **Evidence for another request.** Fractions and a way for `some_` say nothing of `none_`, and there no list passes at all. -/
theorem other_request : fails some_ [.sum [(1, []), (1, [1])], .case []] = true ∧ fails none_ [.sum [(1, []), (1, [1])], .case []] = false := by decide +kernel
/-- A rule that the table has twice isn't possible, and one that it doesn't have gets no entry. -/
theorem other_table : absentFails ⟨[.inr .guardsClash], by decide⟩ .nil odd [.sum halves, .case (List.replicate 100 0)] = false := by
  decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M67Miss.refuted_follow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refuted_follow
/-- info: 'Cleap.Bridge.M67Miss.openAt_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms openAt_search
/-- info: 'Cleap.Bridge.M67Miss.openAt_refute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms openAt_refute
/-- info: 'Cleap.Bridge.M67Miss.caseOk_guards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms caseOk_guards
/-- info: 'Cleap.Bridge.M67Miss.refuteOnly_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms refuteOnly_eq
/-- info: 'Cleap.Bridge.M67Miss.searchOk_guards' depends on axioms: [propext] -/
#guard_msgs in #print axioms searchOk_guards
/-- info: 'Cleap.Bridge.M67Miss.first_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms first_search
/-- info: 'Cleap.Bridge.M67Miss.reason_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reason_first
/-- info: 'Cleap.Bridge.M67Miss.reason_spent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reason_spent
/-- info: 'Cleap.Bridge.M67Miss.combineN_dual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms combineN_dual
/-- info: 'Cleap.Bridge.M67Miss.dual_refutes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dual_refutes
/-- info: 'Cleap.Bridge.M67Miss.sumOk_cands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumOk_cands
/-- info: 'Cleap.Bridge.M67Miss.allFail_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allFail_none
/-- info: 'Cleap.Bridge.M67Miss.absent_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms absent_none
/-- info: 'Cleap.Bridge.M67Miss.check_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_none
/-- info: 'Cleap.Bridge.M67Miss.absent_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms absent_status
/-- info: 'Cleap.Tests.M67Tests.odd_missed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms odd_missed
/-- info: 'Cleap.Tests.M67Tests.gap_missed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gap_missed
/-- info: 'Cleap.Tests.M67Tests.odd_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms odd_excl
/-- info: 'Cleap.Tests.M67Tests.half_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms half_none
/-- info: 'Cleap.Tests.M67Tests.cutoff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cutoff

end Cleap.Tests.M67Tests
