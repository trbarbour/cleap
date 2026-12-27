import Cleap.Bridge.M140Tests
import Cleap.Bridge.M149Multipliers
import Cleap.Bridge.M50Numbers

/-!
# Cleap.Bridge.M149Tests: multipliers with equal, unused and reordered guards, and lists that are refused (step M149)

doc/TASK-LEAN-AFTER-1147.md M149; doc/reports/REPORT-M149.md. The queries are those of steps M108 and M122. The kernel computes every answer here. Guards are counted from 0.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (checkX)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.M108Client Cleap.Bridge.M122Client
open Cleap.Bridge.M108Support (Support)
open Cleap.Bridge.M122Source (drop places)
open Cleap.Bridge.M149Multipliers

namespace Cleap.Bridge.M149Tests

local notation "crowd!" => crowd.negQuery.body
local notation "ρc" => Inp.env crowd.input
local notation "even!" => even.negQuery.body
local notation "ρe" => Inp.env even.input
local notation "twice!" => twice.negQuery.body
local notation "ρt" => Inp.env (twice.input 1)

/-! ## Equal and unused guards

`crowd` has the guards `a + b = t + 4`, `2a + 1 ≤ 2b`, `b ≤ a`, `b ≤ a` and `t + 5 ≤ 3`. -/

/-- **The guard with the multiplier is shown**, 2 or 3, though they are equal. If both have one, both are. -/
theorem equal_guards : explain ρc crowd! 3 [0, 1, 2, 0, 0] = .ok ⟨[1, 2], [1, 2]⟩ ∧ explain ρc crowd! 3 [0, 1, 0, 2, 0] = .ok ⟨[1, 3], [1, 2]⟩ ∧
    explain ρc crowd! 3 [0, 1, 1, 1, 0] = .ok ⟨[1, 2, 3], [1, 1, 1]⟩ := ⟨rfl, rfl, rfl⟩

/-- **Guards 1 and 3 leave no result**, alone, and with any others in the place of 0, 2 and 4. -/
theorem enough : Excl ρc (drop (Support.holds ⟨[1, 3], false⟩) crowd!) ∧ ∀ w, Excl ρc (M108Support.others ⟨[1, 3], false⟩ w crowd!) := (explain_ok equal_guards.2.1).2.2

/-- **It is what step M140 shows** for a derivation from the same guards. -/
theorem as_derivation : (explain ρc crowd! 3 [0, 1, 0, 2, 0]).toOption.map (·.guards) = (M140Shown.explain ρc crowd! none M140Tests.third).toOption.map (·.shown.guards) ∧
    (explain ρc crowd! 3 [0, 1, 1, 1, 0]).toOption.map (·.guards) = (M140Shown.explain ρc crowd! none M140Tests.both).toOption.map (·.shown.guards) := ⟨rfl, rfl⟩

/-- Two proofs in one: guard 4 is false by itself, and is shown as well. The list isn't smallest. -/
theorem more : explain ρc crowd! 3 [0, 1, 2, 0, 5] = .ok ⟨[1, 2, 4], [1, 2, 5]⟩ ∧ explain ρc crowd! 3 [0, 0, 0, 0, 5] = .ok ⟨[4], [5]⟩ := ⟨rfl, rfl⟩

/-! ## The same guards in another order -/

/-- `2a + 1 ≤ 2b` or `b ≤ a`, with `b` the inner one. -/
def less : Tm [.nat, .nat] .bit := .atom .le [(2, .there .here), (-2, .here)] 1
def back : Tm [.nat, .nat] .bit := .atom .le [(1, .here), (-1, .there .here)] 0
def small : Tm [.nat, .nat] .bit := .atom .le [(1, .here)] (-9)
def ordered (gs : List (Tm [.nat, .nat] .bit)) : Tm [] .nat := .let_ (a := .nat) .free (.let_ (a := .nat) .free (gs.foldr .guard (.var .here)))

/-- **The numbers follow the order in the term**, and each multiplier stays with its guard. -/
theorem reordered : explain .nil (ordered [small, less, back]) 2 [0, 1, 2] = .ok ⟨[1, 2], [1, 2]⟩ ∧ explain .nil (ordered [back, small, less]) 2 [2, 0, 1] = .ok ⟨[0, 2], [2, 1]⟩ ∧
    drop (Support.holds ⟨[0, 2], false⟩) (ordered [back, small, less]) = ordered [back, less] := ⟨rfl, rfl, rfl⟩

/-- The list for one order is refused for the other. -/
theorem other_order : checkX (.freeN 2 [0, 1, 2]) .nil (ordered [back, small, less]) = false := rfl

/-- Guards 0 and 1 of `twice` are one equation with its sides swapped, so their multipliers have opposite signs. Guard 4 is `u = w + 1`. -/
theorem swapped : explain ρt twice! 3 [0, -1, 0, 0, -2] = .ok ⟨[1, 4], [-1, -2]⟩ ∧ explain ρt twice! 3 [1, 0, 0, 0, -2] = .ok ⟨[0, 4], [1, -2]⟩ ∧
    explain ρt twice! 3 [0, 1, 0, 0, -2] = .error .fails := ⟨rfl, rfl, rfl⟩

/-! ## An unused guard that can't be read -/

/-- `9 ≤ p`, `2a + 1 ≤ 2b` and `b ≤ a`, where the input `p` is undefined. -/
def undefined : Tm [.nat] .nat := .let_ (a := .nat) .free (.let_ (a := .nat) .free (.guard (.atom .le [(-1, .there (.there .here))] 9)
  (.guard (.atom .le [(2, .there .here), (-2, .here)] 1) (.guard (.atom .le [(1, .here), (-1, .there .here)] 0) (.var .here)))))

/-- **It is left out like any other.** A multiplier for it would be refused, since its number isn't known. -/
theorem unread : explain (.cons .bot .nil) undefined 2 [0, 1, 2] = .ok ⟨[1, 2], [1, 2]⟩ ∧ checkX (.freeN 2 [1, 1, 2]) (.cons .bot .nil) undefined = false := ⟨rfl, rfl⟩

/-! ## Lists that are refused -/

/-- **A corrupted multiplier**: 1 in the place of 2, a negative one for an inequality, a list for four guards, or for two unknowns. -/
theorem corrupted : explain ρc crowd! 3 [0, 1, 1, 0, 0] = .error .fails ∧ explain ρc crowd! 3 [0, 1, -2, 0, 0] = .error (.negative 2 (-2)) ∧
    explain ρc crowd! 3 [0, 1, 2, 0] = .error (.length 5 4) ∧ explain ρc crowd! 2 [0, 1, 2, 0, 0] = .error (.unknowns 3 2) := ⟨rfl, rfl, rfl, rfl⟩

/-- **A premise is missing**: guard 1 is left out of the term or the list. The multipliers that are left are refused, and those of guards 1 and 2 don't fit guards 2 and 3. -/
theorem missing : explain ρc crowd! 3 [0, 0, 2, 0, 0] = .error .fails ∧ explain ρc (drop (Support.holds ⟨[2, 3], false⟩) crowd!) 3 [1, 2] = .error .fails ∧
    explain ρc (drop (Support.holds ⟨[1, 2], false⟩) crowd!) 3 (rest [0, 1, 2, 0, 0]) = .ok ⟨[0, 1], [1, 2]⟩ := ⟨rfl, rfl, rfl⟩

/-- No multipliers, or only zeros, prove nothing, so no accepted list shows an empty set of guards. -/
theorem nothing : explain ρc crowd! 3 [0, 0, 0, 0, 0] = .error .fails ∧ explain ρc crowd! 3 [] = .error (.length 5 0) := ⟨rfl, rfl⟩

/-! ## Evidence about one value -/

/-- `w ≤ 13 - 1`: guard 0, one row of the value 13, and one of the unknown. For the rows of the guards and then those of the value. -/
def over13 : List Int := [1, 0, 0, 0, 0, 0, 1]

/-- **Evidence for one value is none for all.** It excludes 13 (step M15) and is refused here, also without its last two numbers. `even` does have a result, so no list is accepted. -/
theorem one_value : M15Sum.valueSumOk ρe even! (.ofNat 13) over13 = true ∧ explain ρe even! 2 over13 = .error (.length 3 7) ∧ explain ρe even! 2 [1, 0, 0] = .error .fails := ⟨rfl, rfl, rfl⟩

theorem never (ls : List Int) : checkX (.freeN 2 ls) ρe even! = false := by
  cases h : checkX (.freeN 2 ls) ρe even! with
  | false => rfl
  | true =>
    obtain ⟨v, hv, hd⟩ := M50Numbers.anyResult (us := [8, 4]) (e := even!) (M50Numbers.reads_read ρe) rfl
    exact absurd hd ((AbsCases.checkX_sound h).excl v hv)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M149Multipliers.explain_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms explain_ok
/-- info: 'Cleap.Bridge.M149Multipliers.others_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms others_check
/-- info: 'Cleap.Bridge.M149Multipliers.places_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms places_shown
/-- info: 'Cleap.Bridge.M149Multipliers.rest_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rest_at
/-- info: 'Cleap.Bridge.M149Multipliers.rest_guards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rest_guards
/-- info: 'Cleap.Bridge.M149Tests.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms enough
/-- info: 'Cleap.Bridge.M149Tests.never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms never

end Cleap.Bridge.M149Tests
