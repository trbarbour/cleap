import Cleap.Bridge.M140Client
import Cleap.Bridge.M140Shown
import Cleap.Bridge.M122Tests
import Cleap.Bridge.M126Tests

/-!
# Cleap.Bridge.M140Tests: which guards are shown, with equal guards, equations, a value alone and a wrong line that nothing needs (step M140)

doc/TASK-LEAN-AFTER-1033.md M140; doc/reports/REPORT-M140.md. Most requests are those of steps M108, M122 and M126. The kernel computes every answer here. Guards, lines, rows and unknowns are counted from 0, the
innermost unknown first.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Derivation Line Src Rule Refused Why)
open Cleap.Bridge.M98Source Cleap.Bridge.M108Support
open Cleap.Bridge.M108Client Cleap.Bridge.M122Client Cleap.Bridge.M140Client
open Cleap.Bridge.M122Source Cleap.Bridge.M140Shown
open Cleap.Bridge.M126Tests (clash four spare zero noRow wrongRow value3)
open Cleap.Bridge.M122Tests (late late_not_clear)

namespace Cleap.Bridge.M140Tests

local notation "crowd!" => crowd.negQuery.body
local notation "ρc" => Inp.env crowd.input
local notation "even!" => even.negQuery.body
local notation "ρe" => Inp.env even.input
local notation "twice!" => twice.negQuery.body
local notation "ρt" => Inp.env (twice.input 1)
local notation "above!" => above.negQuery.body
local notation "ρa" => Inp.env above.input

/-! ## Equal guards

`crowd` has the guards `a + b = t + 4`, `2a + 1 ≤ 2b`, `b ≤ a`, `b ≤ a` and `t + 5 ≤ 3`: six rows, since guard 0 has two. -/

/-- From guards 1 and 3. -/
def third : Derivation := ⟨[⟨.sum [(1, .row 2), (2, .row 4)], ([0, 0, 0], 1)⟩], .line 0⟩
/-- From guard 1 and each of the equal guards once. -/
def both : Derivation := ⟨[⟨.sum [(1, .row 2), (1, .row 3), (1, .row 4)], ([0, 0, 0], 1)⟩], .line 0⟩

/-- **The guard that the evidence names is shown**, not the first equal one. If it names both, both are shown: the list is enough, and not always smallest. -/
theorem equal_guards : explain ρc crowd! none third = .ok ⟨⟨[1, 3], false⟩, ⟨[⟨.sum [(1, .row 0), (2, .row 1)], ([0, 0, 0], 1)⟩], .line 0⟩⟩ ∧
    explain ρc crowd! none both = .ok ⟨⟨[1, 2, 3], false⟩, ⟨[⟨.sum [(1, .row 0), (1, .row 1), (1, .row 2)], ([0, 0, 0], 1)⟩], .line 0⟩⟩ := ⟨rfl, rfl⟩

/-- **Guards 1 and 3 leave no result**, alone, and also with any other guards beside them. -/
theorem third_enough : AbsRules.Excl ρc (drop (Support.holds ⟨[1, 3], false⟩) crowd!) ∧ ∀ w, AbsRules.Excl ρc (others ⟨[1, 3], false⟩ w crowd!) :=
  (explain_ok equal_guards.1).2

/-! ## An unused line, a zero multiplier, and a value that plays no part -/

/-- The three of step M126 all come down to guards 1 and 2. The last was given for the value 3, and is about every value. -/
theorem settled : explain ρc crowd! none spare = .ok ⟨⟨[1, 2], false⟩, ⟨[⟨.sum [(1, .row 0), (2, .row 1)], ([0, 0, 0], 1)⟩], .line 0⟩⟩ ∧
    explain ρc crowd! none zero = explain ρc crowd! none spare ∧ explain ρc crowd! (some (.ofNat 3)) value3 = explain ρc crowd! none spare := ⟨rfl, rfl, rfl⟩

/-! ## A wrong line that nothing needs -/

/-- **Refused, with the original's line**, though the rest would be accepted. -/
theorem wrong_line : explain ρc crowd! none noRow = .error (.line 0 (.noRow 99)) ∧ explain ρc crowd! none wrongRow = .error (.line 0 (.differs ([0, 0, 1], 2))) ∧
    checkRequest ρc crowd! none (settle noRow) = none ∧ checkRequest ρc crowd! none (settle wrongRow) = none := ⟨rfl, rfl, by decide +kernel, by decide +kernel⟩

/-! ## The two rows of an equation

`even` has the guards `w + u = 12`, `w = 2u` and `u ≤ 9`: five rows, and the value's equation has two more. -/

/-- 7 isn't even (step M108): both rows of guard 1 and both of the value. -/
def odd7 : Derivation :=
  ⟨[⟨.sum [(1, .row 3), (1, .row 5)], ([2, 0], -7)⟩, ⟨.div 2 (.line 0), ([1, 0], -3)⟩, ⟨.sum [(1, .row 2), (1, .row 6)], ([-2, 0], 7)⟩, ⟨.div 2 (.line 2), ([-1, 0], 4)⟩,
    ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0], 1)⟩], .line 4⟩
/-- 13 is too much: `w + u ≤ 12`, `13 ≤ w` and `0 ≤ u`. One row of guard 0, and one of the value. -/
def over13 : Derivation := ⟨[⟨.sum [(1, .row 0), (1, .row 6), (1, .unknown 0)], ([0, 0], 1)⟩], .line 0⟩

/-- **An equation is shown once**, whether one of its rows is named or both. The shorter term has both rows, so the value's rows are 2 and 3 there. -/
theorem equations : explain ρe even! (some (.ofNat 7)) odd7 = .ok ⟨⟨[1], true⟩, ⟨[⟨.sum [(1, .row 1), (1, .row 2)], ([2, 0], -7)⟩, ⟨.div 2 (.line 0), ([1, 0], -3)⟩,
      ⟨.sum [(1, .row 0), (1, .row 3)], ([-2, 0], 7)⟩, ⟨.div 2 (.line 2), ([-1, 0], 4)⟩, ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0], 1)⟩], .line 4⟩⟩ ∧
    explain ρe even! (some (.ofNat 13)) over13 = .ok ⟨⟨[0], true⟩, ⟨[⟨.sum [(1, .row 0), (1, .row 3), (1, .unknown 0)], ([0, 0], 1)⟩], .line 0⟩⟩ := ⟨rfl, rfl⟩

/-- **The value is part of it.** The same evidence is refused for another value, and for a request about every value. -/
theorem value_needed : checkRequest ρe even! (some (.ofNat 7)) over13 ≠ none ∧ checkRequest ρe even! none over13 ≠ none := by decide +kernel

/-- Guards 0 and 1 of `twice` are one equation with its sides swapped, so row 3 of guard 1 looks like row 0 of guard 0. From guard 1, `w + 2u + 2v ≤ 1`, and from guard 4, `w + 1 ≤ u`. -/
def swapped : Derivation := ⟨[⟨.sum [(1, .row 3), (2, .row 7), (2, .unknown 0), (3, .unknown 2)], ([0, 0, 0], 1)⟩], .line 0⟩

/-- **The row is followed by its position**: guard 1 is shown, and not guard 0. -/
theorem followed : explain ρt twice! none swapped = .ok ⟨⟨[1, 4], false⟩, ⟨[⟨.sum [(1, .row 1), (2, .row 3), (2, .unknown 0), (3, .unknown 2)], ([0, 0, 0], 1)⟩], .line 0⟩⟩ := rfl

/-! ## The value alone -/

/-- `u + 1 = 0` has no solution: one row of the value, and `0 ≤ u`. -/
def not0 : Derivation := ⟨[⟨.sum [(1, .row 1), (1, .unknown 0)], ([0], 1)⟩], .line 0⟩

/-- **No guard is shown, only the value.** The shorter term has no guard at all. -/
theorem value_alone : explain ρa above! (some (.ofNat 0)) not0 = .ok ⟨⟨[], true⟩, ⟨[⟨.sum [(1, .row 0), (1, .unknown 0)], ([0], 1)⟩], .line 0⟩⟩ := rfl

theorem zero_never : ¬ Derives ρa (drop (fun _ => false) above!) (.ofNat 0) := (explain_ok value_alone).2.1 (.ofNat 0)

/-! ## A private number behind the guards -/

/-- **At `late` of step M122 no accepted evidence shows no guard.** Leaving out its only guard would let `y` move to the front. -/
theorem late_shows {v? : Option (Val .nat)} {D : Derivation} (h : checkRequest .nil late v? D = none) : (shown .nil late v? D).guards ≠ [] := fun hg => by
  have hc := clear_settled h
  have : (shown .nil late v? D).holds = fun _ => false := funext fun g => by
    show decide (g ∈ (shown .nil late v? D).guards) = false
    rw [hg]; rfl
  exact late_not_clear (this ▸ hc)

/-- `x ≤ 9`, `x ≤ 3` and `5 ≤ x`, and only then is `y` bound, with `y ≤ x`. -/
def behind : Tm [] .nat :=
  .let_ (a := .nat) .free <| .guard (.atom .le [(1, .here)] (-9)) <| .guard (.atom .le [(1, .here)] (-3)) <| .guard (.atom .le [(-1, .here)] 5) <|
    .let_ (a := .nat) .free <| .guard (.atom .le [(1, .here), (-1, .there .here)] 0) (.var .here)

/-- **There the binding stays where it is**: guards 1 and 2 are shown, and the shorter term has one unknown, as before. -/
theorem behind_shown : explain .nil behind none ⟨[⟨.sum [(1, .row 1), (1, .row 2)], ([0], 2)⟩], .line 0⟩ =
    .ok ⟨⟨[1, 2], false⟩, ⟨[⟨.sum [(1, .row 0), (1, .row 1)], ([0], 2)⟩], .line 0⟩⟩ ∧
      (request .nil (drop (Support.holds ⟨[1, 2], false⟩) behind) none).1 = 1 := ⟨rfl, rfl⟩

/-! ## The numbers -/

/-- **Guard `j` of the shorter term is the `j`-th that is shown**, and the carried evidence needs every one, by theorem. Here at `both`. -/
theorem numbers : places (Support.holds ⟨[1, 2, 3], false⟩) crowd! = [1, 2, 3] ∧ guardCount (shorter ρc crowd! none both) = 3 ∧
    support (requestOrigins ρc (shorter ρc crowd! none both) none) (carried ρc crowd! none both) = ⟨[0, 1, 2], false⟩ := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M140Shown.explain_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms explain_ok
/-- info: 'Cleap.Bridge.M140Shown.explain_error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms explain_error
/-- info: 'Cleap.Bridge.M140Shown.clear_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms clear_settled
/-- info: 'Cleap.Bridge.M140Shown.carried_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms carried_source
/-- info: 'Cleap.Bridge.M140Shown.carried_support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms carried_support
/-- info: 'Cleap.Bridge.M140Shown.places_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms places_shown
/-- info: 'Cleap.Bridge.M140Shown.shorter_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms shorter_count
/-- info: 'Cleap.Bridge.M140Tests.third_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms third_enough

end Cleap.Bridge.M140Tests
