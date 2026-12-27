import Cleap.Bridge.M112Store

/-!
# Cleap.Bridge.M141Pick: which way to look lines up, chosen from the derivation (step M141, an experiment)

doc/TASK-LEAN-AFTER-1033.md M141; doc/reports/REPORT-M141.md. Step M112 has three checks of a derivation as a list, with the same answer. Here one of them is chosen from the derivation itself, and the kernel pays for the choice.

* `checkWay`, `checkWay_eq`: the three checks under one name.
* `checkPick`, `checkPick_eq`: **whatever the choice, the answer is that of step M23's check**, with the same first wrong line and reason. So a bad choice can only cost time.
* `atLeast`, `atLeast_iff`: whether a list has `k` entries, in at most `k` steps.
* `byLength`, `byShape`: the choices that were measured.

**No rule, table or command reads this module.**
-/

namespace Cleap.Bridge.M141Pick

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M112Store

/-- How a line that is named is found. -/
inductive Way where
  /-- By walking from the first line on, as step M23's check does. -/
  | list
  /-- In a balanced tree that the kernel makes. -/
  | tree
  /-- By walking from the latest line back. -/
  | near
  deriving DecidableEq, Repr

def checkWay (n : Nat) (gs : List Con) (D : Derivation) : Way → Option Refused
  | .list => check n gs D
  | .tree => checkTree n gs D
  | .near => checkNear n gs D

theorem checkWay_eq {n : Nat} {gs : List Con} {D : Derivation} : ∀ w, checkWay n gs D w = check n gs D
  | .list => rfl
  | .tree => checkTree_eq
  | .near => checkNear_eq

/-- The check by the way that `choose` says. -/
def checkPick (choose : Derivation → Way) (n : Nat) (gs : List Con) (D : Derivation) : Option Refused := checkWay n gs D (choose D)

/-- **The choice doesn't change the answer.** -/
theorem checkPick_eq {choose : Derivation → Way} {n : Nat} {gs : List Con} {D : Derivation} : checkPick choose n gs D = check n gs D := checkWay_eq _

/-- So what it accepts has no solution. -/
theorem checkPick_sound {choose : Derivation → Way} {n : Nat} {gs : List Con} {D : Derivation} {y : List Nat} (h : checkPick choose n gs D = none) : ¬ Cleap.Bridge.LeastPoint.Sol gs y :=
  check_sound (checkPick_eq.symm.trans h)

/-! ## The choices -/

/-- Whether there are `k` entries. It looks at no more than `k`. -/
def atLeast {α : Type} : Nat → List α → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, _ :: ls => atLeast k ls

theorem atLeast_iff {α : Type} : ∀ {k : Nat} {ls : List α}, atLeast k ls = true ↔ k ≤ ls.length
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | _ + 1, [] => ⟨nofun, fun h => absurd h (Nat.not_succ_le_zero _)⟩
  | k + 1, _ :: ls => (atLeast_iff (k := k) (ls := ls)).trans Nat.succ_le_succ_iff.symm

/-- From `k` lines on `long`, and below as today. -/
def byLength (k : Nat) (long : Way) (D : Derivation) : Way := if atLeast k D.lines then long else .list

/-- Whether one of the lines adds up `m` rows or more. -/
def wide (m : Nat) (D : Derivation) : Bool := D.lines.any fun l => match l.how with
  | .sum ps => atLeast m ps
  | .div .. => false

/-- From `k` lines on: the tree if a sum has `m` parts, since these can't all be near, and otherwise the latest line first. -/
def byShape (k m : Nat) (D : Derivation) : Way := if atLeast k D.lines then (if wide m D then .tree else .near) else .list

end Cleap.Bridge.M141Pick
