import Cleap.Bridge.M91Read

/-!
# Cleap.Tests.M91Tests: a found point, with the inputs read once (step M91)

doc/reports/REPORT-M91.md. A term with two public numbers, `lo` and `z`: `let a; let b; lo ≤ a &> a ≤ b &> a`. No guard reads `z`. The kernel searches and checks, and the claims are about the source's own values.
-/

namespace Cleap.Tests.M91Tests

open Cleap.Source (Var Val Env Derives Tm)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.NegTable (EnvTotal)
open Cleap.Bridge.M74Inputs
open Cleap.Bridge.M50Numbers
open Cleap.Bridge.M91Read

/-- `lo ≤ a &> a ≤ b &> a`, under the public `z` (nearest) and `lo`. -/
def chain : Tm [.nat, .nat] .nat :=
  .let_ (a := .nat) .free (.let_ (a := .nat) .free
    (.guard (.atom .le [(1, .there (.there (.there .here))), (-1, .there .here)] 0)
      (.guard (.atom .le [(1, .there .here), (-1, .here)] 0) (.var (.there .here)))))

/-- The inputs, `lo` first. -/
def inputs (lo z : Nat) : Supplied [.nat, .nat] := (Supplied.nil.add lo).add z

/-- Search and check at one reading. -/
def at? (s : Supplied [.nat, .nat]) : Option Found := found? (ix s.nums) s.nums chain

/-- **Both inputs are 10^30**, one read and one not. -/
theorem large : Derives (.cons (.ofNat (10 ^ 30)) (.cons (.ofNat (10 ^ 30)) .nil)) chain (.ofNat (10 ^ 30)) :=
  found_derives (pub := ix (inputs (10 ^ 30) (10 ^ 30)).nums) (f := ⟨[10 ^ 30, 10 ^ 30], 10 ^ 30⟩) (inputs (10 ^ 30) (10 ^ 30)).reads (by decide +kernel)

/-- The command's own search and check find the same, though nobody could run them there. -/
theorem large_same : found? (numIx (inputs (10 ^ 30) (10 ^ 30)).env) (read (inputs (10 ^ 30) (10 ^ 30)).env) chain = some ⟨[10 ^ 30, 10 ^ 30], 10 ^ 30⟩ := by
  rw [← found_same (inputs (10 ^ 30) (10 ^ 30)).reads (inputs (10 ^ 30) (10 ^ 30)).reads]; decide +kernel

/-- The input is total, without a look at its values. -/
theorem large_total : EnvTotal (inputs (10 ^ 30) (10 ^ 30)).env := total_of (inputs (10 ^ 30) (10 ^ 30)).reads (by decide +kernel)

/-! ## Inputs of another form -/

/-- `lo` written as a successor, `z` as a number: the first is counted, the second isn't. -/
def mixed : Supplied [.nat, .nat] := (push Supplied.nil (.succ (.succ .nzero))).add (10 ^ 30)

example : at? mixed = some ⟨[2, 2], 2⟩ := by decide +kernel
example : at? (ofEnv (.cons (.ofNat 3) (.cons (.succ (.succ .nzero)) .nil))) = some ⟨[2, 2], 2⟩ := by decide +kernel

/-- An unknown `z` gets no number, so the input isn't called total. The point is found, as no guard reads `z`. -/
def unknown : Supplied [.nat, .nat] := push (Supplied.nil.add 2) (.bot : Val .nat)

example : numbers unknown.nums = false ∧ at? unknown = some ⟨[2, 2], 2⟩ := by decide +kernel

/-- An unknown `lo`: the search takes it for 0, as the command's does, and the check refuses. -/
example : at? (push (push Supplied.nil (.bot : Val .nat)) (.ofNat 3)) = none := by decide +kernel
example : at? (push (push Supplied.nil (.succ (.bot : Val .nat))) (.ofNat 3)) = none := by decide +kernel

/-! ## Readings from elsewhere -/

/-- `lo` = 2 and `z` = 3, with the reading `m`, `n`. -/
def claimed (m n : Option Nat) : Option (Supplied [.nat, .nat]) := claim? (.cons (.ofNat 3) (.cons (.ofNat 2) .nil)) (.cons n (.cons m .nil))

example : (claimed (some 2) (some 3)).isSome = true := by decide +kernel
/-- One too large, also where no guard reads it; exchanged; and one left out. -/
example : (claimed (some 3) (some 3)).isNone ∧ (claimed (some 2) (some 4)).isNone ∧ (claimed (some 3) (some 2)).isNone ∧ (claimed none (some 3)).isNone := by decide +kernel

/-- What a wrong reading would do: another point is found. Only `Reads` keeps it from a claim. -/
example : at? (inputs 3 3) ≠ at? (inputs 2 3) := by decide +kernel

/-- info: 'Cleap.Tests.M91Tests.large' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms large
/-- info: 'Cleap.Bridge.NegSettled.settled_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.NegSettled.settled_eq
/-- info: 'Cleap.Bridge.M91Read.total_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms total_input

end Cleap.Tests.M91Tests
