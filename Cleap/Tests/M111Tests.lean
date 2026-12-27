import Lean
import Cleap.Bridge.M111Share

/-!
# Cleap.Tests.M111Tests: what the kernel computes once (step M111)

doc/reports/REPORT-M111.md. A few of the counts of `scripts/m111` are fixed here, so that another version of Lean shows if it shares less.
-/

open Lean Meta
open Cleap.Bridge.M111Share

namespace Cleap.Tests.M111Tests

/-! All ways give the same number, by proof and compiled. -/

#guard ways.length == 14 && ways.all fun w => w.2 30 == 30
example : ∀ w ∈ ways, w.2 1000000 = 1000000 := way_eq 1000000

/-! The other test is equal by definition under another name, and only by a proof where it asks once more. -/

example : alias7 = none7 := rfl
example : proved7 = none7 := by
  fail_if_success rfl
  exact proved_eq

/-- A search that finds something, in both forms. Of 2 and 5, which both pass, the greater one is found. -/
example : (search (fun n => Nat.beq n 2 || Nat.beq n 5) 0 10, searchK (fun n => Nat.beq n 2 || Nat.beq n 5) 0 10 Found.mk) = (⟨5, 10⟩, ⟨5, 10⟩) := rfl
/-- Over other numbers: from 1 on, two of them. -/
example : (search (fun n => Nat.beq n 2 || Nat.beq n 5) 1 2, searchK (fun n => Nat.beq n 2 || Nat.beq n 5) 1 2 Found.mk) = (⟨2, 2⟩, ⟨2, 2⟩) := rfl

/-! ## How often the kernel runs the search -/

/-- The kernel checks `way n = n`, with this proof or by `rfl`. How many steps of a search it takes, divided by `n`. -/
def searches (way : Name) (n : Nat) (proof : Option Expr := none) : MetaM Nat := do
  let type ← mkEq (mkApp (mkConst way) (mkRawNatLit n)) (mkRawNatLit n)
  let value ← proof.getDM (mkEqRefl (mkRawNatLit n))
  let env := Kernel.resetDiag (Kernel.enableDiag (← getEnv) true)
  let env ← ofExceptKernelException (env.addDeclCore 0 10000 (.thmDecl { name := `_m111, levelParams := [], type, value }) none)
  return ((Kernel.getDiagnostics env).unfoldCounter.find? ``step |>.getD 0) / n

/-- info: one binding 1, two calls 1, in two functions 1, another name 2, equal by a proof 2, through that proof 1 -/
#guard_msgs in
run_meta do
  let n := 50
  let proof ← mkEqTrans (mkApp (mkConst ``provedTest_eq) (mkRawNatLit n)) (← mkEqRefl (mkRawNatLit n))
  logInfo m!"one binding {← searches ``bound n}, two calls {← searches ``twoCalls n}, in two functions {← searches ``apart n}, another name {← searches ``sameTest n}, equal by a proof {← searches ``provedTest n}, through that proof {← searches ``provedTest n proof}"

/-- info: 'Cleap.Bridge.M111Share.way_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms way_eq
/-- info: 'Cleap.Bridge.M111Share.searchK_eq' does not depend on any axioms -/
#guard_msgs in #print axioms searchK_eq

end Cleap.Tests.M111Tests
