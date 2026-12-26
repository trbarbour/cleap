import Cleap.Bridge.NegTableGen
import Cleap.Tests.M65Tests

/-!
# Cleap.Tests.M81ATests: what the confirmation of `#logic_neg_show` refuses (step M81A)

doc/trace/M81A.md. The messages themselves are pinned beside each step's clients. Here the command's own confirmation (`NegShow.evidenceClaim`, `wholeClaim`, `confirms`)
gets records that differ from the reply in one part, and wrong evidence.
-/

open Lean Meta Elab Term
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M81Shown (Evidence)
open Cleap.Bridge.M5Client
open Cleap.Tests.M65Tests (rules four gap)

namespace Cleap.Tests.M81ATests

/-- Whether the kernel accepts this record: with evidence, or by one equation with the whole reply. The record is written with its constructor. -/
def accepts (answer : Term) (isValue : Bool) (record : Term) (w : Option Evidence) : TermElabM Bool := do
  let a ← elabTermAndSynthesize answer none
  let args := (← instantiateMVars (← inferType a)).headBeta.getAppArgs
  let asked : NegShow.Asked := { answer := a, isValue, query := args[4]!, table := args[5]!, request := args[6]! }
  let shown ← asked.shown
  let lit ← elabTermAndSynthesize record (← inferType shown)
  let claim ← match w with
    | some w => NegShow.evidenceClaim asked shown lit w
    | none => NegShow.wholeClaim shown lit
  return (← NegShow.confirms claim) matches .ok _

/-- info: [true, false, false, false, false, false] -/
#guard_msgs in
run_meta TermElabM.run' do
  logInfo m!"{← [
    ← `(⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 4 [2, 2], .nothing, none⟩),
    -- another round, no cut, another result, other private numbers, an explanation that isn't displayed
    ← `(⟨3, rules, [⟨.budget, 2, none⟩], .hasResult 4 [2, 2], .nothing, none⟩),
    ← `(⟨2, rules, [], .hasResult 4 [2, 2], .nothing, none⟩),
    ← `(⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 5 [2, 2], .nothing, none⟩),
    ← `(⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 4 [1, 3], .nothing, none⟩),
    ← `(⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 4 [2, 2], .cycle [], none⟩)].mapM fun r => do accepts (← `(four)) true r (some (.fractions []))}"

/-! A rule left out: with the whole reply only the right one is accepted, and a record that hides it is refused, whatever evidence comes with it. -/

/-- info: [true, false, false]; [false, false, false] -/
#guard_msgs in
run_meta TermElabM.run' do
  let record (left : Term) : TermElabM Term := `(⟨2, [.inl .guardAtom, .inl .letFree, .inr .guardsClash], [⟨.budget, 2, none⟩],
    .noCertificate ⟨"libXVChecker", some [.inr .guardsClash]⟩, .why (.shared .spent 1801), $left⟩)
  let whole ← [← `(some .freeN), ← `(some .fail), ← `(none)].mapM fun r => do accepts (← `(gap)) false (← record r) none
  let hidden ← [Evidence.run, .fractions [], .fractions [(1, []), (1, []), (1, []), (1, []), (1, [0, 0, 0, 0])]].mapM fun w => do
    accepts (← `(gap)) false (← record (← `(none))) (some w)
  logInfo m!"{whole}; {hidden}"

/-! Evidence is looked for only where `leftOut?` looks at the rules: at most four private numbers and eight constraints. -/

section Look

open Cleap.Source (Tm Ctx)

/-- `0 ≤ -1`, so many times, and then `0`. -/
def guards {Γ : Ctx} : Nat → Tm Γ .nat
  | 0 => .nzero
  | n + 1 => .guard (.atom .le [] 1) (guards n)

/-- The same under so many private numbers. -/
def privates (n : Nat) : {Γ : Ctx} → Nat → Tm Γ .nat
  | _, 0 => guards n
  | _, k + 1 => .let_ (a := .nat) .free (privates n k)

def looked (k n : Nat) : NegShow.Look := NegShow.look [] .nil (privates n k)

example : [looked 4 8, looked 5 8, looked 4 9, looked 400 1, looked 0 400].map (· == .beyond) = [false, true, true, true, true] := by decide +kernel

end Look

/-! Nothing of it stays in the environment. -/

/-- info: false -/
#guard_msgs in
run_meta logInfo m!"{(← getEnv).contains `_logicNegShow}"

end Cleap.Tests.M81ATests
