import Cleap.Bridge.NegTableGen
import Cleap.Tests.M65Tests

/-!
# Cleap.Tests.M65ATests: what the equation of `#logic_neg_show` refuses (step M65A)

doc/trace/M65A.md. The messages themselves are pinned beside each step's clients. Here the command's own confirmation (`NegShow.statement`, `NegShow.confirms`)
gets records that differ from the reply in one part.
-/

open Lean Meta Elab Term
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M5Client
open Cleap.Tests.M65Tests (rules four gap)

namespace Cleap.Tests.M65ATests

/-- Whether the command's equation holds for this record. The record is written with its constructor. -/
def accepts (reply record : Term) : TermElabM Bool := do
  let shown ← elabTermAndSynthesize reply none
  let lit ← elabTermAndSynthesize record (← inferType shown)
  return (← NegShow.confirms (← NegShow.statement shown lit) lit) matches .ok _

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
    ← `(⟨2, rules, [⟨.budget, 2, none⟩], .hasResult 4 [2, 2], .cycle [], none⟩)].mapM (accepts (← `(valueReply four)))}"

/-! A rule left out: the right one is accepted and another one refused. A record that names none is accepted, and its message doesn't speak of one. -/

/-- info: [true, false, true] -/
#guard_msgs in
run_meta TermElabM.run' do
  let record (left : Term) : TermElabM Term := `(⟨2, [.inl .guardAtom, .inl .letFree, .inr .guardsClash], [⟨.budget, 2, none⟩],
    .noCertificate ⟨"libXVChecker", some [.inr .guardsClash]⟩, .why (.shared .spent 1801), $left⟩)
  logInfo m!"{← [← `(some .freeN), ← `(some .fail), ← `(none)].mapM fun r => do accepts (← `(anyReply gap)) (← record r)}"

/-! Nothing of it stays in the environment. -/

/-- info: false -/
#guard_msgs in
run_meta logInfo m!"{(← getEnv).contains `_logicNegShow}"

end Cleap.Tests.M65ATests
