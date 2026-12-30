import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.M191Explain

/-!
# Cleap.Bridge.M191Client: queries whose alternatives exclude different things, and a command that says so (step M191, an experiment)

doc/TASK-LEAN-AFTER-1440.md M191; doc/reports/REPORT-M191.md. `#logic_m191 ans` says how much the evidence for `ans` excludes where the query has a choice. It is for the tests and isn't offered to users.
-/

open Cleap.Std
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M191Client

/-! ## Queries -/

/-- **Opposed bounds**: at most `low`, or at least `high`. A number between them is excluded from both sides, and only it. Guard 1 of the first alternative and guard 1 of the second are different guards. -/
@[logic] def apart : N :=
  let low : N := free; let high : N := free; let a : N := free
  (atom!(a ≤ low) &> a) <|> (atom!(high ≤ a) &> a)
#logic_graph apart public low high
#logic_neg_table apart rules [guardAtom, letFree, guardsClash, alternatives]

/-- **An alternative without a result**: at most `low`, or a number that is less than itself. -/
@[logic] def empty : N :=
  let low : N := free; let a : N := free; let b : N := free
  (atom!(b ≤ a) &> atom!(a + 1 ≤ b) &> a) <|> (atom!(a ≤ low) &> a)
#logic_graph empty public low
#logic_neg_table empty rules [guardAtom, letFree, guardsClash, alternatives]

/-- **A guard before the choice** is guard 1 of both alternatives. After it each has its own guard 2. -/
@[logic] def before : N :=
  let low : N := free; let a : N := free; let b : N := free
  atom!(low ≤ a) &> ((atom!(b + 2 ≤ a) &> atom!(3 ≤ b) &> a) <|> (atom!(a ≤ b) &> b))
#logic_graph before public low
#logic_neg_table before rules [guardAtom, letFree, guardsClash, alternatives]

/-- **Three alternatives**, and cases in the first: `3 ≤ x + y` with both at most `a`, or at least 4, or the number `k` itself. -/
@[logic] def three : N :=
  let k : N := free; let a : N := free; let x : N := free; let y : N := free
  (atom!(3 ≤ x + y) &> atom!(x ≤ a) &> atom!(y ≤ a) &> a) <|> (atom!(4 ≤ a) &> a) <|> k
#logic_graph three public k
#logic_neg_table three rules [guardAtom, letFree, guardsClash, alternatives]

/-- **An alternative that no sum refutes**: `2a = 2b + 1` has no solution, but adding up its rows doesn't show that. With a number for the result it does. -/
@[logic] def odd : N :=
  let low : N := free; let a : N := free; let b : N := free
  (atom!(a ≤ low) &> a) <|> (atom!(2 * a = 2 * b + 1) &> a)
#logic_graph odd public low
#logic_neg_table odd rules [guardAtom, letFree, guardsClash, alternatives]

def runA : RunReport apart.ctx apart.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runE : RunReport empty.ctx empty.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runB : RunReport before.ctx before.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runT : RunReport three.ctx three.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runO : RunReport odd.ctx odd.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

open Lean Elab in
/-- What the evidence for each alternative excludes, and what they exclude together. For the tests. -/
elab "#logic_m191 " e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do logInfo (← M191Explain.explanation (← NegShow.ask e `logic_m191))

end Cleap.Bridge.M191Client
