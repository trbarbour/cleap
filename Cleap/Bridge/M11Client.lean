import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M11Client: guards with a common factor, and guards that push up three (step M11)

doc/TASK-M11.md T1, T3, T4. Every graph and reply comes through public commands. The client of T5 is `later` of
`M10Client`.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M11Client

/-- `2a + k ≤ 2b` with `b ≤ a + 2`: a result where `k ≤ 4`. -/
@[logic] def doubled : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(a + a + k ≤ b + b) &> atom!(b ≤ a + 2) &> Cleap.Std.add a b
#logic_graph doubled public k
#logic_neg_table doubled rules [guardAtom, letFree, guardsClash]

/-- `k ≤ a + b + c`, each at most `h`: a result where `k ≤ 3h`. -/
@[logic] def three : N :=
  let k : N := free; let h : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(k ≤ a + b + c) &> atom!(a ≤ h) &> atom!(b ≤ h) &> atom!(c ≤ h) &> Cleap.Std.add a b
#logic_graph three public k h
#logic_neg_table three rules [guardAtom, letFree, valueClash, guardsClash]

/-- `2a + 1 = 2b + 2c`: no result, by parity, which the table lacks. Divided by 2 the equation is two guards that can't
hold together, but one of them pushes up two unknowns, so no cycle shows it. -/
@[logic] def odd : N :=
  let a : N := free; let b : N := free; let c : N := free
  atom!(a + a + 1 = b + b + c + c) &> Cleap.Std.add b c
#logic_graph odd
#logic_neg_table odd rules [guardAtom, letFree, guardsClash]

/-- The default run of each query. -/
def runD : RunReport doubled.ctx doubled.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runT : RunReport three.ctx three.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runO : RunReport odd.ctx odd.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M11Client
