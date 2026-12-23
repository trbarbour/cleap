import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M9Client: "no result" by cases (step M9)

doc/TASK-M9.md T3 to T7. Every graph and reply comes through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M9Client

/-! ## Every way to share is refuted (M9.2) -/

/-- `k ≤ a + b` with `a ≤ g` and `b ≤ h`. -/
@[logic] def part : N :=
  let k : N := free; let g : N := free; let h : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + b) &> atom!(a ≤ g) &> atom!(b ≤ h) &> Cleap.Std.add a b
#logic_graph part public k g h
#logic_neg_table part rules [guardAtom, letFree, valueClash, guardsClash]

/-- The same with a table that has no rule for guards that clash. -/
@[logic] def partBare : N :=
  let k : N := free; let g : N := free; let h : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + b) &> atom!(a ≤ g) &> atom!(b ≤ h) &> Cleap.Std.add a b
#logic_graph partBare public k g h
#logic_neg_table partBare rules [guardAtom, letFree]

/-- Two guards to share out, one inside the other's cases: `k ≤ a + b`, `k ≤ c + d` with `a + c ≤ h` and
`b + d ≤ h`, so there is no result where `2h < 2k`. -/
@[logic] def nested : N :=
  let k : N := free; let h : N := free
  let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(k ≤ a + b) &> atom!(k ≤ c + d) &> atom!(a + c ≤ h) &> atom!(b + d ≤ h) &> Cleap.Std.add a b
#logic_graph nested public k h
#logic_neg_table nested rules [guardAtom, letFree, guardsClash]

/-- `1 ≤ a + b`, where `c` and `d` push each other up by `a` and by `b`. In each case one of the two is at least 1.
A guard with a sum is no difference, but with that bound it gives one, which closes a cycle (step M10.1). -/
@[logic] def chase : N :=
  let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(1 ≤ a + b) &> atom!(c + a ≤ d) &> atom!(d + b ≤ c) &> Cleap.Std.add c d
#logic_graph chase
#logic_neg_table chase rules [guardAtom, letFree, guardsClash]

/-- An odd sum of two even numbers, `2c + 2d = 2k + 1`. -/
@[logic] def evens : N :=
  let k : N := free; let c : N := free; let d : N := free
  atom!(c + c + d + d = k + k + 1) &> Cleap.Std.add c d
#logic_graph evens public k
#logic_neg_table evens rules [guardAtom, letFree, guardsClash]

/-! ## A requested value (M9.3) -/

/-- The result bounds two others that share `k`: `k ≤ b + c` with `b ≤ a` and `c ≤ a`, and `a ≤ h`. -/
@[logic] def under : N :=
  let k : N := free; let h : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(k ≤ b + c) &> atom!(b ≤ a) &> atom!(c ≤ a) &> atom!(a ≤ h) &> a
#logic_graph under public k h
#logic_neg_table under rules [guardAtom, letFree, valueClash, guardsClash]

/-- `a` under `a ≤ 1`. -/
@[logic] def upTo : N :=
  let a : N := free
  atom!(a ≤ 1) &> a
#logic_graph upTo
#logic_neg_table upTo rules [guardAtom, letFree, valueGuard, guardsClash]

/-- `under` on one side of a choice; `r` on the other. -/
@[logic] def underOr : N :=
  let k : N := free; let r : N := free; let a : N := free; let b : N := free; let c : N := free
  (atom!(k ≤ b + c) &> atom!(b ≤ a) &> atom!(c ≤ a) &> atom!(a ≤ 9) &> a) <|> r
#logic_graph underOr public k r
#logic_neg_table underOr rules [guardAtom, letFree, alternatives]

/-- The default run of each query. -/
def runP : RunReport part.ctx part.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runB : RunReport partBare.ctx partBare.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runN : RunReport nested.ctx nested.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runC : RunReport chase.ctx chase.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runE : RunReport evens.ctx evens.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runU : RunReport under.ctx under.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runO : RunReport upTo.ctx upTo.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runA : RunReport underOr.ctx underOr.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M9Client
