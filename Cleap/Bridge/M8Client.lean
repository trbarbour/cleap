import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M8Client: "no result" through choices, differences, and a shared push (step M8)

doc/TASK-M8.md T1, T3, T4, T6. Every graph and reply comes through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M8Client

/-! ## "No result", for a query with choices (M8.1) -/

/-- The two sides fail for different reasons: `p ≤ a ≤ q` on the left can be met where `p ≤ q`; `a ≤ b` with
`b + 1 ≤ a` on the right never. -/
@[logic] def sides : N :=
  let p : N := free; let q : N := free; let a : N := free; let b : N := free
  (atom!(p ≤ a) &> atom!(a ≤ q) &> a) <|> (atom!(a ≤ b) &> atom!(b + 1 ≤ a) &> b)
#logic_graph sides public p q
#logic_neg_table sides rules [guardAtom, letFree, guardsClash, alternatives]

/-- The same query with a table that has no rule for choices. -/
@[logic] def sidesBare : N :=
  let p : N := free; let q : N := free; let a : N := free; let b : N := free
  (atom!(p ≤ a) &> atom!(a ≤ q) &> a) <|> (atom!(a ≤ b) &> atom!(b + 1 ≤ a) &> b)
#logic_graph sidesBare public p q
#logic_neg_table sidesBare rules [guardAtom, letFree, guardsClash]

/-- One choice, read by two guards: `a ≤ lo` and `lo + 1 ≤ a + 1` hold together at `a = lo`, but they are from
different sides. -/
@[logic] def readTwice : N :=
  let lo : N := free; let a : N := free; let c : N := a <|> N.succ a
  atom!(c ≤ lo) &> atom!(lo + 1 ≤ c) &> c
#logic_graph readTwice public lo
#logic_neg_table readTwice rules [guardAtom, letFree, alternatives]

/-- The right side's result is a case on `b`, which no reader of results takes, but its guards clash where
`q < p`. -/
@[logic] def unreadSide : N :=
  let p : N := free; let q : N := free; let a : N := free; let b : N := free
  (atom!(p ≤ a) &> atom!(a ≤ q) &> a) <|>
    (atom!(p ≤ b) &> atom!(b ≤ q) &> (match b with | .zero => a | .succ w => w))
#logic_graph unreadSide public p q
#logic_neg_table unreadSide rules [guardAtom, letFree, alternatives]

/-! ## Differences (M8.2) -/

/-- `a ≤ b ≤ a`: a cycle of weight zero, so there is a result. -/
@[logic] def level : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ b) &> atom!(b ≤ a) &> Cleap.Std.add a b
#logic_graph level public lo
#logic_neg_table level rules [guardAtom, letFree, guardsClash]

/-- A chain given in the wrong order, `lo ≤ d ≤ c ≤ b ≤ a ≤ hi`. -/
@[logic] def chain : N :=
  let lo : N := free; let hi : N := free
  let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(a ≤ hi) &> atom!(b ≤ a) &> atom!(c ≤ b) &> atom!(d ≤ c) &> atom!(lo ≤ d) &> a
#logic_graph chain public lo hi
#logic_neg_table chain rules [guardAtom, letFree, guardsClash]

/-- A cycle with a tail: `c` and `d` climb behind it. -/
@[logic] def tail : N :=
  let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(c ≤ d) &> atom!(b ≤ c) &> atom!(a ≤ b) &> atom!(b + 1 ≤ a) &> d
#logic_graph tail
#logic_neg_table tail rules [guardAtom, letFree, guardsClash]

/-! ## Two unknowns pushed up by one guard (M8.3) -/

/-- `k ≤ a + b` with both at most `h`. -/
@[logic] def shared : N :=
  let k : N := free; let h : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + b) &> atom!(a ≤ h) &> atom!(b ≤ h) &> Cleap.Std.add a b
#logic_graph shared public k h
#logic_neg_table shared rules [guardAtom, letFree, guardsClash]

/-- `k ≤ a + b` and `k ≤ b + c`, each at most `h`: one share, then another. -/
@[logic] def sharedTwice : N :=
  let k : N := free; let h : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(k ≤ a + b) &> atom!(k ≤ b + c) &> atom!(a ≤ h) &> atom!(b ≤ h) &> atom!(c ≤ h) &> Cleap.Std.add a c
#logic_graph sharedTwice public k h
#logic_neg_table sharedTwice rules [guardAtom, letFree, guardsClash]

/-- `k ≤ a + b + c`: three pushed up, which is not shared out; some raises are tried (step M11). -/
@[logic] def threeUp : N :=
  let k : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(k ≤ a + b + c) &> Cleap.Std.add a b
#logic_graph threeUp public k
#logic_neg_table threeUp rules [guardAtom, letFree, guardsClash]

/-- The default run of each query. -/
def runD : RunReport sides.ctx sides.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runN : RunReport sidesBare.ctx sidesBare.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runR : RunReport readTwice.ctx readTwice.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runU : RunReport unreadSide.ctx unreadSide.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runL : RunReport level.ctx level.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runC : RunReport chain.ctx chain.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runT : RunReport tail.ctx tail.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runS : RunReport shared.ctx shared.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runS2 : RunReport sharedTwice.ctx sharedTwice.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def run3 : RunReport threeUp.ctx threeUp.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M8Client
