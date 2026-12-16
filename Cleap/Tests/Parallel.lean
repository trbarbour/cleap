import Cleap.Tests.CapsuleCount
import KicsLean.Parallel

/-!
# Cleap.Tests.Parallel: parallel search, first slice (step C4)

doc/TASK-C4.md; `KicsLean/Parallel.lean`; doc/REVIEW-D23-25.md question 7; doc/REVIEW-39-53.md §5.

* `all_orders`: four workers, all 24 completion orders: the same counts, flags and node count,
  equal to the sequential round's (`parSearchAt_schedule` proves it for every order).
* `rows_parallel`: the five rows of REVIEW-39-53 §5 (1, 2, 1, 2, 4) through a parallel round.
* `starved`: the even split can starve a branch. The sequential round finishes, the parallel
  round at the same budget stops for budget and says so; twice the budget finishes, with the
  same counts as the sequential round.
* `shared_counter_depends_on_order`: the rejected alternative of D25, a budget counter shared by
  the workers in completion order, gives different answers for two orders.
* `tasks_eq`: the version with tasks computes the model.
-/

namespace Cleap.Tests.Parallel

open KicsLean (Result Schedule parSearchAt parRound parRoundTasks mergeAll searchAt bfs
  emptyResult workers runWorker prefixNodes recordAll Supply ID Program)
open Cleap.Tests.CapsuleCount (coin two shared constP)

/-! ## Helpers -/

/-- The runtime numeral `k`. -/
def natL : Nat → KicsLean.N.L
  | 0 => .zero
  | k + 1 => .succ (natL k)

/-- A choice `i` between `k` and `k + 1`. -/
def coinFrom (i : ID) (k : Nat) : KicsLean.N.L :=
  .choice i [0, 0] fun | 0 => natL k | 1 => natL (k + 1) | _ => .fail

/-- Three nested coins: the sum of three bits, eight leaves. -/
def three : Program KicsLean.N.L := fun _ s =>
  .choice (Supply.id (0 :: s)) [0, 0] fun
    | 0 => .choice (Supply.id (1 :: s)) [0, 0] fun
      | 0 => coinFrom (Supply.id (2 :: s)) 0
      | 1 => coinFrom (Supply.id (2 :: s)) 1
      | _ => .fail
    | 1 => .choice (Supply.id (1 :: s)) [0, 0] fun
      | 0 => coinFrom (Supply.id (2 :: s)) 1
      | 1 => coinFrom (Supply.id (2 :: s)) 2
      | _ => .fail
    | _ => .fail

/-- How many answers read as `v`, and how many in all. -/
def countN (r : Result KicsLean.N.L) (v : Nat) : Nat × Nat :=
  ((r.answers.map fun a => KicsLean.N.L.toNat? a.value).count (some v), r.answers.length)

/-- Counts of the values `0..3`, flags and node count. -/
def summary (r : Result KicsLean.N.L) : List (Nat × Nat) × KicsLean.Flags × Nat :=
  ((List.range 4).map (countN r), r.flags, r.nodes)

/-- All orderings of a list. -/
def insertAll {β : Type} (x : β) : List β → List (List β)
  | [] => [[x]]
  | y :: l => (x :: y :: l) :: (insertAll x l).map (y :: ·)

def perms {β : Type} : List β → List (List β)
  | [] => [[]]
  | x :: l => (perms l).flatMap (insertAll x)

/-! ## All completion orders -/

def t3 : KicsLean.N.L := three 1 Supply.root

/-- The four workers' results, in the order started. -/
def results3 : List (Result KicsLean.N.L) := (workers t3 2 100).map (runWorker t3)

def prefix3 : Result KicsLean.N.L := recordAll t3 (prefixNodes t3 2) emptyResult

theorem all_orders :
    (workers t3 2 100).length = 4 ∧ (perms results3).length = 24 ∧
    (perms results3).all (fun rs => summary (mergeAll prefix3 rs) == summary (searchAt three 1 100)) ∧
    summary (searchAt three 1 100) = ([(1, 8), (3, 8), (3, 8), (1, 8)], KicsLean.Flags.none, 15) := by
  decide +kernel

theorem reversed_eq :
    summary (parSearchAt three 1 2 100 Schedule.reversed) = summary (searchAt three 1 100) := by
  decide +kernel

/-! ## The table through a parallel round -/

/-- Counts of a pair value and the total, in a round over pairs. -/
def countP (r : Result Cleap.Tests.CapsuleCount.NP) (v : Nat × Nat) : Nat × Nat :=
  ((r.answers.map fun a => KicsLean.GroundRead.read a.value).count (some v), r.answers.length)

def countG (r : Result Cleap.Tests.N.L) (v : Nat) : Nat × Nat :=
  ((r.answers.map fun a => (KicsLean.N.L.toNat? a.value.toRef)).count (some v), r.answers.length)

theorem rows_parallel :
    countG (parSearchAt CapsuleCount.zeroR.run 4 1 100 Schedule.reversed) 0 = (1, 1) ∧
    countG (parSearchAt Exhibits.zero2.R.run 4 1 100 Schedule.reversed) 0 = (2, 2) ∧
    countG (parSearchAt CapsuleCount.unused.R.run 4 1 100 Schedule.reversed) 0 = (1, 1) ∧
    countP (parSearchAt shared.run 4 1 100 Schedule.reversed) (0, 0) = (1, 2) ∧
    countP (parSearchAt shared.run 4 1 100 Schedule.reversed) (1, 1) = (1, 2) ∧
    countP (parSearchAt two.run 4 1 100 Schedule.reversed) (0, 1) = (1, 4) ∧
    countP (parSearchAt two.run 4 1 100 Schedule.reversed) (1, 0) = (1, 4) := by
  decide +kernel

/-! ## A starved branch -/

/-- A lopsided tree: a two-level coin chain on the left (7 nodes), a leaf on the right. -/
def lopsided : Program KicsLean.N.L := fun _ s =>
  .choice (Supply.id (0 :: s)) [0, 0] fun
    | 0 => .choice (Supply.id (1 :: s)) [0, 0] fun
      | 0 => coinFrom (Supply.id (2 :: s)) 0
      | 1 => coinFrom (Supply.id (2 :: s)) 1
      | _ => .fail
    | 1 => natL 3
    | _ => .fail

/-- At budget 9 the sequential round finishes (9 nodes), but the even split gives the left
worker 4 of the 7 nodes it needs: the parallel round stops for budget and says so. At budget
18 it finishes with the sequential round's counts. -/
theorem starved :
    (searchAt lopsided 1 9).flags = KicsLean.Flags.none ∧
    (parSearchAt lopsided 1 1 9 Schedule.inOrder).flags.budgetCut = true ∧
    summary (parSearchAt lopsided 1 1 18 Schedule.inOrder) = summary (searchAt lopsided 1 9) := by
  decide +kernel

/-- A fork depth beyond the budget's reach: the prefix is refused after the levels the budget
covers, and the round is the sequential one. -/
theorem deep_fork_small_budget :
    KicsLean.prefixUpTo t3 2 30 [] [[]] = none ∧
    summary (parSearchAt three 1 30 2 Schedule.inOrder) = summary (searchAt three 1 2) := by
  decide +kernel

/-- A fork depth (1000) far past the depth of the tree (3): the prefix stops at the first empty
level. -/
theorem fork_below_tree :
    summary (parSearchAt three 1 1000 100 Schedule.inOrder) = summary (searchAt three 1 100) := by
  decide +kernel

/-! ## The rejected alternative: a shared budget counter -/

/-- Workers draw from one counter in the order they run. -/
def sharedRound (t : KicsLean.N.L) (budget : Nat) (ws : List KicsLean.DecisionMap) :
    Result KicsLean.N.L :=
  (ws.foldl (fun (acc : Nat × Result KicsLean.N.L) D =>
    let r := bfs t acc.1 [D] [] emptyResult
    (acc.1 - r.nodes, acc.2.merge r)) (budget, emptyResult)).2

def tl : KicsLean.N.L := lopsided 1 Supply.root

/-- At budget 7, left first: the left subtree's answers 0, 1, 1, 2, and no budget for the right.
Right first: the right answer 3, and the left worker runs out before the leaf 2. Both give four
answers, but different bags. -/
theorem shared_counter_depends_on_order :
    countN (sharedRound tl 7 (KicsLean.levels tl 1)) 3 = (0, 4) ∧
    countN (sharedRound tl 7 (KicsLean.levels tl 1)) 2 = (1, 4) ∧
    countN (sharedRound tl 7 (KicsLean.levels tl 1).reverse) 3 = (1, 4) ∧
    countN (sharedRound tl 7 (KicsLean.levels tl 1).reverse) 2 = (0, 4) := by
  decide +kernel

/-! ## Tasks -/

theorem tasks_eq :
    summary (parRoundTasks t3 2 100 Schedule.reversed) = summary (searchAt three 1 100) := by
  rw [KicsLean.parRoundTasks_eq]; decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.Parallel.all_orders' does not depend on any axioms -/
#guard_msgs in #print axioms all_orders

end Cleap.Tests.Parallel
