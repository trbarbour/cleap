import Cleap.Bridge.M21Client
import Cleap.Bridge.M45Lazy
import Cleap.Bridge.M61Partial

/-!
# Cleap.Bridge.M61Tests: some remainders fixed, the others left open (step M61)

doc/TASK-LEAN-AFTER-692.md M61; doc/reports/REPORT-M61.md. A guard is its coefficients, in the order of the unknowns, and its constant. The hidden unknown
`t` is the last one. A class is shown as a list with the remainder of each other unknown, or `none` where it is open.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Reply Stop
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale
open Cleap.Bridge.M61Partial

namespace Cleap.Bridge.M61Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- The reply without its proofs: for an exclusion the classes of the leaves. -/
inductive Said where
  | point (y : List Nat)
  | excluded (leaves : List Class)
  | stopped (why : M61Partial.Stop)
  deriving DecidableEq, Repr

/-- The last unknown taken out, and what the search says, with the number of classes it looked at. -/
def said (n : Nat) (s : Guards) (lim : M61Partial.Limits := {}) : Said × Nat :=
  let (r, w) := solve lim n (n - 1) (rows n s)
  (match r with
    | .point y .. => .point y
    | .excluded _ _ t _ => .excluded (t.classes (List.replicate (n - 1) none))
    | .stopped why => .stopped why, w.classes)

/-! ## A tree with two leaves for four cases -/

/-- `a = 2t` and `a = 2b + 1`: even and odd, as in step M45. -/
def clash : Guards := [([1, 0, -2], 0), ([-1, 0, 2], 0), ([1, -2, 0], -1), ([-1, 2, 0], 1)]

def clashLeft : Left := ⟨2, ⟨[([1, -2], -1), ([-1, 2], 1)], [([1, 0], 0)], [([-1, 0], 0)]⟩⟩

theorem clash_left : takeOutAny 3 2 (rows 3 clash) = .ok clashLeft := by rfl

def even : Tree := .leaf ⟨[⟨.sum [(1, .row 0), (1, .row 1)], ([0, 0], 1)⟩], .line 0⟩
def odd : Tree := .leaf ⟨[⟨.sum [(1, .row 3)], ([0, 0], 2)⟩], .line 0⟩

/-- **The certificate as text.** Only the remainder of `a` is fixed. The search isn't run to check it. -/
def clashTree : Tree := .branch 0 (.cons 0 even (.cons 1 odd .nil))

def judge (t : Tree) : Option Fault := check 2 2 clashLeft.needs t

theorem clash_checked : judge clashTree = none := by decide +kernel

/-- **The original term has no value.** -/
theorem clash_excl : Excl .nil (query 3 clash) := term_excl (i := 2) (l := clashLeft) (by rfl) (t := clashTree) (by decide +kernel)

/-- The search finds a tree with these leaves. It looks at three classes, and step M45 at four cases. -/
theorem clash_found : said 3 clash = (.excluded [[some 0, none], [some 1, none]], 3) ∧ (M45Lazy.cover {} 2 2 clashLeft.needs).2.cases = 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **No derivation excludes all remainders together.** The rows with nothing fixed have the solution `a = 1`, `b = 0`, which isn't one of the needs. -/
theorem no_common (D : Derivation) : judge (.leaf D) ≠ none := fun h => by
  have h : M23Round.check 2 (partRows 2 [none, none] clashLeft.needs) D = none := by
    unfold judge check at h
    rw [ite_eq_right (by decide)] at h
    exact Option.map_eq_none_iff.mp (by rw [checkTree] at h; exact h)
  exact M23Round.check_sound h (y := [1, 0]) (consOf_holds.mpr (by decide +kernel))

/-- **The unknown that is open may be any number.** One leaf excludes all odd `a`, for each `b`. -/
theorem odd_any (a b : Nat) (h : a % 2 = 1) : ¬ AllHold 2 clashLeft.needs [a, b] :=
  leaf_sound (n := 2) (κ := [some 1, none]) (D := ⟨[⟨.sum [(1, .row 3)], ([0, 0], 2)⟩], .line 0⟩) Nat.two_pos (by decide +kernel) ⟨h, trivial⟩

/-- **Each pair is in exactly one leaf**, for each `a` and `b`. -/
theorem clash_once (a b : Nat) : times 2 [a, b] (clashTree.classes [none, none]) = 1 := one_leaf (y := [a, b]) (qs := clashLeft.needs) (show judge clashTree = none by decide +kernel)

/-! ## Broken certificates -/

/-- **A child is missing**: the first, the last, or both. The fault names the class, the unknown and the remainder. -/
theorem deleted : judge (.branch 0 (.cons 1 odd .nil)) = some (.missing [none, none] 0 0) ∧ judge (.branch 0 (.cons 0 even .nil)) = some (.missing [none, none] 0 1) ∧
    judge (.branch 0 .nil) = some (.missing [none, none] 0 0) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A label twice.** The number of children is right, and the tree is refused. -/
theorem duplicated : judge (.branch 0 (.cons 1 odd (.cons 1 odd .nil))) = some (.missing [none, none] 0 0) ∧
    judge (.branch 0 (.cons 0 even (.cons 0 even .nil))) = some (.missing [none, none] 0 1) := ⟨by decide +kernel, by decide +kernel⟩

/-- One child too many, and the children in another order. -/
theorem misplaced : judge (.branch 0 (.cons 0 even (.cons 1 odd (.cons 2 odd .nil)))) = some (.extra [none, none] 0) ∧
    judge (.branch 0 (.cons 1 odd (.cons 0 even .nil))) = some (.missing [none, none] 0 0) := ⟨by decide +kernel, by decide +kernel⟩

/-- The class of the first fault, where a derivation is refused. -/
def wrongAt (t : Tree) : Option Class := match judge t with
  | some (.wrong κ _) => some κ
  | _ => none

/-- **A derivation under the wrong label**, and a split of the unknown that doesn't matter: the derivation for even `a` is refused at the class where only `b` is known. -/
theorem moved : wrongAt (.branch 0 (.cons 0 even (.cons 1 even .nil))) = some [some 1, none] ∧
    wrongAt (.branch 1 (.cons 0 odd (.cons 1 odd .nil))) = some [none, some 0] := ⟨by decide +kernel, by decide +kernel⟩

/-- The same unknown twice on a way, or one that isn't there. -/
theorem no_unknown : judge (.branch 0 (.cons 0 (.branch 0 (.cons 0 even (.cons 1 even .nil))) (.cons 1 odd .nil))) = some (.unknown [some 0, none] 0) ∧
    judge (.branch 2 (.cons 0 even (.cons 1 odd .nil))) = some (.unknown [none, none] 2) := ⟨by decide +kernel, by decide +kernel⟩

/-- **More splits than needed are allowed**: `b` first, and `a` below each of its remainders. -/
theorem longer : let below : Tree := .branch 0 (.cons 0 even (.cons 1 odd .nil))
    judge (.branch 1 (.cons 0 below (.cons 1 below .nil))) = none := by decide +kernel

/-- The divisor 0 has no remainders, so a branching without children would pass. It is refused. -/
theorem no_divisor : check 0 1 [.row ([0], 0)] (.branch 0 .nil) = some .divisorZero ∧ checkTree 0 1 [.row ([0], 0)] [none] (.branch 0 .nil) = none :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **A judge that counts is wrong.** `a = 2t` and `a = 2`: the derivation for an odd `a` is right, two of them make two children, and `a = 2` is a solution. -/
def oneNeeds : List Need := [.row ([1], -2), .row ([-1], 2), .parity ([1], 0) ([-1], 0)]

theorem counting_fails : let leaf : Tree := .leaf ⟨[⟨.sum [(1, .row 2)], ([0], 2)⟩], .line 0⟩
    checkTree 2 1 oneNeeds [some 1] leaf = none ∧ AllHold 2 oneNeeds [2] ∧ check 2 1 oneNeeds (.branch 0 (.cons 1 leaf (.cons 1 leaf .nil))) = some (.missing [none] 0 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Only where it is needed -/

/-- `a + b = 2t`, `a = 2c` and `b = 2e + 1`, with `t` last: **the remainder of `b` is fixed only where `a` is even.** `c` and `e` stay open. Three leaves, for sixteen cases. -/
def deeper : Guards := [([1, 1, 0, 0, -2], 0), ([-1, -1, 0, 0, 2], 0), ([1, 0, -2, 0, 0], 0), ([-1, 0, 2, 0, 0], 0), ([0, 1, 0, -2, 0], -1), ([0, -1, 0, 2, 0], 1)]

theorem deeper_found : said 5 deeper = (.excluded [[some 0, some 0, none, none], [some 0, some 1, none, none], [some 1, none, none, none]], 5) := by decide +kernel

/-- **`2b + 1 = 4t`: one leaf with nothing fixed.** All coefficients are even, so each bound is rounded to the next even number. -/
theorem half : said 2 [([2, -4], 1), ([-2, 4], -1)] = (.excluded [[none]], 1) := by decide +kernel

/-- Unknowns that say nothing about the condition don't make the tree larger: `clash` with 58 more, each at most the next. There are `2 ^ 60` cases. -/
def padded : Guards := clash.map (fun r => (r.1.take 2 ++ List.replicate 58 0 ++ r.1.drop 2, r.2)) ++
  (List.range 3).map fun j => (List.replicate (2 + j) 0 ++ [1, -1] ++ List.replicate (57 - j) 0, 0)

theorem padded_found : said 61 padded = (.excluded [some 0 :: List.replicate 59 none, some 1 :: List.replicate 59 none], 3) := by decide +kernel

/-! ## A point ends the search -/

/-- `a = 2t + 1` and `b = a + 1`: the point is found with nothing fixed, and it is one of the original rows. Step M45 looks at three cases. -/
def early : Guards := [([1, 0, -2], -1), ([-1, 0, 2], 1), ([1, -1, 0], 1), ([-1, 1, 0], -1)]

theorem early_found : said 3 early = (.point [1, 2, 0], 1) ∧ Holds (rows 3 early) [1, 2, 0] := ⟨by decide +kernel, by decide +kernel⟩

/-- So the original term has a value. -/
theorem early_result : ∃ v, Total v ∧ Derives .nil (query 3 early) v :=
  solve_result (i := 2) (r := (solve {} 3 2 (rows 3 early)).1) (by decide +kernel) (by decide +kernel)

/-- **Mixed coefficients**: `a = 2t` and `b = 3t`, with remainders by 6. With `a = 1` nothing has to be fixed, and with `a ≥ 1` the class of the multiples of 6 has a point. -/
def mixed (more : Guards) : Guards := [([1, 0, -2], 0), ([-1, 0, 2], 0), ([0, -1, 3], 0), ([0, 1, -3], 0)] ++ more

theorem mixed_found : said 3 (mixed [([1, 0, 0], -1), ([-1, 0, 0], 1)]) = (.excluded [[none, none]], 1) ∧ said 3 (mixed [([-1, 0, 0], 1)]) = (.point [6, 9, 3], 2) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## Limits -/

/-- **Interrupted in the middle of the tree**: after the first of two children there is no answer, and the reply isn't an exclusion. The limit on the work is another. -/
theorem cut : said 3 clash { classes := 1 } = (.stopped (.search .classes), 1) ∧ said 3 clash { classes := 2 } = (.stopped (.search .classes), 2) ∧
    said 3 clash { work := 2 } = (.stopped (.search .work), 2) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A class where the finder gives up** is split, and a full class where it gives up leaves the question open, with its name. -/
theorem undecided : said 3 clash { one := { rounds := 0 } } = (.stopped (.search (.open [some 0, some 0] (.finder .rounds))), 7) := by decide +kernel

/-- **A class with a large coefficient** isn't given to the finder. It is split instead. For `3t = 5000a + 1` the large coefficients cancel, and a point is found in the
class of the remainder 2. Where they don't cancel, the question stays open. -/
theorem large : said 2 [([5000, -3], -1), ([-5000, 3], 1)] = (.point [2, 3333], 4) ∧ said 3 [([5000, 1, -2], 1), ([-6001, 0, 2], 0)] =
    (.stopped (.search (.open [some 0, some 0] (.tooLarge 1001))), 7) := ⟨by decide +kernel, by decide +kernel⟩

/-- A large magnitude makes many children, and the limit ends the search among them: `a = 10⁹ t`, `a + 1 = b` and `b = 1`, with `a` below `b`. -/
theorem far : said 3 [([1, 0, -1000000000], 1), ([-1, 0, 1000000000], -1), ([1, -1, 0], 0), ([-1, 1, 0], 0), ([0, 1, 0], -7)] { classes := 5 } =
    (.stopped (.search .classes), 5) := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M61Partial.partRow_holds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M61Partial.partRow_holds
/--
info: 'Cleap.Bridge.M61Partial.partRow_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M61Partial.partRow_exact
/--
info: 'Cleap.Bridge.M61Partial.leaf_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M61Partial.leaf_sound
/--
info: 'Cleap.Bridge.M61Partial.check_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M61Partial.check_sound
/--
info: 'Cleap.Bridge.M61Partial.one_leaf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M61Partial.one_leaf
/--
info: 'Cleap.Bridge.M61Partial.due_of_fail' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M61Partial.due_of_fail
/--
info: 'Cleap.Bridge.M61Partial.rows_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M61Partial.rows_sound
/--
info: 'Cleap.Bridge.M61Partial.Reply.unsolvable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M61Partial.Reply.unsolvable
/--
info: 'Cleap.Bridge.M61Partial.Reply.solvable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M61Partial.Reply.solvable
/--
info: 'Cleap.Bridge.M61Partial.term_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M61Partial.term_excl
/--
info: 'Cleap.Bridge.M61Partial.solve_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M61Partial.solve_result
/--
info: 'Cleap.Bridge.M61Tests.clash_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms clash_excl
/--
info: 'Cleap.Bridge.M61Tests.no_common' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms no_common
/--
info: 'Cleap.Bridge.M61Tests.odd_any' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms odd_any
/--
info: 'Cleap.Bridge.M61Tests.clash_once' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms clash_once
/--
info: 'Cleap.Bridge.M61Tests.early_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms early_result
/--
info: 'Cleap.Bridge.M61Tests.counting_fails' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms counting_fails

end Cleap.Bridge.M61Tests
