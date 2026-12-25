import Cleap.Bridge.M21Client
import Cleap.Bridge.M45Lazy

/-!
# Cleap.Bridge.M45Tests: the cases of the remainders, one at a time (step M45)

doc/TASK-LEAN-AFTER-625.md M45; doc/reports/REPORT-M45.md. A guard is its coefficients, in the order of the unknowns, and its constant. The hidden unknown
`t` is the last one. A case is the remainders of the others.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Reply Stop
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M45Lazy

namespace Cleap.Bridge.M45Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- The reply without its proofs. -/
inductive Said where
  | point (y : List Nat)
  | excluded (cases : List (List Nat))
  | stopped (why : M45Lazy.Stop)
  deriving DecidableEq, Repr

/-- The last unknown taken out, and what the search says, with the number of cases it looked at. -/
def said (n : Nat) (s : Guards) (lim : Limits := {}) (d : Nat := 2) : Said × Nat :=
  let (r, w) := solve lim d n (n - 1) (rows n s)
  (match r with
    | .point y .. => .point y
    | .excluded _ _ es _ => .excluded (es.map (·.remainders))
    | .stopped why => .stopped why, w.cases)

/-! ## An exclusion needs every case -/

/-- `a = 2t` and `a = 2b + 1`: even and odd. Each row alone is harmless, and in fractions there are solutions. -/
def clash : Guards := [([1, 0, -2], 0), ([-1, 0, 2], 0), ([1, -2, 0], -1), ([-1, 2, 0], 1)]

def clashParts : Parts := ⟨[([1, -2], -1), ([-1, 2], 1)], [([1, 0], 0)], [([-1, 0], 0)]⟩

theorem clash_parts : takeOut 2 3 2 (rows 3 clash) = .ok clashParts := by rfl

/-- **The evidence as text**: four cases with one derivation each. Where `a` is even, its two rows clash after the rounding, and where it is odd the
condition on the remainder is false. The search isn't run to check it. -/
def clashProof : List Entry :=
  let even : M23Round.Derivation := ⟨[⟨.sum [(1, .row 0), (1, .row 1)], ([0, 0], 1)⟩], .line 0⟩
  let odd : M23Round.Derivation := ⟨[⟨.sum [(1, .row 3)], ([0, 0], 1)⟩], .line 0⟩
  [⟨[0, 0], even⟩, ⟨[0, 1], even⟩, ⟨[1, 0], odd⟩, ⟨[1, 1], odd⟩]

def judge (es : List Entry) : Option Fault := check 2 2 (needs 2 clashParts) es

theorem clash_checked : judge clashProof = none := by decide +kernel

/-- **The original term has no value.** -/
theorem clash_excl : Excl .nil (query 3 clash) := term_excl (d := 2) (i := 2) (p := clashParts) (by rfl) (es := clashProof) (by decide +kernel)

/-- The search makes the same evidence, and it needs all four cases. -/
theorem clash_found : said 3 clash = (.excluded (classes 2 2), 4) ∧
    (match (solve {} 2 3 2 (rows 3 clash)).1 with | .excluded _ _ es _ => es | _ => []) = clashProof := ⟨by decide +kernel, by decide +kernel⟩

/-- **The brief's first two faults.** A case taken away is missed at its place. With another one in its place, the number of entries is right and the evidence
is still refused. -/
theorem deleted : (List.range 4).map (fun j => judge (without j clashProof)) = (classes 2 2).map (some <| .missing ·) := by decide +kernel

theorem duplicated : (List.range 3).map (fun j => judge (clashProof.set j (clashProof.getD 3 ⟨[], ⟨[], .row 0⟩⟩))) =
    [some (.missing [0, 0]), some (.missing [0, 1]), some (.missing [1, 0])] ∧ judge (clashProof.set 3 (clashProof.getD 0 ⟨[], ⟨[], .row 0⟩⟩)) = some (.missing [1, 1]) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- An entry too many, the cases in another order, and no entries. -/
theorem misplaced : judge (clashProof ++ clashProof.take 1) = some (.extra 1) ∧ judge clashProof.reverse = some (.missing [0, 0]) ∧
    judge [] = some (.missing [0, 0]) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A derivation moved to another case** is refused there: the first case has the row of an even `a`, and the derivation for an odd one doesn't fit. -/
theorem moved : (match judge (clashProof.set 0 ⟨[0, 0], (clashProof.getD 3 ⟨[], ⟨[], .row 0⟩⟩).proof⟩) with
    | some (.wrong c _) => some c | _ => none) = some [0, 0] := by decide +kernel

/-- The divisor 0 has no cases, so it would excuse all evidence. It is refused. -/
theorem no_divisor : check 0 2 [] [] = some .divisorZero ∧ classes 0 2 = [] := ⟨by rfl, by rfl⟩

/-! ## The number of entries says nothing -/

/-- `a = 2t` and `a = 2`: the case of the remainder 0 has the solution. -/
def one : Guards := [([1, -2], 0), ([-1, 2], 0), ([1, 0], -2), ([-1, 0], 2)]

def oneParts : Parts := ⟨[([1], -2), ([-1], 2)], [([1], 0)], [([-1], 0)]⟩

/-- The only case that can be excluded. -/
def oneOdd : Entry := ⟨[1], ⟨[⟨.sum [(1, .row 3)], ([0], 1)⟩], .line 0⟩⟩

/-- **A judge that counts is wrong**: this entry twice makes two accepted derivations for two cases, and `a = 2` is a solution. The check refuses, with the
case that is missing. -/
theorem counting_fails : let es := [oneOdd, oneOdd]
    es.length = 2 ^ 1 ∧ (∀ e ∈ es, e.Good 2 1 (needs 2 oneParts)) ∧ AllHold 2 (needs 2 oneParts) [2] ∧ check 2 1 (needs 2 oneParts) es = some (.missing [0]) :=
  ⟨by decide, List.forall_mem_cons.mpr ⟨show M23Round.check _ _ _ = none by decide +kernel, List.forall_mem_cons.mpr
    ⟨show M23Round.check _ _ _ = none by decide +kernel, nofun⟩⟩, by decide +kernel, by decide +kernel⟩

/-- **One accepted entry excludes its own case and no more**: no odd `a`. This is no answer about the term. -/
theorem one_odd (a : Nat) (h : a % 2 = 1) : ¬ AllHold 2 (needs 2 oneParts) [a] :=
  class_sound (n := 1) Nat.two_pos (e := oneOdd) (show M23Round.check _ _ _ = none by decide +kernel) (by rw [List.map_cons, List.map_nil, h]; rfl)

/-! ## A point needs one case -/

/-- **The point is one of the original rows**, with the hidden number: `a = 2`, `t = 1`. The other case isn't looked at. -/
theorem one_found : said 2 one = (.point [2, 1], 1) ∧ Holds (rows 2 one) [2, 1] := ⟨by decide +kernel, by decide +kernel⟩

/-- So the original term has a value. -/
theorem one_result : ∃ v, Total v ∧ Derives .nil (query 2 one) v :=
  solve_result (d := 2) (i := 1) (r := (solve {} 2 2 1 (rows 2 one)).1) (by decide +kernel) (by decide +kernel)

/-- `a = 2t + 1` and `b = a + 1`: the third case of four is the first with a solution, and the fourth isn't looked at. -/
theorem third : said 3 [([1, 0, -2], -1), ([-1, 0, 2], 1), ([1, -1, 0], 1), ([-1, 1, 0], -1)] = (.point [1, 2, 0], 3) := by decide +kernel

/-! ## Limits -/

/-- **The brief's third fault: the limit just before the end.** After three of four excluded cases there is no answer. The limit on the work is another:
two steps of the simplex method are done in the first two cases, and with 2 allowed the third isn't begun. -/
theorem cut : said 3 clash { cases := 3 } = (.stopped (.cases .cases), 3) ∧ said 3 clash { cases := 4 } = (.excluded (classes 2 2), 4) ∧
    said 3 clash { work := 2 } = (.stopped (.cases .work), 2) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **One case without an answer is enough to have none**, and the first such case is named. -/
theorem undecided : said 3 clash { one := { rounds := 0 } } = (.stopped (.cases (.open [0, 0] .rounds)), 4) := by decide +kernel

/-- **A case without an answer doesn't hide the point of a later one.** Without a step of the simplex method the even case of `a = 2t + 1` stays open, and
the odd one has a point at once. -/
theorem later : let lim : Limits := { one := { pivots := 0 } }
    said 2 [([1, -2], -1), ([-1, 2], 1)] lim = (.point [1, 0], 2) ∧
    said 2 [([1, -2], -1), ([-1, 2], 1), ([1, 0], 0)] lim = (.stopped (.cases (.open [0] .pivots)), 2) := ⟨by decide +kernel, by decide +kernel⟩

/-- **Refused before the first case**: `10⁹` remainders for each of two unknowns, and 2 for each of 60. The number of cases isn't computed beyond the limit. -/
def far : Guards := [([1, 0, -1000000000], 0), ([-1, 0, 1000000000], 0), ([1, -1, 0], -1), ([-1, 1, 0], 1), ([0, 1, 0], -1), ([0, -1, 0], 1)]

def many : Guards := [(1 :: List.replicate 59 0 ++ [-2], 0), (-1 :: List.replicate 59 0 ++ [2], 0), (1 :: -2 :: List.replicate 59 0, -1),
  (-1 :: 2 :: List.replicate 59 0, 1)]

theorem refused_early : said 3 far { whole := true } 1000000000 = (.stopped (.cases .tooMany), 0) ∧
    said 61 many { whole := true } = (.stopped (.cases .tooMany), 0) ∧ product (10 ^ 9) 256 1000 = none := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Without `whole` the search looks for a point among the first cases and stops at the limit. Nothing is made for the others. -/
theorem stopped_late : said 3 far { cases := 5 } 1000000000 = (.stopped (.cases .cases), 5) := by decide +kernel

/-- **A point may come out where no exclusion could**: with `a = 2t` alone the first of `2 ^ 60` cases has it. -/
theorem first_of_many : said 61 (many.take 2) = (.point (List.replicate 61 0), 1) := by decide +kernel

/-- **A large coefficient is refused too**, before step M30's finder makes a list of that length. The divisor doesn't count: `far` has it beside
coefficients of 1. -/
theorem large : said 2 [([5000, -2], -1), ([-5000, 2], 1)] = (.stopped (.cases (.tooLarge 5000)), 0) := by decide +kernel

/-- The cap itself is allowed, and one below isn't. -/
theorem at_cap : product 2 256 8 = some 256 ∧ product 2 255 8 = none ∧ product 3 0 0 = none := ⟨by decide, by decide, by decide⟩

/-- No unknown is left: one case with no remainders. -/
theorem alone : said 1 [([-2], 3), ([2], -3)] = (.excluded [[]], 1) ∧ said 1 [([-2], 3)] = (.point [2], 1) := ⟨by decide +kernel, by decide +kernel⟩

/-- **Mixed coefficients are refused by step M36**, and nothing is said. This step doesn't scale rows. -/
theorem mixed : said 2 [([1, -2], 0), ([-1, 1], 0)] = (.stopped (.takeOut (.unsupported ⟨1, 1⟩)), 0) := by decide +kernel


/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M45Lazy.walk_eq' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms M45Lazy.walk_eq
/--
info: 'Cleap.Bridge.M45Lazy.check_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M45Lazy.check_iff
/--
info: 'Cleap.Bridge.M45Lazy.check_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M45Lazy.check_sound
/--
info: 'Cleap.Bridge.M45Lazy.class_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M45Lazy.class_sound
/--
info: 'Cleap.Bridge.M45Lazy.caseRows_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M45Lazy.caseRows_iff
/--
info: 'Cleap.Bridge.M45Lazy.product_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms M45Lazy.product_iff
/--
info: 'Cleap.Bridge.M45Lazy.Reply.unsolvable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M45Lazy.Reply.unsolvable
/--
info: 'Cleap.Bridge.M45Lazy.Reply.solvable' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M45Lazy.Reply.solvable
/--
info: 'Cleap.Bridge.M45Lazy.term_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M45Lazy.term_excl
/--
info: 'Cleap.Bridge.M45Lazy.solve_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M45Lazy.solve_result
/--
info: 'Cleap.Bridge.M45Tests.clash_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms clash_excl
/--
info: 'Cleap.Bridge.M45Tests.counting_fails' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms counting_fails
/--
info: 'Cleap.Bridge.M45Tests.one_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms one_result

end Cleap.Bridge.M45Tests
