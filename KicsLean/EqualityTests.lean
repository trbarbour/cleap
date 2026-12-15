import KicsLean.Equality

/-!
# KicsLean.EqualityTests: differential tests of `=:=` against operand equality

The theorems of `KicsLean.Equality` are proved; these tests check that their statements are
not vacuous on generated inputs (REVIEW-3Y-2D-T2 §4.3): every operand pair of a small family,
in both orders, under every valuation of a small coherent family (`Valuation.ofRoots`). The
expected result is computed from the operands' untyped meanings alone, with no reference to
the unifier: `true` for equal values, failure for different values, and failure or a cut
(from a cut operand) otherwise. Each outcome kind occurs, which the counts pin.
-/

namespace KicsLean.EqualityTests

open N.L

/-- Root variables `r0`, `r1` and the choice ID `c`. -/
def r0 : ID := .prog [0]
def r1 : ID := .prog [1]
def c : ID := .prog [2]

/-- Ground numerals, plus the ill-typed `app 1 []`. -/
def num : Nat → GTerm
  | 0 => .app 0 []
  | k + 1 => .app 1 [num k]

def grounds : List GTerm := [num 0, num 1, num 2, .app 1 []]

/-- Operands: constructors, holes (a root, an argument hole), a shared choice, a guard that
needs `r0 = r1`, failure and a cut. -/
def leaves : List N.L :=
  [.zero, .hole r0, .hole r1, .hole (r0.child 0), .fail, .cut,
   .choice c [0, 0] (fun q => if q = 0 then .zero else .succ (.hole r1)),
   .guard (.prog [9]) (.bind [(r0, .alias r1)]) (.hole r0)]

def operands : List N.L := leaves ++ leaves.map .succ ++ [.succ (.succ (.hole r0))]

/-- Valuations: every assignment of `grounds` to `r0` and `r1`, and both branches of `c`. -/
def valuations : List Valuation :=
  grounds.flatMap fun g0 => grounds.flatMap fun g1 => [0, 1].map fun b =>
    Valuation.ofRoots fun p =>
      if p = [0] then g0 else if p = [1] then g1 else if p = [2] then .app b [] else .app 0 []

/-- The expected meaning of `a =:= b`, from the operands' meanings only. -/
def expected (ga gb : Sem GTerm) (r : Sem Bool) : Bool :=
  match ga, gb with
  | .value x, .value y => r == if x = y then .value Bool.true else .fail
  | .cut, _ | _, .cut => r == .fail || r == .cut
  | _, _ => r == .fail

/-- All results, as (agrees, result) pairs. -/
def results : List (Bool × Sem Bool) :=
  valuations.flatMap fun σ => operands.flatMap fun a => operands.map fun b =>
    let r := Bool.L.sem σ (unify [5] a b)
    (expected (gsem σ a) (gsem σ b) r, r)

-- Every case agrees with operand equality.
#guard results.all (·.1)
-- Non-vacuity: successes, failures and cuts all occur.
#guard (results.filter (·.2 == .value Bool.true)).length > 100
#guard (results.filter (·.2 == .fail)).length > 1000
#guard (results.filter (·.2 == .cut)).length > 100
#guard results.length = 8 * 17 * 17 * 4
-- `false` never occurs.
#guard results.all (·.2 != .value Bool.false)

/-! ## Booleans -/

def bleaves : List Bool.L :=
  [.false, .true, .hole r0, .hole r1, .fail, .cut,
   .choice c [0, 0] (fun q => if q = 0 then .false else .true),
   .guard (.prog [9]) (.bind [(r0, .alias r1)]) (.hole r0)]

def bgrounds : List GTerm := [.app 0 [], .app 1 [], .app 2 []]

def bvaluations : List Valuation :=
  bgrounds.flatMap fun g0 => bgrounds.flatMap fun g1 => [0, 1].map fun b =>
    Valuation.ofRoots fun p =>
      if p = [0] then g0 else if p = [1] then g1 else if p = [2] then .app b [] else .app 0 []

def bresults : List (Bool × Sem Bool) :=
  bvaluations.flatMap fun σ => bleaves.flatMap fun a => bleaves.map fun b =>
    let r := Bool.L.sem σ (unify [5] a b)
    (expected (Bool.L.gsem σ a) (Bool.L.gsem σ b) r, r)

#guard bresults.all (·.1)
#guard (bresults.filter (·.2 == .value Bool.true)).length > 50
#guard (bresults.filter (·.2 == .fail)).length > 50
#guard (bresults.filter (·.2 == .cut)).length > 50
#guard bresults.all (·.2 != .value Bool.false)
#guard bresults.length = 18 * 8 * 8

/-! ## Exact demand (REVIEW-19-22 §4.3)

The theorems allow failure or a cut when an operand is cut; these pin the current
left-to-right behaviour exactly, since it decides whether a round can be exhaustive. -/

def σ0 : Valuation := Valuation.ofRoots fun _ => .app 0 []

-- A constructor clash is seen before the cut field is inspected.
#guard Bool.L.sem σ0 (unify [5] N.L.zero (.succ .cut)) == .fail
-- Comparing the children needs the right child, which is cut.
#guard Bool.L.sem σ0 (unify [5] (N.L.succ .zero) (.succ .cut)) == .cut
-- The left operand ends evaluation first.
#guard Bool.L.sem σ0 (unify [5] N.L.fail .cut) == .fail
#guard Bool.L.sem σ0 (unify [5] N.L.cut .fail) == .cut

end KicsLean.EqualityTests
