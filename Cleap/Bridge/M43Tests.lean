import Cleap.Bridge.M21Client
import Cleap.Bridge.M43Order

/-!
# Cleap.Bridge.M43Tests: an order of elimination, found by looking ahead (step M43)

doc/TASK-LEAN-AFTER-625.md M43; doc/reports/REPORT-M43.md. In each system `a` is the first unknown, at the place 0, and it stays. The hidden ones are `t` at
1, `s` at 2 and `r` at 3. A guard is its coefficients, in the order of the unknowns, and its constant. An order names places among all unknowns.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop Reply
open Cleap.Bridge.M35Chain
open Cleap.Bridge.M43Order

namespace Cleap.Bridge.M43Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- The answer without its proofs. -/
inductive Said where
  | order (xs : List Nat) (places : List Nat) (out : List Row)
  | exhausted (unsupported wide : Nat)
  | links
  | places
  deriving DecidableEq, Repr

def told {limit n : Nat} {hidden : List Nat} {rs : List Row} : Answer limit n hidden rs → Said
  | .chain xs _ r _ => .order xs r.chain.places r.out
  | .exhausted u w => .exhausted u w
  | .links => .links
  | .places => .places

/-- What the search says, with the number of links that it tried. -/
def said (pol : Policy) (t : Reach) (n : Nat) (hidden : List Nat) (s : Guards) (limit : Nat := 100) (links : Nat := 100) : Said × Nat :=
  let (r, l) := find pol t limit links n hidden (rows n s)
  (told r, l)

/-- The order and the solution that is put back for the visible numbers `y`. -/
def lifted (pol : Policy) (n : Nat) (hidden : List Nat) (s : Guards) (y : List Nat) : Option (List Nat × List Nat) :=
  match (find pol .all 100 100 n hidden (rows n s)).1 with
  | .chain xs _ r _ => some (xs, r.chain.lift y)
  | _ => none

/-! ## An order that makes a two -/

/-- `s ≤ t`, `t + s ≤ a`, `s ≥ 1`, from step M35: with `t` out first, `2s ≤ a` appears. -/
def atLeastTwo : Guards := [([0, -1, 1], 0), ([-1, 1, 1], 0), ([0, 0, -1], 1)]

/-- **Greedy fails with both policies, and going back finds the order.** `t` comes first in the order that was given, and it also leaves fewer rows, 3
against 4. So the policy that looks at the rows is misled too. -/
theorem goes_back :
    said inOrder .one 3 [1, 2] atLeastTwo = (.exhausted 1 0, 1) ∧ said fewest .one 3 [1, 2] atLeastTwo = (.exhausted 1 0, 1) ∧
    said inOrder .all 3 [1, 2] atLeastTwo = (.order [2, 1] [2, 1] [([-1], 0), ([-1], 1), ([-1], 0), ([-1], 1), ([-1], 1), ([-1], 2)], 3) ∧
    said fewest .all 3 [1, 2] atLeastTwo = said inOrder .all 3 [1, 2] atLeastTwo :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `2s ≤ t`, `t ≤ s + a`, `s ≥ 1`: `s` can't go at the start, and it can once `t` is out. Looking at each moment is enough here, without going back. -/
def becomes : Guards := [([0, -1, 2], 0), ([-1, 1, -1], 0), ([0, 0, -1], 1)]

theorem looks_again : (said inOrder .one 3 [2, 1] becomes).1 = .order [1, 2] [1, 1] [([-1], 0), ([-1], 1), ([-2], 0)] := by decide +kernel

/-! ## Original places -/

/-- `t ≤ s`, `s ≤ r`, `r ≤ a`, `t ≥ 1`. -/
def climbs : Guards := [([0, 1, -1, 0], 0), ([0, 0, 1, -1], 0), ([-1, 0, 0, 1], 0), ([0, -1, 0, 0], 1)]

/-- **The order has original places, and the links have the places of their moment.** After `t` and `s` the unknown `r`, at 3 in the beginning, is the one at
1. The hidden unknowns may be given in any order. -/
theorem names_kept :
    said inOrder .one 4 [1, 2, 3] climbs = (.order [1, 2, 3] [1, 1, 1] [([-1], 0), ([-1], 0), ([-1], 0), ([-1], 1)], 3) ∧
    said inOrder .one 4 [2, 3, 1] climbs = (.order [2, 3, 1] [2, 2, 1] [([-1], 0), ([-1], 0), ([-1], 0), ([-1], 1)], 3) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **A place that isn't there or comes twice** is refused before anything is tried. -/
theorem wrong_places : said inOrder .all 3 [1, 3] atLeastTwo = (.places, 0) ∧ said inOrder .all 3 [1, 1] atLeastTwo = (.places, 0) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## The three ways to have no order -/

/-- `t` and `s` each between pairs of bounds from `a`, from step M35: 12 rows after `t`. -/
def grows : Guards :=
  [([1, -1, 0], 0), ([0, -1, -1], 1), ([0, -1, 1], 0), ([-1, 1, 0], 0), ([0, 1, 0], -5), ([0, 1, -1], -2)]

/-- **The limit on rows**: refused at 11 and found at 12, and the second number says that the rows were the reason. -/
theorem row_limit : said inOrder .all 3 [1] grows 11 = (.exhausted 0 1, 0) ∧ (said inOrder .all 3 [1] grows 12).1 matches .order [1] _ _ :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **The limit on links**: the search needs 3 of them, and with 2 it stops. That is no dead end. -/
theorem link_limit : said inOrder .all 3 [1, 2] atLeastTwo (links := 2) = (.links, 2) ∧ (said inOrder .all 3 [1, 2] atLeastTwo (links := 3)).1 matches .order .. :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- `2t ≤ s`, `s ≤ t + a`, `s ≤ 2t + 1`. -/
def never : Guards := [([0, 2, -1], 0), ([-1, -1, 1], 0), ([0, -2, 1], -1)]

/-- **A coefficient**: `t` can't go at the start, and after `s` it still has a two. No row limit was met, so no order works with any limit. -/
theorem never_found : said inOrder .all 3 [1, 2] never = (.exhausted 2 0, 1) ∧
    ∀ limit order, order.Perm [1, 2] → ¬ ∃ r, run limit 3 order (rows 3 never) = .ok r := by
  refine ⟨by decide +kernel, fun limit order hp => ?_⟩
  cases h : find inOrder .all 100 100 3 [1, 2] (rows 3 never) with
  | mk a l =>
    have ht : told a = .exhausted 2 0 := by
      have : told (find inOrder .all 100 100 3 [1, 2] (rows 3 never)).1 = .exhausted 2 0 := by decide +kernel
      rwa [h] at this
    cases a with
    | exhausted u w => cases ht; exact find_exhausted h (.inr rfl) hp
    | chain | links | places => cases ht

/-- **No order isn't no solution**: all zeros satisfy these rows. -/
theorem never_solvable : Holds (rows 3 never) [0, 0, 0] := by
  have : ∀ r ∈ rows 3 never, dot r.1 [0, 0, 0] + r.2 ≤ 0 := by decide +kernel
  exact this

/-- For `one` the same reply says less: only the first choice was followed, and `goes_back` has an order for these rows. -/
theorem greedy_isnt_all : (said fewest .one 3 [1, 2] atLeastTwo).1 = .exhausted 1 0 ∧ (said fewest .all 3 [1, 2] atLeastTwo).1 matches .order [2, 1] _ _ :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## The visible relation is one, the hidden numbers aren't -/

/-- `a ≤ t + s`, `t ≤ a`, `s ≤ a`, `a ≤ 3`, from step M35. -/
def shared : Guards := [([1, -1, -1], 0), ([-1, 1, 0], 0), ([-1, 0, 1], 0), ([1, 0, 0], -3)]

/-- **Another order puts other numbers back**: (3, 3, 0) and (3, 0, 3). Both are solutions, and both have the visible part 3. -/
theorem other_witness :
    lifted inOrder 3 [1, 2] shared [3] = some ([1, 2], [3, 3, 0]) ∧ lifted inOrder 3 [2, 1] shared [3] = some ([2, 1], [3, 0, 3]) ∧
    (∀ z ∈ [[3, 3, 0], [3, 0, 3]], ∀ r ∈ rows 3 shared, dot r.1 z + r.2 ≤ 0) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Why either will do**: whatever order was found, with whatever limit, the last rows allow the same visible numbers. -/
theorem same_values {limit limit' : Nat} {o o' : List Nat} (h : o.Perm [1, 2]) (h' : o'.Perm [1, 2]) {r r' : Result (rows 3 shared)}
    (hr : run limit 3 o (rows 3 shared) = .ok r) (hr' : run limit' 3 o' (rows 3 shared) = .ok r') (m : Nat) : Holds r.out [m] ↔ Holds r'.out [m] :=
  find_agree h h' hr hr' rfl

/-- **Back to the original term**: the order that the search found for `atLeastTwo` shows that 2 is a value and 1 isn't. -/
theorem term_values : Derives .nil (query 3 atLeastTwo) (.ofNat 2) ∧ ¬ Derives .nil (query 3 atLeastTwo) (.ofNat 1) := by
  have hn : (system (numIx .nil) 0 (query 3 atLeastTwo)).1 = 3 := by decide +kernel
  have hs : (run 100 (system (numIx .nil) 0 (query 3 atLeastTwo)).1 [2, 1] (rows 3 atLeastTwo)).map (fun r =>
      (r.out, r.chain.kept (system (numIx .nil) 0 (query 3 atLeastTwo)).1)) = .ok ([([-1], 0), ([-1], 1), ([-1], 0), ([-1], 1), ([-1], 1), ([-1], 2)], [0]) := by rfl
  cases hr : run 100 (system (numIx .nil) 0 (query 3 atLeastTwo)).1 [2, 1] (rows 3 atLeastTwo) with
  | error _ => rw [hr] at hs; cases hs
  | ok r =>
    rw [hr] at hs
    have ho : r.out = [([-1], 0), ([-1], 1), ([-1], 0), ([-1], 1), ([-1], 1), ([-1], 2)] := (Prod.mk.inj (Except.ok.inj hs)).1
    have hk : r.chain.kept (system (numIx .nil) 0 (query 3 atLeastTwo)).1 = [0] := (Prod.mk.inj (Except.ok.inj hs)).2
    have key := fun m => find_values (hidden := [1, 2]) (by decide +kernel) (.swap 1 2 []) hr (congrArg List.head? hk) (Total.ofNat m) (PairSound.num?_ofNat m)
    rw [ho, hn] at key
    refine ⟨(key 2).mpr ⟨[], rfl, ?_⟩, fun h => ?_⟩
    · have : ∀ r ∈ ([([-1], 0), ([-1], 1), ([-1], 0), ([-1], 1), ([-1], 1), ([-1], 2)] : List Row), dot r.1 [2] + r.2 ≤ 0 := by decide
      exact this
    · obtain ⟨ys, hl, h⟩ := (key 1).mp h
      cases List.eq_nil_of_length_eq_zero (Nat.succ.inj hl)
      exact absurd (h ([-1], 2) (by decide)) (by decide)

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M43Order.search_order' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms search_order
/--
info: 'Cleap.Bridge.M43Order.search_dead' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms search_dead
/--
info: 'Cleap.Bridge.M43Order.find_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms find_iff
/--
info: 'Cleap.Bridge.M43Order.find_agree' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms find_agree
/--
info: 'Cleap.Bridge.M43Order.find_solution' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms find_solution
/--
info: 'Cleap.Bridge.M43Order.find_exhausted' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms find_exhausted
/--
info: 'Cleap.Bridge.M43Order.find_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms find_values
/--
info: 'Cleap.Bridge.M43Tests.goes_back' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms goes_back
/--
info: 'Cleap.Bridge.M43Tests.never_found' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms never_found
/--
info: 'Cleap.Bridge.M43Tests.same_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms same_values
/--
info: 'Cleap.Bridge.M43Tests.term_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms term_values

end Cleap.Bridge.M43Tests
