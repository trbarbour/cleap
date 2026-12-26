import Cleap.Bridge.M97Rounds

/-!
# Cleap.Bridge.M97Tests: a larger restart, cuts, sums and rounds without a pivot (step M97)

doc/TASK-LEAN-AFTER-867.md M97; doc/reports/REPORT-M97.md. The kernel runs the finders here. Step M76's meter is only used to look at the tables.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (State Tab Limits start cuts Reply)
open Cleap.Bridge.M57Bits (Op)
open Cleap.Bridge.M76Loop (Meter Event initial)
open Cleap.Bridge.M97Facts Cleap.Bridge.M97Rounds

namespace Cleap.Bridge.M97Tests

def largest (t : Tab) : Nat := (M57Bits.Tab.all t).foldl (fun m z => max m z.natAbs) 0

/-- For each round, the last one first: the largest number of its first table, that of all its tables, and its pivots. -/
def rounds (n : Nat) (gs : List Con) : List (Nat × Nat × Nat) :=
  let es := M76Loop.notes (M76Loop.find (Meter.all 1000) [] {} n gs)
  es.foldr (init := []) fun e rs => match e, rs with
    | .start t, rs => (largest t, largest t, 0) :: rs
    | .op (.pivot t p q), (a, b, k) :: rs => (a, max b (largest (t.pivot p q)), k + 1) :: rs
    | .op _, rs => rs

/-! ## A restart can begin larger than the round before began -/

/-- `3 a ≤ 1`, `3 ≤ 2 a + 3 b` and `b ≤ 3 a + 3`. -/
def small : List Con := [⟨0, [3, 0], -1⟩, ⟨1, [-2, -3], 3⟩, ⟨2, [-3, 1], -3⟩]

/-- **The first tables aren't monotone.** The second one has a 4, and the guards have no number above 3. But the first round's tables went up to 29. -/
theorem grows : rounds 2 small = [(4, 29, 3), (3, 29, 5)] := by decide +kernel

/-- One round of steps M30 and M41 on the guards: the facts of the next round, and the largest number in each table that facts come from. The search for a point is left out. -/
def round (n : Nat) (gs : List Con) (dirs : List M41Pair.Direction) : Option (Nat × List Nat) :=
  match (start n (initial gs).facts).settle 1000 with
  | (.reached t, k) => match M30Bound.bounds n gs 60 (List.range n) k t (initial gs) with
    | (.inr st₁, k') => match M41Pair.sums n gs 60 dirs k' t st₁ with
      | (.inr st₂, _) => some (peak (start n ((cuts (initial gs).facts).foldl (fun st (parts, d) => st.add n gs 60 parts fun _ => d) st₂).facts), (made n dirs (initial gs).facts t k k').map peak)
      | _ => none
    | _ => none
  | _ => none

/-- **`next_peak` at work**: step M30's round, and step M41's with the sums `a + b` and `a - b`. The next first table has a 4. The tables that facts come from have more, but for the
first one. -/
theorem round_small :
    round 2 small [] = some (4, [3, 29, 29]) ∧ round 2 small [[(1, 0), (1, 1)], [(1, 0), (-1, 1)]] = some (4, [3, 29, 29, 29, 29]) := by decide +kernel

/-! ## A new objective -/

/-- `a ≤ 5` and `b ≤ 5`. -/
def box : State := initial [⟨0, [1, 0], -5⟩, ⟨1, [0, 1], -5⟩]

/-- The table with `a = 5` and `b = 5`. -/
def corner : Tab := ((start 2 box.facts).pivot ⟨.row 0, [1, 0], 5⟩ 0).pivot ⟨.row 1, [0, 1], 5⟩ 1

/-- **A sum is the other operation that can go above an old maximum**: `a + b` has the constant 10, and all tables before it have at most 5. -/
theorem sum_above : largest (start 2 box.facts) = 5 ∧ largest corner = 5 ∧
    largest { corner with eqns := corner.eqns ++ [M41Pair.objective 2 corner [(1, 0), (1, 1)]] } = 10 := by decide +kernel

/-- The fact that comes from it is `a + b ≤ 10`. So the next first table has the 10 too, and no more. -/
theorem sum_fact :
    let u : Tab := { corner with eqns := corner.eqns ++ [M41Pair.objective 2 corner [(1, 0), (1, 1)]] }
    (box.add 2 [⟨0, [1, 0], -5⟩, ⟨1, [0, 1], -5⟩] 60 (M30Bound.lowest (u.parts (M41Pair.objective 2 corner [(1, 0), (1, 1)]))) M41Pair.common).facts =
      box.facts ++ [(.line 0, ([1, 1], -10))] := by decide +kernel

/-! ## Cuts -/

/-- The facts that one cut adds to a state with one guard, and the lines that it needs. -/
def cut (r : Row) (d : Nat) : List Row × List Row :=
  let gs : List Con := [⟨0, r.1, r.2⟩]
  let st := ((cuts (initial gs).facts).filter (·.2 = d)).foldl (fun st (parts, d) => st.add r.1.length gs 60 parts fun _ => d) (initial gs)
  (st.facts.map (·.2), st.lines.map (·.says))

/-- **An exact cut**: 2 divides `4 a + 2 b`, so one line is enough. All numbers get smaller. -/
theorem exact_cut : cut ([4, 2], -7) 2 = ([([4, 2], -7), ([2, 1], -3)], [([2, 1], -3)]) := by decide +kernel

/-- **A cut with a remainder** goes through a line with a larger number: from `-7 a - 7 ≤ 0` and the divisor 4 comes `-8 a - 7 ≤ 0`, and then `-2 a - 1 ≤ 0`. The fact is smaller
again. The next first table is made from facts, so it never has the 8. -/
theorem cut_line : cut ([-7], -7) 4 = ([([-7], -7), ([-2], -1)], [([-8], -7), ([-2], -1)]) := by decide +kernel

/-! ## Rounds without a pivot, and without a new fact -/

/-- `a ≤ 5`: the corner 0 is an answer. A round without a pivot ends the run like this. -/
theorem no_pivot : rounds 1 [⟨0, [1], -5⟩] = [(5, 5, 0)] := by decide +kernel

/-- `1 ≤ 0`, whatever `a` is: a refusal without a pivot ends the run too. -/
theorem no_pivot_refused : rounds 1 [⟨0, [0], 1⟩] = [(1, 1, 0)] ∧ (M30Bound.find {} 1 [⟨0, [0], 1⟩]).1.excludes = true := by decide +kernel

def stop? {n : Nat} {gs : List Con} : Reply n gs → Option M30Bound.Stop
  | .stopped w => some w
  | _ => none

/-- Step M30's request `solvable`. -/
def idle : List Con := [⟨0, [-2, 1, 2], 8⟩, ⟨1, [1, -2, -1], 0⟩, ⟨2, [-3, -1, 1], -4⟩]

/-- **A round that finds nothing new isn't followed by another one.** With one round fewer allowed the run stops for want of rounds, so its last round did begin. That one adds no
fact, and the finder says `closed` in place of beginning with the same table again. -/
theorem nothing_new :
    let used := (M30Bound.find {} 3 idle).2.rounds
    stop? (M30Bound.find {} 3 idle).1 = some .closed ∧ stop? (M30Bound.find { rounds := used - 1 } 3 idle).1 = some .rounds := by decide +kernel

/-- **An unchanged restart**: step M41's second half begins again with the guards. Its table is made again from the lines and the names, and is the same. -/
theorem again {n : Nat} {gs : List Con} (h : ∀ g ∈ gs, g.cs.length = n) :
    start n (byName n gs (initial gs).lines ((initial gs).facts.map (·.1))) = start n (initial gs).facts := (initial_told h).rebuild

/-! ## Clients -/

/-- **For a client of step M76's finder**: guards of the right length, and a limit for the first table. Then no restart is refused. -/
theorem client {n : Nat} {gs : List Con} {d : Nat} (h : ∀ g ∈ gs, g.cs.length = n) (hd : M57Bits.Tab.size (start n (initial gs).facts) ≤ d) (lim : Limits) (z : Nat) (s : Unit) :
    M76Loop.find (Meter.plain d) () lim n gs ≠ .error (.start z, s) := fun e => Nat.not_lt.mpr hd (find_start h e)

/-- The same on `small`, with 5 digits: the run is stopped, and not at a restart. -/
theorem small_client (z : Nat) (s : Unit) : M76Loop.find (Meter.plain 5) () {} 2 small ≠ .error (.start z, s) :=
  client (by decide) (by decide +kernel) _ _ _

/-- **A state from nowhere.** Its second fact claims to be the guard 1, and has a 1000 that the guard doesn't have. So `Told` can't be left out: nothing is known of such a
table. Step M76's `restart_refused` is about a state like this. -/
theorem nowhere : ¬ Told 1 [⟨0, [2], -5⟩, ⟨1, [1], -3⟩] ⟨[], [(.row 0, ([2], -5)), (.row 1, ([1], -1000))], false⟩ := fun h => by
  have : say 1 [⟨0, [2], -5⟩, ⟨1, [1], -3⟩] [] (.row 1) = .ok ([1], -1000) := h.facts _ (.tail _ (.head _))
  have : (say 1 [⟨0, [2], -5⟩, ⟨1, [1], -3⟩] [] (.row 1)).toOption = some ([1], -1000) := by rw [this]; rfl
  revert this; decide +kernel

/-- **From the sizes of the rows and the multipliers alone** the bound is much weaker: `made_below` gives `3 · 7 + 2 · 9 = 39` for this sum, whose largest number is 3. -/
theorem sizes_only :
    let gs : List Con := [⟨0, [2], -7⟩, ⟨1, [-3], 9⟩]
    (total 1 (say 1 gs []) [(3, .row 0), (2, .row 1)]).toOption = some ([0], -3) ∧
      ([(3, .row 0), (2, .row 1)].map fun (p : Int × Src) => p.1.natAbs * (match say 1 gs [] p.2 with | .ok r => max (r.1.foldl (fun m z => max m z.natAbs) 0) r.2.natAbs | .error _ => 0)).sum = 39 := by
  decide +kernel

/-- info: 'Cleap.Bridge.M97Rounds.next_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms next_facts

/-- info: 'Cleap.Bridge.M97Rounds.next_peak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms next_peak

/-- info: 'Cleap.Bridge.M97Rounds.find_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms find_start

/-- info: 'Cleap.Bridge.M97Rounds.directions_thin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms directions_thin

/-- info: 'Cleap.Bridge.M97Facts.made_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms made_below

end Cleap.Bridge.M97Tests
