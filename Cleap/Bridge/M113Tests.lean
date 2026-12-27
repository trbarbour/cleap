import Cleap.Bridge.M92Tests
import Cleap.Bridge.M113Look

/-!
# Cleap.Bridge.M113Tests: one look at the facts of a round (step M113)

doc/TASK-LEAN-AFTER-928.md M113; doc/reports/REPORT-M113.md. The kernel runs the finder here. `scripts/m113` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Row)
open Cleap.Bridge.M30Bound (Tab Eqn start)
open Cleap.Bridge.M34Tests (nested)
open Cleap.Bridge.M41Pair (objective)
open Cleap.Bridge.M57Bits (len)
open Cleap.Bridge.M92Tests (Read read)
open Cleap.Bridge.M113Guard
open Cleap.Bridge.M113Look

namespace Cleap.Bridge.M113Tests

/-! ## The look -/

/-- **An expensive row**: 40 numbers of 8 bits each, with a sum of 14 bits. -/
def dear : Src × Row := (.row 0, (List.replicate 39 255, 255))

/-- **The look stops at the row's second number** if the allowance has 8 bits. With 14 it goes through. The sum itself is never made, and what is left at each place has at most as many bits as the allowance. -/
theorem dear_row :
    M95Reach.total dear.2 = 10200 ∧ small 13 39 [dear] = false ∧ small 14 39 [dear] = true ∧ small 8 39 [dear] = false ∧
    (rests (2 ^ 14 - 1) (dear.2.2 :: dear.2.1)).all (fun r => len (r : Int) ≤ 14) = true := by decide +kernel

/-- The largest sum that goes through, and the first that doesn't. -/
theorem edge : small 4 2 [(.row 0, ([-7, 7], 1))] = true ∧ small 4 2 [(.row 0, ([-7, 7], 2))] = false := by decide +kernel

/-- **`0 ≤ y` may have its own name, another fact may not.** A row of the wrong length is refused as well, and so is an allowance that has no room for a sum of two unknowns. -/
theorem names :
    small 4 2 [(.unknown 1, ([0, -1], 0))] = true ∧ small 4 2 [(.unknown 1, ([0, 1], 0))] = false ∧ small 4 2 [(.row 0, ([1], 0))] = false ∧ small 1 2 [] = false := by
  decide +kernel

/-! ## A new objective -/

/-- Two facts, `3a + 4b ≤ 5` and `4a - 3b ≤ 6`, with sums below 2 ^ 4. -/
def pair : List (Src × Row) := [(.row 0, ([3, 4], -5)), (.row 1, ([4, -3], -6))]

/-- The table after one pivot, with the row for `a + b`. -/
def asked : Tab := let t := (start 2 pair).pivot ⟨.row 0, [3, 4], 5⟩ 0; { t with eqns := t.eqns ++ [objective 2 t [(1, 0), (1, 1)]] }

/-- The bound holds for the new row too, because the sum's weight is among the facts' allowance. Here it is `4 * 3 = 12` bits, and 5 are used. -/
theorem objective_fits : small 4 2 pair = true ∧ M57Bits.Tab.size asked = 5 ∧ M57Bits.Tab.size asked ≤ 4 * (2 + 1) :=
  ⟨by decide +kernel, by decide +kernel, small_size (facts := pair) (by decide +kernel)
    ⟨1, (M95Reach.Reach.refl.pivot (p := ⟨.row 0, [3, 4], 5⟩) (List.mem_cons_self ..) (q := 0) (by decide +kernel)).objective [(1, 0), (1, 1)] (by decide +kernel) (by decide +kernel)⟩⟩

/-! ## Whole searches -/

/-- The limit of the tables, with 40 bits for all sums and room for 6 facts. -/
def lim (table : Nat) : M92Joint.Limits := ⟨{ facts := 6 }, ⟨⟨table, 40⟩, 40⟩⟩

/-- A finder's reply for the guards `s` in `n` unknowns. -/
def ask (pick : M76Loop.Meter Unit → Nat → M113Round.Pick Unit) (table n : Nat) (s : Guards) : Read :=
  let c := system (SumFibre.numIx .nil) 0 (query n s)
  read (M113Round.find c.1 c.2 (lim table) .none (pick (M92Joint.Notes.none.meter (lim table).caps.inner) c.1) () ()).found

def each (m : M76Loop.Meter Unit) (_ : Nat) : M113Round.Pick Unit := fun _ => metered m
def tables (m : M76Loop.Meter Unit) (_ : Nat) : M113Round.Pick Unit := fun _ => stored m

/-- What the look says in each round, in order. -/
def looks (table n : Nat) (s : Guards) : List Bool :=
  let c := system (SumFibre.numIx .nil) 0 (query n s)
  let m := fun b => (⟨⟨table, fun _ l => l⟩, fun _ l => b :: l⟩ : M76Loop.Meter (List Bool))
  let notes : M92Joint.Notes (List Bool) Unit := ⟨fun _ l => l, fun _ l => l, fun _ l => l⟩
  (M92Stages.tablesOf (M113Round.find c.1 c.2 (lim table) notes (fun f => if small (room table n) n f then free (m true) else metered (m false)) [] ())).reverse

/-- Three guards: `-6a + b - 8 ≤ 0`, `-3a - 6b + 8 ≤ 0` and `2a - 9 ≤ 0`. -/
def grown : Guards := [([-6, 1], -8), ([-3, -6], 8), ([2, 0], -9)]

/-- **A restart after which the look says no.** The first round has no checks. It brings a fact with a larger sum, so the second round has step M92's checks. The answer is the same as with checks in both. -/
theorem restart : looks 31 2 grown = [true, false] ∧ ask mixed 31 2 grown = ask each 31 2 grown ∧ (ask mixed 31 2 grown matches .sums (.told _)) = true := by decide +kernel

/-- **Restarts without a check.** All four rounds go through the look. -/
theorem restarts : looks 31 2 nested = [true, true, true, true] ∧ ask mixed 31 2 nested = .sums (.told (.excluded 5)) := by decide +kernel

/-- **The look alone loses answers**: with 30 bits the look says no at once, though step M92's checks need only 12 bits. -/
theorem alone_loses :
    ask alone 30 2 nested = .table (some (.start 0)) (some (.start 0)) ∧ ask mixed 30 2 nested = .sums (.told (.excluded 5)) ∧
    ask each 12 2 nested = .sums (.told (.excluded 5)) ∧ ask alone 31 2 nested = .sums (.told (.excluded 5)) := by decide +kernel

/-! ## The weaker contract -/

/-- **With one limit, the tables' contract answers more**, because it allows longer numbers on the way. With 11 bits a product of 12 is refused by the one and made by the other. -/
theorem tables_more :
    ask each 11 2 nested = .table (some (.step (.long 12))) (some (.step (.long 12))) ∧ ask tables 11 2 nested = .sums (.told (.excluded 5)) ∧
    ask half 11 2 nested = .sums (.told (.excluded 5)) := by decide +kernel

/-- Rows `(3, 3)` and `(-3, 3)`, all of 2 bits. -/
def first : Tab := ⟨1, [.unknown 0, .unknown 1], [⟨.row 0, [3, 3], 3⟩, ⟨.row 1, [-3, 3], 3⟩]⟩

/-- **The first refused step reaches the bound**: with a limit of 2 bits it makes a number of `2 * 2 + 1 = 5` before it is refused, and that step is among the notes. -/
theorem first_refused :
    M57Bits.Tab.size first = 2 ∧
    (match (stored (M76Loop.Meter.all 2)).pivot first ⟨.row 0, [3, 3], 3⟩ 0 [] with
      | .error (.long b, [e]) => (b, (e.numbers.map len).foldl max 0) | _ => (0, 0)) = (5, 5) := by decide +kernel

/-! ## For all requests -/

/-- **The bounds of step M92 for every request**, also in the rounds without checks. -/
theorem all_covered (lim : M92Joint.Limits) (n : Nat) (s : Guards) :
    let c := system (SumFibre.numIx .nil) 0 (query n s)
    let r := M113Round.find c.1 c.2 lim M92Stages.every (mixed (M92Stages.every.meter lim.caps.inner) c.1) [] []
    M92Stages.Within c.1 c.2 lim.caps.inner (M92Stages.tablesOf r) (M92Stages.eventsOf r) :=
  mixed_covered lim system_length

/-- **The same reply as step M92's, for every request.** -/
theorem all_same (lim : M92Joint.Limits) (n : Nat) (s : Guards) : seek lim .nil (query n s) = M92Joint.seek lim .nil (query n s) := run_same ..

/-- A client that has only the finder's reply. -/
theorem nested_excl : Excl .nil (query 2 nested) := seek_excl (lim := lim 31) (by decide +kernel)

theorem lucky_result : ∃ v, Total v ∧ Derives .nil (query 2 M92Tests.lucky) v := seek_result (lim := lim 31) (by decide +kernel) (by decide +kernel)

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M113Guard.free_settle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Guard.free_settle
/--
info: 'Cleap.Bridge.M113Guard.free_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Guard.free_bound
/--
info: 'Cleap.Bridge.M113Guard.metered_solve' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M113Guard.metered_solve
/--
info: 'Cleap.Bridge.M113Round.always_find' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Round.always_find
/--
info: 'Cleap.Bridge.M113Round.find_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Round.find_congr
/--
info: 'Cleap.Bridge.M113Round.find_below' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Round.find_below
/--
info: 'Cleap.Bridge.M113Round.rounds_notes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Round.rounds_notes
/--
info: 'Cleap.Bridge.M113Look.rests_fit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M113Look.rests_fit
/--
info: 'Cleap.Bridge.M113Look.small_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.small_size
/--
info: 'Cleap.Bridge.M113Look.mixed_find' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.mixed_find
/--
info: 'Cleap.Bridge.M113Look.mixed_covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.mixed_covered
/--
info: 'Cleap.Bridge.M113Look.half_find' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.half_find
/--
info: 'Cleap.Bridge.M113Look.metered_kept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.metered_kept
/--
info: 'Cleap.Bridge.M113Look.stored_kept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.stored_kept
/--
info: 'Cleap.Bridge.M113Look.stored_covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.stored_covered
/--
info: 'Cleap.Bridge.M113Look.alone_find' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.alone_find
/--
info: 'Cleap.Bridge.M113Look.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.seek_excl
/--
info: 'Cleap.Bridge.M113Look.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.seekValue_excl
/--
info: 'Cleap.Bridge.M113Look.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M113Look.seek_result

end Cleap.Bridge.M113Tests
