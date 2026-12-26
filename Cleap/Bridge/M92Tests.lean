import Cleap.Bridge.M83Tests
import Cleap.Bridge.M92Stages

/-!
# Cleap.Bridge.M92Tests: one finder with a limit before each stage (step M92)

doc/TASK-LEAN-AFTER-811.md M92; doc/reports/REPORT-M92.md. The kernel runs the finder here. `scripts/m92` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Row Line)
open Cleap.Bridge.M30Bound (Tab Eqn)
open Cleap.Bridge.M34Tests (nested)
open Cleap.Bridge.M63Tests (swap)
open Cleap.Bridge.M66Width (size formed)
open Cleap.Bridge.M83Tests (tight)
open Cleap.Bridge.M83Sums (cutBits secondHalf)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M92Stages

namespace Cleap.Bridge.M92Tests

/-- What a test reads off a reply: step M83's, or the halt of each half at a table. -/
inductive Read where
  | sums (r : M83Tests.Read)
  | table (first second : Option Halt)
  deriving DecidableEq, Repr

def read {n : Nat} {gs : List Con} : Found n gs → Read
  | .sums f => .sums (M83Tests.read f)
  | .table a b => .table a b

/-- The limit of the tables, the one of the rounds, and the one of the last sum. -/
def ask (table rounds final : Nat) (n : Nat) (s : Guards) (lim : M63Joined.Limits := {}) : Read :=
  read (seek ⟨lim, ⟨⟨table, rounds⟩, final⟩⟩ .nil (query n s)).found

/-! ## Each stage that can refuse -/

/-- **A table that is refused before the first step.** The guards alone are too long, for both halves. -/
theorem refused_start : ask 9 40 40 2 tight = .table (some (.start 10)) (some (.start 10)) := by decide +kernel

/-- **A refused step.** The table fits, and the check before the pivot asks for 21 bits. -/
theorem refused_step : ask 10 40 40 2 tight = .table (some (.step (.long 21))) (some (.step (.long 21))) := by decide +kernel

/-- **The tables need twice what the last sum needs.** With one common limit, 21 bits are the first that find this exclusion, and its last sum has room in 10.
So a limit of its own for the last sum gains nothing while the tables have the smaller one: with 10 bits for the tables no other limit helps. -/
theorem tables_first :
    ask 20 20 20 2 tight = .table (some (.step (.long 21))) (some (.step (.long 21))) ∧ ask 21 21 21 2 tight = .sums (.told (.excluded 1)) ∧
    ask 21 8 10 2 tight = .sums (.told (.excluded 1)) ∧ ask 21 8 9 2 tight = .sums (.wide none none (.final 10)) := by decide +kernel

/-- **A refused sum doesn't end its half.** With 3 bits for the sums the search closes without an answer, and with 5 it has one. With small tables it never gets
that far. -/
theorem refused_sum :
    ask 12 3 40 2 nested { facts := 5 } = .sums (.wide (some (.bound 0)) (some (.bound 0)) (.stop .closed)) ∧
    ask 12 5 5 2 nested { facts := 5 } = .sums (.told (.excluded 7)) ∧
    ask 11 5 5 2 nested { facts := 5 } = .table (some (.step (.long 12))) (some (.step (.long 12))) := by decide +kernel

/-- `4b + 10 ≤ 3a`, `2 ≤ 4a + 6b`, and `0 ≤ 3a + 3b + 15`, which always holds. -/
def lucky : Guards := [([-3, 4], 10), ([-4, -6], 2), ([-3, -3], -15)]

/-- **After a halt the second half still runs, and can answer.** It keeps its facts in another way and also bounds sums of unknowns, so its later tables differ. -/
theorem second_answers :
    ask 8 40 40 2 lucky { facts := 6 } = .sums (.told (.point [6, 2])) ∧
    ((seek ⟨{ facts := 6 }, ⟨⟨8, 40⟩, 40⟩⟩ .nil (query 2 lucky)).first.told.halt) = some (.step (.long 9)) := by decide +kernel

/-- **A halt in the second half alone.** -/
theorem second_halts :
    ask 11 5 5 3 swap { facts := 5 } = .table none (some (.step (.long 13))) ∧ ask 16 5 5 3 swap { facts := 5 } = .sums (.told (.point [0, 0, 1])) := by
  decide +kernel

/-! ## The row for a sum of unknowns -/

/-- A table by hand, with both unknowns at 3 and three times one slack. Each number has 2 bits. -/
def hand : Tab := ⟨1, [.row 0], [⟨.unknown 0, [3], 3⟩, ⟨.unknown 1, [3], 3⟩]⟩

/-- **The row for `a + b` is a bit longer than its table**, and it is refused before a step is made with it. No search of the measurement came here: a table that the
simplex method made had to pass a check that asks for about twice its length. -/
theorem refused_objective :
    M57Bits.Tab.size hand = 2 ∧ M57Bits.longest (M57Bits.numbers (M41Pair.objective 2 hand [(1, 0), (1, 1)])) = 3 ∧
    (match (sums (secondHalf 2 [] {} .sound) 2 [] ⟨2, 40⟩ Notes.none [[(1, 0), (1, 1)]] 100 hand ⟨{ st := M51Retire.initial [] }, (), ()⟩).1 with
      | some (.halt (.objective b)) => b | _ => 0) = 3 := by decide +kernel

/-! ## The extra bit of a cut -/

/-- **Where the bit goes.** The fact `7a ≥ 3b + 1` has 3 bits and its cut for 4 needs 4, for the sum before it is divided. After the division the check asks for no
more than it did of the fact. A limit of 3 bits refuses the cut, though the fact and the cut's result fit. -/
theorem lent :
    size (M46Allow.largest ([-7, 3], 1)) = 3 ∧ cutBits ([-7, 3], 1) = 4 ∧ M77Cut.summed 4 ([-7, 3], 1) = ([-8, 0], 1) ∧
    M23Round.divide 4 ([-8, 0], 1) = ([-2, 0], 1) ∧ cutBits ([-2, 0], 1) = 3 := by decide +kernel

/-- `lent` as it follows for every cut from `cut_ledger`, here with its limit 4. -/
theorem lent_all : (∀ x ∈ formed 2 (look 2 M83Tests.one []) (M46Allow.cut (.row 0) ([-7, 3], 1) 4).1, M57Bits.len x ≤ 4) :=
  (cut_ledger (n := 2) (k := 4) (L := 4) (gs := M83Tests.one) (ls := []) (s := .row 0) (r := ([-7, 3], 1)) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)).2.1

/-- **The condition on the divisor can't be dropped**: 1000 is over the largest coefficient, and the sum has 10 bits, where the check had asked for 4. The walk
never asks for such a cut (`walk_range`). -/
theorem beyond : M77Cut.summed 1000 ([-7, 3], 1) = ([-1000, 0], 1) ∧ size 1000 = 10 ∧ cutBits ([-7, 3], 1) = 4 ∧ ¬ 1000 ≤ M46Allow.largest ([-7, 3], 1) := by
  decide +kernel

/-! ## For all requests -/

/-- **The bounds of all stages, for every request**, with or without an answer. Its rows have the right number of coefficients by construction. -/
theorem all_covered (lim : Limits) (n : Nat) (s : Guards) :
    let c := system (SumFibre.numIx .nil) 0 (query n s)
    Within c.1 c.2 lim.caps.inner (tablesOf (find c.1 c.2 lim every [] [])) (eventsOf (find c.1 c.2 lim every [] [])) :=
  find_covered lim system_length

/-- **More room for the last sum alone loses no answer**, for every request and all limits. -/
theorem final_all (lim : M63Joined.Limits) (c : Inner) (a b : Nat) (h : a ≤ b) (n : Nat) (s : Guards)
    (ha : (seek ⟨lim, ⟨c, a⟩⟩ .nil (query n s)).found.answers = true) : (seek ⟨lim, ⟨c, b⟩⟩ .nil (query n s)).found.answers = true :=
  final_more (lim := ⟨lim, ⟨c, a⟩⟩) h ha

/-- **The agreement on one request**: no table and no sum is refused, so the reply is step M63's. -/
theorem nested_same : (seek ⟨{ facts := 5 }, {}⟩ .nil (query 2 nested)).found = .sums (.told (M63Joined.seek { facts := 5 } .nil (query 2 nested)).1) :=
  find_same (by decide +kernel)

/-- A client that has only the finder's reply. -/
theorem tight_excl : Excl .nil (query 2 tight) := seek_excl (lim := ⟨{}, ⟨⟨21, 8⟩, 10⟩⟩) (by decide +kernel)

theorem lucky_result : ∃ v, Total v ∧ Derives .nil (query 2 lucky) v :=
  seek_result (lim := ⟨{ facts := 6 }, ⟨⟨8, 40⟩, 40⟩⟩) (by decide +kernel) (by decide +kernel)

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M92Joint.rounds_plain' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Joint.rounds_plain
/--
info: 'Cleap.Bridge.M92Joint.find_sums' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Joint.find_sums
/--
info: 'Cleap.Bridge.M92Joint.find_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Joint.find_same
/--
info: 'Cleap.Bridge.M92Joint.final_more' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Joint.final_more
/--
info: 'Cleap.Bridge.M92Joint.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Joint.seek_excl
/--
info: 'Cleap.Bridge.M92Joint.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Joint.seekValue_excl
/--
info: 'Cleap.Bridge.M92Joint.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Joint.seek_result
/--
info: 'Cleap.Bridge.M92Stages.objective_fit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Stages.objective_fit
/--
info: 'Cleap.Bridge.M92Stages.point_fit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Stages.point_fit
/--
info: 'Cleap.Bridge.M92Stages.sum_fit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Stages.sum_fit
/--
info: 'Cleap.Bridge.M92Stages.cut_ledger' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Stages.cut_ledger
/--
info: 'Cleap.Bridge.M92Stages.walk_range' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Stages.walk_range
/--
info: 'Cleap.Bridge.M92Stages.find_covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Stages.find_covered
/--
info: 'Cleap.Bridge.M92Stages.final_fits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Stages.final_fits
/--
info: 'Cleap.Bridge.M92Stages.replay_fits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M92Stages.replay_fits

end Cleap.Bridge.M92Tests
