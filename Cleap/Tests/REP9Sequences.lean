import Cleap.Tests.REP9Independent
import Cleap.Tests.REP5Regressions

/-!
# Cleap.Tests.REP9Sequences: sequences of demands, computed (step REP9.2)

doc/TASK-LEAN-AFTER-476.md, REP9. A pair of bits has three things to demand: the constructor `c`, the first bit `1` and
the second bit `2`. `tells` lists the sequences without repetitions, a stop after any prefix included, that tell two
programs apart. The rows are the pairs of programs that need one test each, and the regressions of step REP5. In every
row the constructor in front of, between, or after other demands tells nothing more, as `asked_known` says.

The last section has repeated demands and clients that go on by a bit that they have read.
-/

namespace Cleap.Tests.REP9Sequences

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Seen Cleap.Tests.TraceCount Cleap.Tests.REP3Boundary
  Cleap.Tests.REP5Independent Cleap.Tests.REP9Independent

abbrev c : Pos Bits := .con
abbrev one : Pos Bits := .fst .bit
abbrev two : Pos Bits := .snd .bit

/-- The sequences that tell the programs apart, from all lists with at most `d` alternatives. -/
def tells (d : Nat) (e e' : Tm [] Bits) : List (List (Pos Bits)) := (seqs (Pos.all Bits) 3).filter fun
  | [] => false
  | l :: ls => !agreeTo d (Seen.mark (.letS (up e) (stup l ls))) (Seen.mark (.letS (up e') (stup l ls)))

/-- All fifteen sequences. -/
theorem sequences : (seqs (Pos.all Bits) 3).tail = [[c], [c, one], [c, one, two], [c, two], [c, two, one],
    [one], [one, c], [one, c, two], [one, two], [one, two, c],
    [two], [two, c], [two, c, one], [two, one], [two, one, c]] := by decide

/-- **The diagonal**: only the constructor alone. -/
theorem seq_diagonal : tells 1 p4 diagonal = [[c]] := by decide +kernel
/-- **The first bit alone**, before or after the constructor. -/
theorem seq_fst : tells 1 both second = [[c, one], [one], [one, c]] := by decide +kernel
theorem seq_snd : tells 1 both first = [[c, two], [two], [two, c]] := by decide +kernel
/-- **Both, the first one first**, with the constructor anywhere. -/
theorem seq_whole : tells 2 wholeOne wholeTwo = [[c, one, two], [one, c, two], [one, two], [one, two, c]] := by decide +kernel
/-- **Both, the second one first.** -/
theorem seq_backward : tells 2 inOrder outOfOrder = [[c, two, one], [two, c, one], [two, one], [two, one, c]] := by decide +kernel

/-- One shared coin and two coins at one place: both bits are needed. -/
theorem seq_shared : tells 2 p4 twice = [[c, one, two], [c, two, one], [one, c, two], [one, two], [one, two, c],
    [two, c, one], [two, one], [two, one, c]] := by decide +kernel

/-! ## One place for each choice, or one for two

The programs of `seq_whole` and `seq_backward` with their two coins at the places 1 and 2. Now the places say which coin
was asked for, so the field that asks for them tells alone. -/

def coins2 (t : Tm Coins Bits) : Tm [] Bits := .letS (coin 1) (.letS (coin 2) t)

theorem unique_whole : tells 2 (coins2 (.pair (drop x) (andThen x y))) (coins2 (.pair (drop x) (andThen y x))) =
    [[c, one, two], [c, two], [c, two, one], [one, c, two], [one, two], [one, two, c], [two], [two, c], [two, c, one],
      [two, one], [two, one, c]] := by decide +kernel

/-! ## Repeated demands, and clients that branch -/

/-- What a client with repetitions sees, computed: the constructor, the second bit twice, the constructor, the first
bit. The events are those of the second bit and then the first. -/
example : asked (up p5) c [two, two, c, one] [true, false] =
    .ok [false, true, true, false, false] [⟨2, true⟩, ⟨1, false⟩] [] := by decide
example : asked (up p5) two [one] [true, false] = .ok [true, false] [⟨2, true⟩, ⟨1, false⟩] [] := by decide
/-- The same by the theorem: the repeated bit is number 1 of the two before it. -/
example (ks : List Bool) : asked (up p5) c [two, two, c, one] ks =
    mapOut (again 2 1) (asked (up p5) c [two, c, one] ks) := asked_again (up p5) c [two] [c, one] (i := 1) rfl ks

/-- It demands the constructor and the first bit, and only then decides whether to ask for the second. -/
def branching : STm [.shared Bits] Bit := .andThen the (.ite (.fst the) (.lit false) (.andThen the (.snd the)))

/-- A run stops after a prefix or goes on, by what it has read. -/
theorem branching_runs : soutcome (srun (.letS (up p5) branching) [false, true]) = .ok false [⟨1, false⟩] [true] ∧
    soutcome (srun (.letS (up p5) branching) [true]) = .need 2 ∧
    soutcome (srun (.letS (up p5) branching) [true, true]) = .ok true [⟨1, true⟩, ⟨2, true⟩] [] := by decide

/-- **The theorem used**: the four tests and the constructor decide the branching client, and every other. Here for two
programs that differ as terms: `(coin, coin)` and the same with a pair around the first field. -/
def nested : Tm [] Bits := .pair (.fst (.pair (coin 1) (coin 7))) (coin 2)

theorem nested_same : (∀ {b : Ty} (t : STm [.shared Bits] b), SAgree (.letS (up p5) t) (.letS (up nested) t)) ∧
    (∀ {b : Ty} (t : STm [.code Bits] b), SAgree (.letN (up p5) t) (.letN (up nested) t)) :=
  five_iff.mp ⟨sagree_of_bound 2 (by decide), sagree_of_bound 1 (by decide), sagree_of_bound 1 (by decide),
    sagree_of_bound 0 (by decide), sagree_of_bound 2 (by decide)⟩

/-- **The program used may have constructor tests too**: `let p := diagonal; (seen p, seen p)` demands the choice of the
pair in each field, once. -/
def tested : STm [] Bits := .letS (up diagonal) (.pair (.seen the) (.seen the))

theorem tested_both : (∀ {b : Ty} (t : STm [.shared Bits] b), SAgree (.letS tested t) (.letS (up both) t)) :=
  (five_iff.mp ⟨sagree_of_bound 1 (by decide), sagree_of_bound 1 (by decide), sagree_of_bound 1 (by decide),
    sagree_of_bound 0 (by decide), sagree_of_bound 1 (by decide)⟩).1

/-! ## Nested pairs

`(c, (d, 1, 2), 3)` has five positions, so the full list is long, and `pair_tests_iff` deletes the outer constructor. The
inner one stays needed after other demands: it is known only when something inside it has been asked for. -/

/-- The number of tests for a bit beside a pair: all, and those that `pair_tests_iff` keeps. -/
theorem nested_number : (Pos.all (.pair .bit Bits)).length = 5 ∧
    ((seqs (Pos.all (.pair .bit Bits)) 5).tail.length,
      1 + ((seqs (Pos.all (.pair .bit Bits)) 4).tail.filter fun g => !decide (.con ∈ g)).length) = (325, 65) := by
  decide +kernel

end Cleap.Tests.REP9Sequences
