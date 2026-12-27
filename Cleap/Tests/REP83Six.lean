import Cleap.Bridge.REP83Table
import Cleap.Tests.REP53Six

/-!
# Cleap.Tests.REP83Six: a table for six fields whose surplus comes from no two tails (step REP83)

doc/TASK-LEAN-AFTER-928.md; results in doc/reports/REPORT-REP83.md. This module uses `Cleap.Bridge.REP83Table` as
another study would. Step REP82 shows that for seven fields two tails too many are two tails. The note of PR 976 has six
pairs that show that this argument fails for six fields. Here a table has exactly these pairs.

* `pairs`, `overlap`: the pairs of the note agree on what two of them share.
* **`none_fits`, `no_two`**: no list fits all six, so they don't come from two lists.
* **`six`**: the table `big` of 328 tails, two more than the least number, has exactly these pairs as its surplus.
  `big_passes`: it meets the condition of step REP46. **`big_needed`**: no tail can be left out, and none is there twice.
* **`every_needed`**: the same for each table with these pairs.
* `least_or_not`: so a table can have no spare tail and yet not be a least one. `clients`: 1,101 orders with this table
  decide every client that shares a result and six bits.
* `control`, `control_spare`: a surplus that does come from two tails, and there they can be left out.
* `one_less`, `one_twice`, `other_pair`, `no_empty`: faults that the check refuses.
-/

namespace Cleap.Tests.REP83Six

open KicsLean Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Left

attribute [-instance] Fin.instLinearOrderPackage

/-- The six fields. The note calls them `a` to `f`. -/
abbrev all : List (Fin 6) := digits 6

/-! ## The pairs -/

/-- **The pairs of the note.** In the order `0 1`, `2 3`, `4 5` the block with the erased field has one member left, and
the other two blocks are turned against each other, in both ways. -/
def pairs : Fin 6 → List (List (Fin 6))
  | 0 => [[1, 2, 3, 5, 4], [1, 3, 2, 4, 5]]
  | 1 => [[0, 2, 3, 5, 4], [0, 3, 2, 4, 5]]
  | 2 => [[0, 1, 3, 5, 4], [1, 0, 3, 4, 5]]
  | 3 => [[0, 1, 2, 5, 4], [1, 0, 2, 4, 5]]
  | 4 => [[0, 1, 3, 2, 5], [1, 0, 2, 3, 5]]
  | 5 => [[0, 1, 3, 2, 4], [1, 0, 2, 3, 4]]

/-- **All fifteen overlaps agree**: the pair of `i` without `j` is the pair of `j` without `i`, in some order. -/
theorem overlap : ∀ i ∈ all, ∀ j ∈ all, i ≠ j → ∀ u ∈ (pairs i ++ pairs j).map fun v => without i (without j v),
    times u ((pairs i).map (without j)) = times u ((pairs j).map (without i)) := by decide +kernel

/-- **No list fits all six**, with or without repetitions. -/
theorem none_fits (w : List (Fin 6)) : ¬ Fits w pairs all := by
  intro h
  have n : ∀ m ∈ all, ∀ v ∈ pairs m, v.Nodup := by decide +kernel
  have hn : w.Nodup := nodup_of_two (m := 0) (m' := 1) (by decide) (n 0 (by decide) _ (h 0 (by decide)))
    (n 1 (by decide) _ (h 1 (by decide)))
  have hm : ∀ x ∈ w, x ∈ all := fun x _ => (by decide : ∀ x : Fin 6, x ∈ all) x
  have no : ∀ v ∈ seqs all 6, ¬ ∀ m ∈ all, without m v ∈ pairs m := by decide +kernel
  exact no w (mem_seqs_of hn hm (length_le_of_nodup hn hm)) h

/-- **So the pairs don't come from two lists.** -/
theorem no_two (p q : List (Fin 6)) : ¬ ∀ m ∈ all, (pairs m).Perm [without m p, without m q] := fun h =>
  none_fits p (two_fit h).1

/-! ## The table -/

/-- A tail as a decimal number: the digit `1` is the field `0`, and `6` is the field `5`. -/
def spell : Nat → Nat → List (Fin 6) → List (Fin 6)
  | 0, _, w => w
  | k + 1, n, w => if n = 0 then w else spell k (n / 10) (⟨(n % 10 - 1) % 6, Nat.mod_lt _ (by decide)⟩ :: w)

/-- The 328 tails; `0` is the empty one. They were found by a solver, and nothing here depends on how. -/
def numbers : List Nat := [
    0, 12, 13, 14, 15, 16, 26, 32, 34, 36, 42, 46, 52, 53, 54, 56, 231, 235, 241, 243, 245, 251, 351, 431, 435, 451,
    621, 623, 624, 625, 631, 635, 641, 643, 645, 651, 1234, 1236, 1246, 1253, 1254, 1256, 1345, 1352, 1356, 1432,
    1436, 1452, 1456, 1632, 1634, 1642, 1652, 1653, 1654, 2613, 2614, 2615, 2634, 2653, 2654, 3154, 3214, 3215, 3216,
    3246, 3254, 3256, 3412, 3416, 3452, 3456, 3612, 3614, 3615, 3642, 3652, 3654, 4153, 4213, 4215, 4216, 4236, 4253,
    4256, 4612, 4613, 4615, 4632, 4652, 4653, 5143, 5213, 5214, 5216, 5234, 5236, 5246, 5312, 5316, 5341, 5412, 5416,
    5432, 5436, 5612, 5613, 5614, 5632, 5634, 5642, 12435, 12635, 12643, 12645, 13462, 15324, 15326, 15364, 15423,
    15426, 15463, 15623, 15624, 16435, 21354, 21364, 21365, 21453, 21463, 21465, 23156, 23415, 23461, 23465, 24156,
    24316, 24356, 25163, 25164, 25314, 25361, 25364, 25413, 25461, 25463, 31425, 31426, 31465, 31624, 31625, 32451,
    32641, 32645, 32651, 35124, 35126, 35164, 35421, 35426, 35461, 35621, 35624, 36451, 41325, 41326, 41365, 41623,
    41625, 42351, 42631, 42635, 42651, 43152, 43156, 43621, 43625, 45123, 45126, 45163, 45321, 45326, 45361, 45621,
    45623, 46351, 51342, 51346, 51362, 51462, 52431, 52631, 52641, 52643, 53462, 56431, 61324, 61325, 61354, 61423,
    61425, 61453, 62153, 62154, 62314, 62351, 62354, 62413, 62451, 62453, 63152, 63415, 63421, 63425, 64152, 64312,
    64352, 65123, 65124, 65314, 65321, 65324, 65413, 65421, 65423, 123465, 123654, 124356, 124653, 125436, 125634,
    134265, 135246, 135642, 136245, 143256, 143652, 145236, 145632, 146235, 163254, 163452, 164253, 165234, 165432,
    213456, 215346, 215643, 231645, 235146, 235641, 241635, 243651, 245136, 245631, 261435, 263154, 263451, 264153,
    265134, 265431, 315264, 315462, 321456, 321654, 324615, 325416, 325614, 341256, 341652, 345216, 345612, 346251,
    361254, 361452, 364215, 365214, 365412, 415263, 415362, 421356, 421653, 423615, 425316, 425613, 431265, 435162,
    435261, 461253, 461352, 463215, 465213, 465312, 513264, 514263, 516243, 521436, 521634, 523416, 523614, 524613,
    531246, 531642, 534261, 536241, 541236, 541632, 543216, 543612, 546231, 561234, 561432, 563214, 563412, 564213,
    615243, 615342, 621345, 624315, 625143, 625341, 631245, 635142, 635241, 641235, 643251, 645132, 645231]

def big : List (List (Fin 6)) := numbers.map (spell 6 · [])

/-- **The table has exactly the pairs of the note as its surplus.** -/
theorem six : Table big pairs all := table_iff.mp (by decide +kernel)

/-- It has two tails more than the least number. -/
theorem big_length : big.length = low 6 + 2 := by decide +kernel

theorem nodup_all : all.Nodup := List.nodup_finRange 6

/-- It meets the condition of step REP46, also for the tails with all six fields. -/
theorem big_passes : Passes big (seqs all 6) all := six.passes nodup_all (by decide) fun _ h => h

/-- **No table with these pairs has a tail to spare.** -/
theorem every_needed {ws : List (List (Fin 6))} (h : Table ws pairs all) : ws.Nodup ∧
    ∀ ws' : List (List (Fin 6)), (∀ w ∈ ws', w ∈ ws) → Passes ws' (wanted all) all → ∀ w ∈ ws, w ∈ ws' :=
  h.all_needed nodup_all none_fits

theorem big_needed : big.Nodup ∧
    ∀ ws' : List (List (Fin 6)), (∀ w ∈ ws', w ∈ big) → Passes ws' (wanted all) all → ∀ w ∈ big, w ∈ ws' :=
  every_needed six

/-- **No spare tail, and still not a least table**: step REP53 has one with 326 tails. So that one isn't a part of this one. -/
theorem least_or_not : Passes REP53Six.six (wanted all) all ∧ REP53Six.six.length + 2 = big.length ∧
    ¬ ∀ w ∈ REP53Six.six, w ∈ big := by
  have hl : REP53Six.six.length = low 6 := REP53Six.six_length.1.trans REP53Six.six_length.2.symm
  refine ⟨REP53Six.six_wanted, by rw [hl, big_length], fun s => ?_⟩
  have := length_le_of_nodup big_needed.1 (big_needed.2 _ s REP53Six.six_wanted)
  rw [hl, big_length] at this
  generalize low 6 = k at this
  exact Nat.not_succ_le_self k (Nat.le_of_succ_le this)

/-! ## Orders for clients -/

/-- The tails for six fields, and those of step REP53 for fewer. -/
def patterns : Patterns
  | 6 => big
  | k => REP53Six.candidate k

/-- **The table is good for tests**: with it, 1,101 orders decide every client that shares a result and six bits. -/
theorem clients {c : Ty} (h : (Leaf.all c).length = 6) : (family patterns c).length = 1101 ∧
    ∀ {d : Tm [] c} {e e' : Tm [.shared c] .bit}, (∀ o ∈ family patterns c, SameOn d e e' (order o.1 o.2)) ↔
      ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) := by
  constructor
  · have h' : total (fun k => (patterns k).length) 6 = 1101 := by decide +kernel
    rw [family_length, h, h']
  · refine enough (family_meets fun k hk => ?_)
    rcases Nat.lt_or_eq_of_le (h ▸ hk) with hk | rfl
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact REP53Six.candidate_passes _ (by decide)
    · exact passes_iff.mpr ⟨big_passes.1, fun m hm t ht => big_passes.2 m hm t (List.mem_filter.mp ht).1⟩

/-! ## Controls -/

/-- The least table for three fields, and the tails `0 1 2` and `2` more. -/
def small : List (List (Fin 3)) := [[], [0, 1], [0, 2], [1, 2], [2, 1, 0], [0, 1, 2], [2]]

/-- What these two leave. -/
def twoLeft (m : Fin 3) : List (List (Fin 3)) := [without m [0, 1, 2], without m [2]]

/-- **A surplus that does come from two tails.** -/
theorem control : Table small twoLeft [0, 1, 2] := table_iff.mp (by decide +kernel)

/-- There the two tails fit, and the table meets the condition without them. -/
theorem control_spare : (Fits [0, 1, 2] twoLeft [0, 1, 2] ∧ Fits [2] twoLeft [0, 1, 2]) ∧
    quick (small.take 5) [0, 1, 2] = true := ⟨two_fit fun _ _ => .refl _, by decide +kernel⟩

/-- A tail less. -/
theorem one_less : table (big.drop 1) pairs all = false ∧ table (big.take 327) pairs all = false := by decide +kernel

/-- A tail twice. -/
theorem one_twice : table ([0, 1] :: big) pairs all = false := by decide +kernel

/-- One of the twelve lists changed. -/
theorem other_pair : table big (fun m => if m = 0 then [[1, 2, 3, 4, 5], [1, 3, 2, 4, 5]] else pairs m) all = false := by
  decide +kernel

/-- **The empty tail is a demand of its own.** For two fields, `[0]` and `[1]` give each list over one field, but the result
has no test. -/
theorem no_empty : tally 2 (([[1], [0, 1]] : List (List (Fin 2))).map (without 0)) [[1]] [1] = false ∧
    table ([[0], [1], [0, 1]] : List (List (Fin 2))) (fun m => if m = 0 then [[1]] else [[0]]) [0, 1] = false := by
  decide +kernel

end Cleap.Tests.REP83Six

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.times_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.times_nil
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.times_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.times_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.times_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.times_pos
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.times_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.times_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.times_under' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.times_under
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.tally_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.tally_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.table_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.table_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.two_fit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.two_fit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.Table.at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.Table.at
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.Table.passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.Table.passes
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.Table.pair_over' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.Table.pair_over
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.Table.dup_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.Table.dup_fits
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.Table.spare_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.Table.spare_fits
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Left.Table.all_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Left.Table.all_needed
/-- info: 'Cleap.Tests.REP83Six.overlap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.overlap
/-- info: 'Cleap.Tests.REP83Six.none_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.none_fits
/-- info: 'Cleap.Tests.REP83Six.no_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.no_two
/-- info: 'Cleap.Tests.REP83Six.six' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.six
/-- info: 'Cleap.Tests.REP83Six.big_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.big_length
/-- info: 'Cleap.Tests.REP83Six.nodup_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.nodup_all
/-- info: 'Cleap.Tests.REP83Six.big_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.big_passes
/-- info: 'Cleap.Tests.REP83Six.every_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.every_needed
/-- info: 'Cleap.Tests.REP83Six.big_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.big_needed
/-- info: 'Cleap.Tests.REP83Six.least_or_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.least_or_not
/-- info: 'Cleap.Tests.REP83Six.clients' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.clients
/-- info: 'Cleap.Tests.REP83Six.control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.control
/-- info: 'Cleap.Tests.REP83Six.control_spare' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.control_spare
/-- info: 'Cleap.Tests.REP83Six.one_less' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.one_less
/-- info: 'Cleap.Tests.REP83Six.one_twice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.one_twice
/-- info: 'Cleap.Tests.REP83Six.other_pair' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.other_pair
/-- info: 'Cleap.Tests.REP83Six.no_empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP83Six.no_empty
