import Cleap.Bridge.M12Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M14Client
import Cleap.Bridge.M14Find

/-!
# Cleap.Bridge.M14Tests: pairs first, then an elimination with a budget (step M14)

doc/TASK-LEAN-AFTER-451.md, M14. The sets of generated systems are measured outside the library, by `scripts/m14`
(`doc/reports/REPORT-M14.md`).
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M14Find
open Cleap.Bridge.AbsCases (Row pairProposer fmProposer)
open Cleap.Bridge.ValRule (libXV libXVChecker)
open Cleap.Bridge.M12Client Cleap.Bridge.M13Client Cleap.Bridge.M14Client

namespace Cleap.Bridge.M14Tests

/-! ## Rows

The unknowns are in the order `a`, `b`, … . -/

/-- `a + b + 9 ≤ c`, `c + 9 ≤ d`, `d ≤ a + b`. -/
def three : List Row := [⟨[1, 1, -1, 0], some 9, .le⟩, ⟨[0, 0, 1, -1], some 9, .le⟩, ⟨[-1, -1, 0, 1], some 0, .le⟩]

/-- `a + b + 9 ≤ c`, `c + d + 9 ≤ a + b`: two guards are enough. -/
def two : List Row := [⟨[1, 1, -1, 0], some 9, .le⟩, ⟨[-1, -1, 1, 1], some 9, .le⟩]

/-- `b = a`, `b + 1 ≤ c`, `c ≤ a`, and a guard with an operand that isn't known. The equation is needed with a negative multiplier. -/
def equation : List Row :=
  [⟨[-1, 1, 0], some 0, .eq⟩, ⟨[0, 1, -1], some 1, .le⟩, ⟨[-1, 0, 1], some 0, .le⟩, ⟨[0, 0, 0], none, .le⟩]

/-- The control of step M13: one half for each unknown satisfies the guards. -/
def fractions : List Row := [⟨[-1, -1, 0, 0], some 1, .le⟩, ⟨[1, 0, -1, 0], some 0, .le⟩, ⟨[1, 0, 1, 0], some (-1), .le⟩,
  ⟨[0, 1, 0, -1], some 0, .le⟩, ⟨[0, 1, 0, 1], some (-1), .le⟩]

def enough : Budget := ⟨500, 500, 10 ^ 9⟩

/-! ## Replies -/

/-- **Three guards**: no pair passes, and either elimination has the sum. -/
theorem three_sum : Cleap.Bridge.AbsCases.firstOk (rowsOk 4 three) (pairProposer 4 three) = none ∧
    answer (elimWithin enough) 4 three = .sum [1, 1, 1] ⟨6, 7, 18⟩ ∧ answer (elimSharp enough) 4 three = .sum [1, 1, 1] ⟨6, 7, 18⟩ := by
  decide +kernel

/-- **An equation has two rows**, and the one with the sign turned is used; a guard with an unknown operand has none. -/
theorem equation_sum : startCount 3 equation = 7 ∧ (answer (elimWithin enough) 3 equation).vector = some [-1, 1, 1, 0] ∧
    (answer (elimSharp enough) 3 equation).vector = some [-1, 1, 1, 0] := by
  decide +kernel

/-- **Fractions**: the elimination ends with no vector. That is no answer about numbers. -/
theorem fractions_none : (answer (elimWithin enough) 4 fractions).vector = none ∧ (answer (elimSharp enough) 4 fractions).vector = none ∧
    (elimWithin enough 4 fractions).vectors = [] := by
  decide +kernel

/-! ## Pairs first -/

/-- **A pair is found whatever the fallback is**: none, one with no budget, or one that proposes nonsense. It isn't asked. -/
theorem pair_first : [noFallback, elimWithin ⟨0, 0, 0⟩, fun _ _ => .done [[0, 0], [7]] ⟨0, 0, 0⟩].map (fun Q => answer Q 4 two) =
    List.replicate 3 (.pair [1, 1]) := by
  decide +kernel

/-- With two guards and no pair the reply is certain, and the fallback isn't asked. -/
theorem two_rows : answer (elimWithin enough) 4 (three.take 2) = .twoRows := by decide +kernel

/-- **Vectors that prove nothing are refused**: a wrong one, a negative multiplier for `≤`, one too short, one too long. A right one after
them is found. -/
theorem invalid : answer (fun _ _ => .done [[1, 1, 0], [-1, 1, 1], [1, 1], [1, 1, 1, 0]] ⟨0, 0, 0⟩) 4 three = .noSum 4 ⟨0, 0, 0⟩ ∧
    answer (fun _ _ => .done [[1, 1, 0], [2, 2, 2]] ⟨0, 0, 0⟩) 4 three = .sum [2, 2, 2] ⟨0, 0, 0⟩ := by
  decide +kernel

/-! ## The budget -/

/-- **Nothing allowed**: the guards themselves are too many, and nothing is made. -/
theorem zero_budget : answer (elimWithin ⟨0, 0, 0⟩) 4 three = .stopped .rows none 7 ⟨0, 0, 0⟩ ∧
    answer (elimSharp ⟨0, 0, 0⟩) 4 three = .stopped .rows none 7 ⟨0, 0, 0⟩ := by decide +kernel

/-- **Each limit at its threshold**: with exactly what `three_sum` uses the sum is found, and with one less of anything the reply names that
limit and what was needed. -/
theorem thresholds : answer (elimWithin ⟨7, 6, 18⟩) 4 three = .sum [1, 1, 1] ⟨6, 7, 18⟩ ∧
    answer (elimWithin ⟨6, 6, 18⟩) 4 three = .stopped .rows none 7 ⟨0, 0, 0⟩ ∧
    answer (elimWithin ⟨7, 5, 18⟩) 4 three = .stopped .combos (some 2) 6 ⟨3, 7, 9⟩ ∧
    answer (elimWithin ⟨7, 6, 17⟩) 4 three = .stopped .size (some 2) 18 ⟨6, 7, 9⟩ := by
  decide +kernel

/-- Seven guards on five unknowns: E:4958 of `scripts/m14`. The library's elimination would make 186,426,638 combinations for the last
unknown, after 28,662. -/
def large : List Row := [⟨[1, 1, 2, 0, 2], some 0, .le⟩, ⟨[-1, 0, 0, -2, -2], some (-1), .le⟩, ⟨[2, 2, -2, 2, -2], some 0, .le⟩,
  ⟨[-2, -1, -1, -1, 1], some 0, .le⟩, ⟨[-1, 2, 0, -2, 1], some 2, .le⟩, ⟨[2, -2, -1, 1, -2], some 0, .le⟩, ⟨[2, 2, 2, -1, 0], some 2, .le⟩]

/-- The guards of E:341: the last one alone has no solution. An elimination that is asked first needs 38,814 rows for the fourth unknown and
has one more to go. -/
def exhausting : List Row := [⟨[-1, -2, -2, -1, -2], some (-3), .le⟩, ⟨[-2, 2, 2, -2, 1], some 2, .le⟩, ⟨[1, -1, 0, 0, -1], some 3, .le⟩,
  ⟨[-1, 0, 1, 2, 0], some 0, .le⟩, ⟨[-2, -1, -2, -1, 1], some 3, .le⟩, ⟨[1, 1, 0, 2, 1], some (-1), .le⟩, ⟨[2, 2, 0, 1, 1], some 3, .le⟩]

/-- **A large system stops the elimination before the step that is too much**, with what that step needs. -/
theorem large_stops : elimWithin ⟨1000, 1000, 10 ^ 9⟩ 5 large = .stopped .combos (some 3) 28662 ⟨740, 675, 1296⟩ ∧
    (elimWithin enough 5 exhausting).vectors = [] ∧ (answer (elimWithin enough) 5 exhausting).entered = false := by
  decide +kernel

/-! ## Through the table

`both` has two proofs. Its table asks `freeN` first. -/

def tableBoth : Table libXV.Root := ⟨[.inl .freeN, .inl .guardAtom, .inl .letFree, .inr .guardsClash], by decide⟩
def tableThree : Table libXV.Root := ⟨[.inl .guardAtom, .inl .letFree, .inr .guardsClash, .inl .freeN], by decide⟩

/-- **Where the finder goes makes a difference.** Inside `freeN` it answers before `guardsClash` has its turn, so the certificate of the
old table is gone. After the table the old certificate stays. -/
theorem order : libXVChecker.absent tableBoth (Inp.env both.input) both.negQuery.body =
      some (.inr (.guardsClash 3 [1, 1])) ∧
    (inserted (elimSharp enough)).absent tableBoth (Inp.env both.input) both.negQuery.body = some (.inl (.freeN 2 [1, 1, 1])) ∧
    (afterTable (elimSharp enough)).absent tableBoth (Inp.env both.input) both.negQuery.body =
      some (.inr (.guardsClash 3 [1, 1])) := by
  decide +kernel

/-- **An open query is answered**: `round3`, whose reply is "unanswered" in `M13Tests`. -/
theorem answered : (afterTable (elimSharp enough)).absent tableThree (Inp.env round3.input) round3.negQuery.body =
    some (.inl (.freeN 4 [1, 1, 1])) := by
  decide +kernel

/-- So it has no result: the checker's soundness, with the finder's certificate. -/
theorem round3_excluded (v : Cleap.Source.Val .nat) (hv : Cleap.Source.Total v) :
    ¬ Cleap.Source.Derives (Inp.env round3.input) round3.negQuery.body v :=
  libXV.excl (((afterTable (elimSharp enough)).absent_sound answered).2.2 v) hv

/-- **Without a budget the reply is the old one**: no answer, and no claim. -/
theorem unanswered : (afterTable (elimSharp ⟨0, 0, 0⟩)).absent tableThree (Inp.env round3.input) round3.negQuery.body = none ∧
    (afterTable (elimSharp ⟨0, 0, 0⟩)).absentExact tableThree (Inp.env round3.input) round3.negQuery.body = false := by
  decide +kernel

/-! ## The diagnosis

It names the limit, the step and the need. The table's reply has no place for it, so it is a call beside the table. -/

theorem diagnoses : (diagnose (elimSharp enough) (Inp.env round3.input) round3.negQuery.body).map (·.vector) = some (some [1, 1, 1]) ∧
    diagnose (elimSharp ⟨0, 0, 0⟩) (Inp.env round3.input) round3.negQuery.body = some (.stopped .rows none 7 ⟨0, 0, 0⟩) ∧
    diagnose noFallback (Inp.env gapSum.input) gapSum.negQuery.body = some (.pair [1, 1]) ∧
    (diagnose (elimSharp enough) (Inp.env control.input) control.negQuery.body).map (·.vector) = some none := by
  decide +kernel

/--
info: refuted by the multipliers [1, 1], from the search in pairs
refuted by the multipliers [1, 1, 1], from an elimination with 6 combinations
undecided: no pair, and the elimination stopped before the first step, since it needs 7 rows at one time
undecided: no pair, and the elimination stopped at the unknown of depth 2, after 3 combinations, since it needs 6 combinations
no sum of these guards refutes them, and no elimination was started: there are at most two
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (([(two, enough), (three, enough), (three, ⟨0, 0, 0⟩), (three, ⟨7, 5, 18⟩), (three.take 2, enough)] :
  List (List Row × Budget)).map fun (rows, b) => (answer (elimSharp b) 4 rows).text))

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M14Find.findRefutN_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M14Find.findRefutN_keep
/-- info: 'Cleap.Bridge.M14Find.findAtX_freeN_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M14Find.findAtX_freeN_keep
/-- info: 'Cleap.Bridge.M14Find.findRefutN_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M14Find.findRefutN_append
/-- info: 'Cleap.Bridge.M14Find.thenSum_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M14Find.thenSum_two
/-- info: 'Cleap.Bridge.M14Find.answer_twoRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M14Find.answer_twoRows
/-- info: 'Cleap.Bridge.M14Find.elim_used' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M14Find.elim_used
/-- info: 'Cleap.Bridge.M14Find.elimWithin_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M14Find.elimWithin_done
/-- info: 'Cleap.Bridge.M14Find.elimSharp_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M14Find.elimSharp_done
/-- info: 'Cleap.Bridge.M14Find.afterTable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M14Find.afterTable
/-- info: 'Cleap.Bridge.M14Tests.round3_excluded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms round3_excluded

end Cleap.Bridge.M14Tests
