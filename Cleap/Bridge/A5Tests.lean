import Cleap.Bridge.A4Tests

/-!
# Cleap.Bridge.A5Tests: the tests of step A5 (T1–T6)

doc/TASK-A5.md. The exactness of each root's search at an input is `AbsCases.exactAtX` (with the
support-two witness `pairTwo` for `freeN`); a checker reports the enabled searches inexact at an
input through `TableChecker.gaps`/`absGaps` (laws `gaps_spec`, `absGaps_spec`), and a status carries
them with the checker's name (`NegTable.Gaps`).

* **T2** (Z2). Three necessary rows: the reply names `freeN` as inexact here. Two rows: no such line.
* **T3** (Z3). A table with a root removed answers a weaker question: it is never reported as
  absence. A hint is a candidate, checked like any other.

In the source syntax an atom is `Σ c · v + k rel 0`.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases
open Cleap.Bridge.ValRule (libXV libXVChecker rsXV)

namespace Cleap.Bridge.A5Tests

/-! ## T2: three necessary rows, and two (Z2) -/

/-- Three atoms, every two satisfiable: `1 ≤ y`, `1 ≤ z`, `y + z ≤ 1`. A refutation needs all three
rows, so the support-two bound says nothing here. -/
@[logic] def threeRows : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(1 ≤ y) &> atom!(1 ≤ z) &> atom!(y + z ≤ 1) &> x

/-- Two atoms, satisfiable: `1 ≤ y`, `y ≤ z`. Within support two, the search is exact. -/
@[logic] def twoSat : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(1 ≤ y) &> atom!(y ≤ z) &> x

#guard_msgs (drop info) in
#logic_graph threeRows public x
#guard_msgs (drop info) in
#logic_neg_table threeRows rules [guardAtom, letFree, freeN, valueGuard]
#guard_msgs (drop info) in
#logic_graph twoSat public x
#guard_msgs (drop info) in
#logic_neg_table twoSat rules [guardAtom, letFree, freeN, valueGuard]

def runThree : RunReport threeRows.ctx threeRows.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runTwo : RunReport twoSat.ctx twoSat.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def any3 : AnyRequest threeRows.negQuery.body := Request.any (.ofNat 0)
def any2 : AnyRequest twoSat.negQuery.body := Request.any (.ofNat 0)

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: freeN (checker: libXVChecker); not finding a certificate does not mean the input has a result
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show threeRows.replyAny any3 runThree

/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show twoSat.replyAny any2 runTwo

/-- **T2, as data**: with three necessary rows the absence reply is "no certificate found" and names
`freeN` (the only enabled search inexact here) with the checker; with two rows the search is exact,
so the reply is "no rule applies" and carries no such list. -/
theorem t2 :
    (threeRows.replyAny any3 runThree).outcome.status =
      .noCertificate ⟨"libXVChecker", some [.inl .freeN]⟩ ∧
    (twoSat.replyAny any2 runTwo).outcome.status = .noRule := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- **T2, the decision behind it**: `freeN`'s search is exact at `twoSat`'s body (every peeled body
has at most two leading atoms) and not at `threeRows`'s. -/
theorem t2_exactAt :
    exactAtX true .freeN threeRows.negQuery.body = false ∧
    exactAtX true .freeN twoSat.negQuery.body = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-! ## T3: a root removed, and a hint (Z3) -/

/-- Two rows, refuted by `[2, 1]` (A4's T10): certified by `freeN` under the full table. -/
@[logic] def cutFull : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(2 * y + 1 ≤ z) &> atom!(2 * z ≤ 3 * y) &> x
/-- The same body, with `freeN` removed from the table. -/
@[logic] def cutLess : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(2 * y + 1 ≤ z) &> atom!(2 * z ≤ 3 * y) &> x
/-- Three rows with a wrong hint (`[1, 0, 0]` does not refute): checked, not accepted. -/
@[logic] def badHint : N := let x : N := free; let y : N := free; let z : N := free;
  atom!(1 ≤ y) &> atom!(1 ≤ z) &> atom!(y + z ≤ 1) &> x

#guard_msgs (drop info) in
#logic_graph cutFull public x
#guard_msgs (drop info) in
#logic_neg_table cutFull rules [guardAtom, freeN, valueGuard]
#guard_msgs (drop info) in
#logic_graph cutLess public x
#guard_msgs (drop info) in
#logic_neg_table cutLess rules [guardAtom, valueGuard]
#guard_msgs (drop info) in
#logic_graph badHint public x
#guard_msgs (drop info) in
#logic_neg_table badHint rules [guardAtom, letFree, freeN, valueGuard] hints ([.freeN 2 [1, 0, 0]])

def runFull : RunReport cutFull.ctx cutFull.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runLess : RunReport cutLess.ctx cutLess.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runBad : RunReport badHint.ctx badHint.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def anyF : AnyRequest cutFull.negQuery.body := Request.any (.ofNat 0)
def anyL : AnyRequest cutLess.negQuery.body := Request.any (.ofNat 0)
def anyB : AnyRequest badHint.negQuery.body := Request.any (.ofNat 0)

/-- **T3**: the full table certifies absence; with `freeN` removed the question is weaker (only the
remaining roots count as evidence) and the reply is "no rule of the table applies", never a
certified absence, under either table. A wrong hint is checked and refused: "no certificate found",
`freeN` named as inexact here. -/
theorem t3 :
    (cutFull.replyAny anyF runFull).outcome.status = .absent (.inl (.freeN 2 [2, 1])) ∧
    (cutLess.replyAny anyL runLess).outcome.status = .noRule ∧
    (badHint.replyAny anyB runBad).outcome.status =
      .noCertificate ⟨"libXVChecker with supplied certificates", some [.inl .freeN]⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/--
info: unanswered: no rule of scope "no result" in the table applies (the absence search is exact for the table at this input)
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show cutLess.replyAny anyL runLess

/--
info: unanswered: no certificate of absence found (the absence search returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: freeN (checker: libXVChecker with supplied certificates); not finding a certificate does not mean the input has a result
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show badHint.replyAny anyB runBad

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.AbsCases.findAtX_exactAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms findAtX_exactAt
/--
info: 'Cleap.Bridge.NegTable.TableChecker.ofRootSearch' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms TableChecker.ofRootSearch
/--
info: 'Cleap.Bridge.NegTable.gaps_iff' depends on axioms: [propext]
-/
#guard_msgs in #print axioms gaps_iff

end Cleap.Bridge.A5Tests
