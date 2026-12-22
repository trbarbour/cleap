import Cleap.Bridge.AtomPairedGenF
import Cleap.Bridge.OpenPaired

/-!
# Diagnostics that follow the reading (step B2, B2.1: J1–J4)

doc/TASK-B2.md, M1 and M2; Astra's `doc/REVIEW-107-116.md` §5, item 1.

`source` is refused for want of evidence (no generated typing context, or no typing proof). Until
step B2 every such message ended with "the raw claim is `sourceRaw`". For a joint query that
advice can't be followed: `statementOf` refuses `sourceRaw` there, because the binding reading cuts
at an atom and a cut is not a failure. Now the advice follows the reading:

* **J1** `jq1`, joint, typing generation off: the message names the missing typing evidence with
  `#logic_typing`'s reason and says there is no raw fallback.
* **J2** `jq2`, joint, the lifter declines a context (a logic variable inside a lambda): the same,
  with the lifter's reason.
* **J3** `bq1`, `bq2`: the binding queries in the same two situations still recommend `sourceRaw`.
* **J4** (M2) the reading is a conservative classification of the generated group, so a message
  says that a query *may* post an atom through a declaration, never that it does. `uq` calls a
  callee lift with no recorded reading (`hc.L`, built by hand: the lifter records a reading for
  every group it lifts, so it can't produce one, see REPORT-B2); the lifter's own classification
  (`Cleap.Meta.readingOf`) makes `uq` joint, and the messages name `hc.L` as unrecorded.
  `unreach`'s atom sits in an alternative that is never taken; its reading is joint all the same,
  and the record says "may post".
-/

open Cleap.Std (N)
open KicsLean

namespace Cleap.Bridge.ReadingDiagnosticsTests

/-! ## J1: a joint query without typing evidence -/

set_option cleap.typing false in
@[logic] def jq1 : N := let x : N := free; atom!(x + 1 ≤ 0) &> x

/--
error: logic: `Cleap.Bridge.ReadingDiagnosticsTests.jq1` has no typing evidence `Cleap.Bridge.ReadingDiagnosticsTests.jq1.typed` (D39: `source` needs evidence that the program uses its typing context; `#logic_typing Cleap.Bridge.ReadingDiagnosticsTests.jq1`: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.ReadingDiagnosticsTests.jq1.typed`); the reading is joint (`Cleap.Bridge.ReadingDiagnosticsTests.jq1.L` may post an atom), and the binding reading cuts at atoms, so there is no raw fallback: `source` is stated jointly (`Cleap.Bridge.SourceLevelA`) once the evidence exists
-/
#guard_msgs in
@[logic_capability jq1 source] theorem jq1_source : True := trivial

/-! ## J2: a joint query for which the lifter declines a context -/

@[logic] def jq2 : N :=
  let f : N → N := fun _ => (free : N)
  let x : N := f N.zero
  atom!(x + 1 ≤ 0) &> x

/--
error: logic: `Cleap.Bridge.ReadingDiagnosticsTests.jq2` has no generated typing context: the lifter declined to emit one (a logic variable inside a lambda), so `source` (answers over well-typed valuations, step N2) cannot be stated for it; the reading is joint (`Cleap.Bridge.ReadingDiagnosticsTests.jq2.L` may post an atom), and the binding reading cuts at atoms, so there is no raw fallback: `source` is stated jointly (`Cleap.Bridge.SourceLevelA`) once the evidence exists
-/
#guard_msgs in
@[logic_capability jq2 source] theorem jq2_source : True := trivial

-- And `sourceRaw` is refused for it, as for every joint query.
/--
error: logic: `Cleap.Bridge.ReadingDiagnosticsTests.jq2`'s reading is joint (`Cleap.Bridge.ReadingDiagnosticsTests.jq2.L` may post an atom); the raw binding claim `sourceRaw` cuts at atoms, and a cut is not a failure; state `source` jointly (`Cleap.Bridge.SourceLevelA`)
-/
#guard_msgs in
@[logic_capability jq2 sourceRaw] theorem jq2_raw : True := trivial

/-! ## J3: binding queries in the same two situations -/

set_option cleap.typing false in
@[logic] def bq1 : N := let x : N := free; x

/--
error: logic: `Cleap.Bridge.ReadingDiagnosticsTests.bq1` has no typing evidence `Cleap.Bridge.ReadingDiagnosticsTests.bq1.typed` (D39: `source` needs evidence that the program uses its typing context; `#logic_typing Cleap.Bridge.ReadingDiagnosticsTests.bq1`: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.ReadingDiagnosticsTests.bq1.typed`); the raw claim is `sourceRaw`
-/
#guard_msgs in
@[logic_capability bq1 source] theorem bq1_source : True := trivial

@[logic] def bq2 : N := let f : N → N := fun _ => (free : N); f N.zero

/--
error: logic: `Cleap.Bridge.ReadingDiagnosticsTests.bq2` has no generated typing context: the lifter declined to emit one (a logic variable inside a lambda), so `source` (answers over well-typed valuations, step N2) cannot be stated for it; the raw claim is `sourceRaw`
-/
#guard_msgs in
@[logic_capability bq2 source] theorem bq2_source : True := trivial

/-! ## J4: "may post", and a callee without a record -/

/-- A callee lift built by hand, recorded as generated, with no reading. -/
def hc.L (_ : Nat) (_ : Supply) (x : KicsLean.N.L) : KicsLean.N.L := x

/-- A program that calls it. -/
def uq.L (n : Nat) (s : Supply) : KicsLean.N.L := hc.L n s .zero

open Lean Cleap.Meta in
-- `hc.L` joins the generated declarations; `uq` gets the reading the lifter's own
-- classification gives its program.
run_cmd do
  recordGenerated #[`Cleap.Bridge.ReadingDiagnosticsTests.hc.L]
  let r := readingOf (← getEnv) #[`Cleap.Bridge.ReadingDiagnosticsTests.uq.L]
  modifyEnv fun env => readingExt.addEntry env (`Cleap.Bridge.ReadingDiagnosticsTests.uq, r)

/--
info: Cleap.Bridge.ReadingDiagnosticsTests.uq: program Cleap.Bridge.ReadingDiagnosticsTests.uq.L; typing context: none recorded
  relation proved: none registered
  classification (the reader's, of the query): joint (`Cleap.Bridge.ReadingDiagnosticsTests.hc.L` may post an atom: it is a callee with no recorded reading)
-/
#guard_msgs in #logic_record uq

/--
error: logic: `Cleap.Bridge.ReadingDiagnosticsTests.uq` has no generated typing context: the lifter recorded none for it, so `source` (answers over well-typed valuations, step N2) cannot be stated for it; the reading is joint (`Cleap.Bridge.ReadingDiagnosticsTests.hc.L` may post an atom: it is a callee with no recorded reading), and the binding reading cuts at atoms, so there is no raw fallback: `source` is stated jointly (`Cleap.Bridge.SourceLevelA`) once the evidence exists
-/
#guard_msgs in
@[logic_capability uq source] theorem uq_source : True := trivial

/--
error: logic: `Cleap.Bridge.ReadingDiagnosticsTests.uq`'s reading is joint (`Cleap.Bridge.ReadingDiagnosticsTests.hc.L` may post an atom: it is a callee with no recorded reading); the raw binding claim `sourceRaw` cuts at atoms, and a cut is not a failure; state `source` jointly (`Cleap.Bridge.SourceLevelA`)
-/
#guard_msgs in
@[logic_capability uq sourceRaw] theorem uq_raw : True := trivial

/-- An atom in an alternative that is never taken: the reading is joint, and "may post". -/
@[logic] def unreach : N :=
  let x : N := free
  match N.zero with
  | .zero => x
  | .succ _ => atom!(x + 1 ≤ 0) &> x

/--
info: Cleap.Bridge.ReadingDiagnosticsTests.unreach: program Cleap.Bridge.ReadingDiagnosticsTests.unreach.L; typing context: generated (Cleap.Bridge.ReadingDiagnosticsTests.unreach.ctx)
  relation proved: none registered
  classification (the reader's, of the query): joint (`Cleap.Bridge.ReadingDiagnosticsTests.unreach.L` may post an atom)
-/
#guard_msgs in #logic_record unreach

end Cleap.Bridge.ReadingDiagnosticsTests
