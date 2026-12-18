import Cleap.Bridge.Capability

/-!
# A program with no recorded reading (step B2, B2.2: J5)

doc/TASK-B2.md, M3; Astra's `doc/REVIEW-107-116.md` §5, item 2.

`hq` has the shape of a query, a program `hq.L : Nat → Supply → Bit.L` and a skeleton the reader
reads, but it was built by hand, outside the lifter, so no reading is recorded for it. Its term is
`e1b`'s, so `e1b`'s raw pairing `p1` is a theorem about it.

**Before step B2** (pinned on `main` at `3723bbd`, REPORT-B2): `statementOf` took the missing
reading for binding, and `sourceRaw` was **accepted** (`hq_raw_reg` registered, profile
`propext + Quot.sound`); `source` was refused only for its missing typing context, with the advice
"the raw claim is `sourceRaw`"; `paired` was accepted.

**Now** (M3): `source` and `sourceRaw`, the claims stated as the query's own reading, are refused
with a message that names the missing record; `paired`, whose statement is read off the theorem,
is accepted, and the record labels it a supplied specification.
-/

open KicsLean

namespace Cleap.Bridge.MissingReadingTests

/-- A program of the right shape built by hand, outside the lifter. -/
def hq.L : Nat → Supply → Bit.L := e1b.L

open Lean in
-- Its skeleton: a copy of `e1b`'s, so the reader reads `e1b`'s term.
run_meta do
  let some ci := (← getEnv).find? `LogicSkel.Cleap.Bridge.e1b | throwError "no skeleton"
  addDecl (.defnDecl (mkDefinitionValEx `LogicSkel.Cleap.Bridge.MissingReadingTests.hq [] ci.type
    ci.value! .abbrev .safe []))

/-- `e1b`'s raw pairing, about `hq`. -/
theorem hq_raw : SourceLevelRaw (source% hq) Faithful.enc hq.L :=
  (ExtractTests.x1_e1b ▸ p1 : SourceLevelRaw (source% e1b) Faithful.enc e1b.L)

/--
error: logic: `Cleap.Bridge.MissingReadingTests.hq` has no recorded reading (the lifter records one for every query it lifts), so `sourceRaw`, a claim stated as the query's own reading, cannot be stated for it (M3 of doc/TASK-B2.md); a pairing with a supplied specification registers as `paired`
-/
#guard_msgs in
@[logic_capability hq sourceRaw] theorem hq_raw_reg :
    SourceLevelRaw (source% hq) Faithful.enc hq.L := hq_raw

/--
error: logic: `Cleap.Bridge.MissingReadingTests.hq` has no recorded reading (the lifter records one for every query it lifts), so `source`, a claim stated as the query's own reading, cannot be stated for it (M3 of doc/TASK-B2.md); a pairing with a supplied specification registers as `paired`
-/
#guard_msgs in
@[logic_capability hq source] theorem hq_source : True := trivial

/-- The pairing with a supplied specification is accepted. -/
@[logic_capability hq paired] theorem hq_paired :
    SourceLevelRaw (source% hq) Faithful.enc hq.L := hq_raw

/--
info: Cleap.Bridge.MissingReadingTests.hq: program Cleap.Bridge.MissingReadingTests.hq.L; typing context: none recorded
  relation proved: raw (paired)
  classification (the reader's, of the query): none recorded
  paired (a supplied specification, not the query's reading): Cleap.Bridge.MissingReadingTests.hq_paired; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.MissingReadingTests.hq_paired]; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record hq

/--
info: Cleap.Bridge.MissingReadingTests.hq: iterates unsupported, good unsupported, exact unsupported, source unsupported
-/
#guard_msgs in #logic_outcomes hq

end Cleap.Bridge.MissingReadingTests
