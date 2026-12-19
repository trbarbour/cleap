import Audit.Exceptions

/-! Test subjects the audit accepts on purpose (step E4, Fable's rulings 2 and 3): the declarations
whose use of `Classical.choice` is the subject of a test (R9), and the axioms example modules declare
(R10). Written by hand, and kept out of `Audit/ExceptionData.lean`, which
`lake exe audit --emit-exceptions` regenerates. -/

namespace Audit

/-- **Deliberate uses** (step E4.3b, Fable's ruling): declarations whose `Classical.choice` is the
subject of a test, not debt. Kept apart from `exceptions`, which stays empty and only shrinks. R9
accepts a need named here; an entry that no longer needs choice through its root is a violation (the
test has lost its subject), and so is a root in a library module (`Cleap.Meta.Inventory`), so this
list can never excuse a correctness proof. Rule R9 has seen these since it loads the whole main
environment (E4.3b); before, it loaded the root modules only and never reached them. -/
def deliberate : List ExceptionGroup := [
  { root := `Cleap.Bridge.CapabilityRecordTests.chosenLaws, uses := [``Classical.choice]
    reason := "test E3 of step B1: a law proved with Classical.choice makes the record's profile classical"
    next := "none: permanent test subject"
    decls := [`Cleap.Bridge.CapabilityRecordTests.chosenLaws] },
  { root := `Cleap.Bridge.CapabilityRecordTests.e5c.typed, uses := [``Classical.choice]
    reason := "test E1 of step B1: the record's profile must show a classical typing proof"
    next := "none: permanent test subject"
    decls := [`Cleap.Bridge.CapabilityRecordTests.e5c.typed] }]

/-- **Fixture axioms** (step E4, Fable's ruling 3): axioms declared by example modules as test
subjects. `lake exe audit` checks that every axiom a project module declares is listed here, and that
none is in a library module; R7 over the library and the import check (nothing in the library imports
an example) ensure that no library declaration depends on one. -/
def fixtureAxioms : List Lean.Name := [
  `Cleap.Bridge.CapabilityRecordTests.lamQ2.typed,
  `Cleap.Tests.AuditCycle.bad]

end Audit
