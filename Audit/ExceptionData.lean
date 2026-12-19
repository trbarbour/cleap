import Audit.Exceptions

/-! The exception list (TASK-A1, V4); see `Audit/Exceptions.lean`.

`lake exe audit --emit-exceptions` prints the list for the current inventory, keeping the
reasons and next steps of roots already on it; reasons and next steps are then written by hand.

**History.** Step A1 started the list with 121 declarations through 16 roots: 103 theorems of
`KicsLean` (as Fable measured) and 18 theorems and generated bundles of the Cleap tests. Four
roots named a classical principle directly (`step_spec`, `aliasSpec`, `wellScoped_add_alias`,
`bfs_eq`); the other twelve used core lemmas of Lean 4.25 that are proved classically. Step A1
removed all sixteen (`doc/reports/REPORT-A1.md`), so the list is empty: every theorem of the
runtime, the generator's tests and the generated proofs uses at most `propext` and
`Quot.sound`. The starting list is in the history of this file. -/

namespace Audit

def exceptions : List ExceptionGroup := []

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
