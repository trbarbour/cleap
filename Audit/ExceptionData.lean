import Audit.Exceptions

/-! The exception list (TASK-A1, V4); see `Audit/Exceptions.lean`.

`lake exe audit --emit-exceptions` prints the list for the current inventory, keeping the
reasons and next steps of roots already on it; reasons and next steps are then written by hand.

**History.** Step A1 started the list with 121 declarations through 16 roots: 103 theorems of
`KicsLean` (as Fable measured) and 18 theorems and generated bundles of the Cleap tests. Four
roots named a classical principle directly (`step_spec`, `aliasSpec`, `wellScoped_add_alias`,
`bfs_eq`); the other twelve used core lemmas of Lean 4.25 that are proved classically. Step A1
removed all sixteen (`doc/reports/REPORT-A1-audit.md`), so the list is empty: every theorem of the
runtime, the generator's tests and the generated proofs uses at most `propext` and
`Quot.sound`. The starting list is in the history of this file. -/

namespace Audit

def exceptions : List ExceptionGroup := []

end Audit
