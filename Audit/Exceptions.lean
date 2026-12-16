import Lean

/-!
# The exception list for `Classical.choice` (TASK-A1, V4)

L13's target is that correctness proofs use at most `propext` and `Quot.sound`. Until then, a
declaration may need `Classical.choice` only if it is listed here, under each *root* through
which it needs it. A root is the declaration of this package that directly uses a constant of
Lean core needing `Classical.choice` (`uses`), such as `Classical.propDecidable` for a
`by_cases` on an undecidable proposition, or a core lemma proved classically.

`lake exe audit` (rule R9) computes every declaration's roots and fails when one is missing
here. It warns when a listed declaration no longer needs `Classical.choice` through a root, so
that the list only shrinks. The names are checked against the environment when the audit runs:
an unknown name is a violation.

This module holds only the type; the data is in `Audit/ExceptionData.lean`.
-/

namespace Audit

open Lean

/-- The declarations that may need `Classical.choice` through one root. -/
structure ExceptionGroup where
  /-- The declaration of this package that brings in `Classical.choice`. -/
  root : Name
  /-- The constants of Lean core it uses that need `Classical.choice`. -/
  uses : List Name
  /-- Why the root needs it. -/
  reason : String
  /-- The next step to remove it. -/
  next : String
  /-- The declarations allowed to need `Classical.choice` through this root (the root itself
  included, if it is in scope). -/
  decls : List Name

end Audit
