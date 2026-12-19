import Lean

/-!
Fixture for scripts/test-checks.sh (step E8, T6 of doc/TASK-E8.md): a metaprogram that catches a
kernel error and carries on. On a kernel error, Lean 4.25's `addDecl` adds the rejected declaration's
name as an axiom, for error recovery, before it raises the error; the command below swallows the
error, so the module compiles and keeps the axiom. The generators roll such a failure back
(`Cleap.Meta.Atomic`); the audit's axiom rule (R5) is the second check, and must still find it.
-/

namespace AuditFixtures.Recovered

open Lean Elab Command in
-- R5: the recovery axiom of a theorem the kernel rejected.
run_cmd liftCoreM do
  try
    withOptions (Elab.async.set · false) do
      addDecl (.thmDecl { name := `AuditFixtures.Recovered.lost, levelParams := [],
                          type := mkConst ``False, value := mkConst ``True.intro })
  catch _ => pure ()

end AuditFixtures.Recovered
