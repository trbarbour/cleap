import Audit.Inventory

/-!
# Audit.InventoryTests: the import check and the coverage comparison on small trees (step E4)

doc/TASK-E4.md C1–C3, C5, C12, as tests of the pure functions `Audit.Inventory.check` and
`coverageDiff` (with step E6.1), and the check of who writes the audit's record. `scripts/test-checks.sh` runs C1–C4, C6 and C12 again end to end, on a scratch copy of
the repository and against the built environment (C11).
-/

namespace Audit.InventoryTests

open Lean Cleap.Meta.Inventory Audit.Inventory

/-- A small inventory: a runtime module, a source module, a bridge module and an example. -/
def inv : List (Name × Category × String) :=
  [(`R, .runtime, ""), (`S, .source, ""), (`B, .bridge, ""), (`E, .«example», ""), (`R2, .runtime, "")]

/-- The tree that conforms: the bridge imports the runtime and the source; the example imports all. -/
def good : List (Name × List Name) :=
  [(`R, []), (`S, []), (`B, [`R, `S]), (`E, [`B, `R]), (`R2, [`R])]

#guard check inv [] good = []

-- C1: a module in no category.
#guard check inv [] (good ++ [(`New, [`R])]) = ["H2: New is in no category (add it to the inventory)"]

-- H2: an entry with no module, and a duplicate entry.
#guard check inv [] (good.filter (·.1 != `R2)) = ["H2: R2 is listed but no such module exists"]
#guard check (inv ++ [(`E, .«example», "")]) [] good = ["H2: E is listed twice"]

-- C2: a reusable-bridge module made to import an example.
#guard check inv [] (good.map fun (m, is) => if m == `B then (m, `E :: is) else (m, is)) =
  ["H3: B (reusable bridge) imports E (example), which the table forbids"]

-- C3: a source module made to import a runtime module (the stronger rule of the source semantics).
#guard check inv [] (good.map fun (m, is) => if m == `S then (m, `R :: is) else (m, is)) =
  ["H3: S (source) imports R (runtime), which the table forbids"]

-- C12: the excepted edge: present, it passes; a second runtime module importing the same example
-- fails, naming the new edge; kept after the edge is gone, the entry fails.
def edge : ExceptedEdge := { importer := `R, imported := `E, reason := "test", removedBy := "test" }
def withEdge : List (Name × List Name) :=
  good.map fun (m, is) => if m == `R then (m, [`E]) else (m, is)

#guard check inv [edge] withEdge = []
#guard check inv [edge] (withEdge.map fun (m, is) => if m == `R2 then (m, `E :: is) else (m, is)) =
  ["H3: R2 (runtime) imports E (example), which the table forbids"]
#guard check inv [edge] good = ["H13: the excepted edge R → E no longer exists; remove its entry"]

-- H13: an excepted edge the table allows is stale too.
#guard check inv [{ edge with importer := `E, imported := `R }] good =
  ["H13: the excepted edge E → R is allowed by the table; remove its entry"]

-- H5: a library module named like an example must give a reason.
#guard check [(`Cleap.Source.Examples, .source, "")] [] [(`Cleap.Source.Examples, [])] =
  ["H5: library module Cleap.Source.Examples is named like an example and gives no reason"]
#guard check [(`Cleap.Source.Examples, .source, "why")] [] [(`Cleap.Source.Examples, [])] = []

-- C5: two modules, the totals agree (two expected, two checked) and one name is missing; the
-- difference is printed both ways (step E6.1, Q1).
#guard coverageDiff [("decl", `a, `M1), ("decl", `b, `M2)] [("decl", `a), ("decl", `c)] =
  ["E6: decl b (recorded in M2) is checked by no audit job",
   "E6: decl c is reported checked by an audit job, but no module of the inventory records it"]
#guard coverageDiff [("decl", `a, `M1), ("decl", `b, `M2)] [("decl", `a), ("decl", `b)] = []
-- The unit is the pair: the same name checked under another kind doesn't count (Q1).
#guard coverageDiff [("gate", `g, `M1)] [("decl", `g)] =
  ["E6: gate g (recorded in M1) is checked by no audit job",
   "E6: decl g is reported checked by an audit job, but no module of the inventory records it"]

-- Step E6.1: only the audit's own modules name its record of what it checked.
#guard auditRunViolations [(`Cleap.Meta.Audit, "x " ++ "record" ++ "Checked .decl ns"), (`M, "nothing")] = []
#guard auditRunViolations [(`M, "modifyEnv (" ++ "auditRun" ++ "Ext.addEntry · (.gate, `g))")] =
  ["E6: M names `" ++ "auditRun" ++ "Ext`; only the audit commands may write what the audit checked ([Audit.Coverage, Audit.Types, Cleap.Meta.Audit, Cleap.Meta.CountGate, Cleap.Meta.Ext])"]

-- The real inventory: each list is sorted, as the format requires.
def sorted (l : List Entry) : Bool :=
  (l.zip l.tail).all fun ((a, _), (b, _)) => a.toString < b.toString

#guard sorted runtimeModules && sorted sourceModules && sorted generatorModules &&
  sorted bridgeModules && sorted exampleModules && sorted fixtureModules && sorted separateModules

end Audit.InventoryTests
