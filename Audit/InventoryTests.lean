import Audit.InventoryAll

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
#guard check inv [] (good ++ [(`New, [`R])]) = ["H2: New is in no category (add it to the inventory; an example: a file Audit/examples/New.entry)"]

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
#guard auditRunViolations [(`Cleap.Meta.AuditChecks, "x " ++ "record" ++ "Checked .decl ns"), (`M, "nothing")] = []
#guard auditRunViolations [(`M, "modifyEnv (" ++ "auditRun" ++ "Ext.addEntry · (.gate, `g))")] =
  ["E6: M names `" ++ "auditRun" ++ "Ext`; only the audit commands may write what the audit checked ([Audit.Coverage, Audit.Types, Cleap.Meta.AuditChecks, Cleap.Meta.CountGate, Cleap.Meta.Ext])"]

-- Step I19 (K1): lost subjects. `J` audits what `I` imports; `T` imports the audit through `E`, which may stand above it.
private def i19Tree : List (Name × List Name) :=
  [(`J, [`I]), (`I, [`S]), (`S, [`L]), (`L, []), (`E, [`J]), (`T, [`E, `L]), (`U, [`L])]
private def i19Jobs : NameSet := (NameSet.empty.insert `J).insert `I
#guard lostSubjects i19Tree i19Jobs [`S] [`J, `I, `S, `L, `E] [(`E, "why")] == []
#guard lostSubjects i19Tree i19Jobs [`S] [`S, `L, `E, `T, `U] [(`E, "why")] ==
  ["I19: T is not audited: it imports the audit: T → E → J (cut the import, or give a reason in `aboveAudit`)",
   "I19: U is not audited: no module that the audit imports reaches it (cut the import, or give a reason in `aboveAudit`)"]
#guard lostSubjects i19Tree i19Jobs [`S, `U] [`S, `L, `E, `T, `U] [(`E, ""), (`T, "why"), (`U, "why")] ==
  ["I19: E is in `aboveAudit` without a reason",
   "I19: U is in `aboveAudit` but doesn't import the audit; remove its entry"]

-- Step I33: forgotten fixtures. `R` is the head; `A` is reached through `T`, `B` is not, `C` has a reason.
private def i33Tree : List (Name × List Name) := [(`R, [`T]), (`T, [`A]), (`A, []), (`B, [`A]), (`C, [])]
#guard forgottenFixtures i33Tree (· == `R) [(`A, ""), (`C, ""), (`R, "")] [(`C, "why")] == []
#guard (forgottenFixtures i33Tree (· == `R) [(`A, ""), (`B, ""), (`C, "")] [(`C, "why")]).map (·.startsWith "I33: the fixture B is") == [true]
#guard (forgottenFixtures i33Tree (· == `R) [(`A, ""), (`C, "")] [(`A, "why"), (`B, "why"), (`C, "")]).length == 3

-- The real inventory: each list is sorted, as the format requires.
def sorted (l : List Entry) : Bool :=
  (l.zip l.tail).all fun ((a, _), (b, _)) => a.toString < b.toString

#guard sorted runtimeModules && sorted sourceModules && sorted generatorModules &&
  sorted bridgeModules && sorted exampleModules && sorted fixtureModules && sorted separateModules && sorted aboveAudit && sorted uncompiledFixtures

-- Every step-test module is an example module (step P18.3).
#guard stepTestModules.all fun m => exampleModules.any (·.1 == m)
-- Step P18 G5: P17's tests are step tests; the older corpus is not.
#guard stepTestModules.contains `Cleap.Bridge.P17Tests && !stepTestModules.contains `Cleap.Tests.AtomSurface &&
  !stepTestModules.contains `Cleap.Tests.Sharing

/-! ## The examples' entry files (step I10.3, K5 of doc/TASK-I10.md) -/

/-- An entry file read as expected, or the message that refuses it. -/
def entryOf (file text : String) : Except String Entry := parseEntryFile file text
deriving instance DecidableEq for Except

#guard entryOf "Cleap.Bridge.X.entry" "the tests of `X` (\"T1\")\n" = .ok (`Cleap.Bridge.X, "the tests of `X` (\"T1\")")
#guard entryOf "Bench.entry" "\n" = .ok (`Bench, "")
#guard entryOf "Bench.txt" "\n" = .error "I10: Audit/examples/Bench.txt is not named <Module>.entry"
#guard entryOf ".entry" "\n" = .error "I10: Audit/examples/.entry: `` is not a module name"
#guard entryOf "A..B.entry" "\n" = .error "I10: Audit/examples/A..B.entry: `A..B` is not a module name"
-- Two lines (a merge of two reasons), no final newline, an empty file, space around the reason.
#guard ["a\nb\n", "a", "", " a\n", "a\n\n", "\n\n", "<<<<<<< x\na\n=======\nb\n>>>>>>> y\n"].all fun t =>
  entryOf "A.entry" t = .error "I10: Audit/examples/A.entry must hold one line, the reason (or an empty line)"
#guard entryPath `A.B = "Audit/examples/A.B.entry"
-- The compiled list is what its entries give, in any order of reading.
#guard renderExamplesFile [(`B, "b"), (`A, "")] = renderExamplesFile [(`A, ""), (`B, "b")]

/-! ## Library facts (step I9, doc/TASK-I9.md T3)

The leaf check of the facts, `factViolations`, on the small inventory `inv`, and the text reader
`textFacts`. `lake exe inventory` runs both on the tree, and `lake exe audit` compares the text's
facts with the environment's over every module it loads (T2). -/

/-- The facts that conform to `inv`. -/
def facts : List (Name × List Category) :=
  [(`R, [.runtime]), (`S, [.source]), (`B, [.bridge]), (`R2, [.runtime])]

#guard factViolations inv facts = []

-- T3 (1): a library module with no fact.
#guard factViolations inv (facts.filter (·.1 != `B)) =
  ["I9: library module B states no category; add `library_module bridge` after its imports (or, in the runtime and the source semantics, the marker `theorem CleapLibraryModule.B.bridge : True := trivial`)"]

-- T3 (2): a fact with the wrong category.
#guard factViolations inv (facts.map fun (m, cs) => if m == `B then (m, [.generator]) else (m, cs)) =
  ["I9: B states category generator, but the list gives reusable bridge"]

-- T3 (3): a fact in a module the list calls an example.
#guard factViolations inv (facts ++ [(`E, [.bridge])]) =
  ["I9: E states category reusable bridge, but the list calls it an example"]

-- T3 (4, Fable's ruling): a fact in a module the list doesn't have.
#guard factViolations inv (facts ++ [(`Client, [.bridge])]) =
  ["I9: Client states category reusable bridge, but is in no list of the inventory"]

-- Two facts in one module.
#guard factViolations inv (facts.map fun (m, cs) => if m == `R then (m, [.runtime, .runtime]) else (m, cs)) =
  ["I9: R states a category 2 times"]

-- The text reader: the command, the marker, and what it refuses.
#guard textFacts `M "import Lean\nlibrary_module generator\n" = ([.generator], [])
#guard textFacts `K.Core "theorem CleapLibraryModule.K.Core.runtime : True := trivial\n/-! doc -/" =
  ([.runtime], [])
#guard textFacts `K.Core "module\n\npublic theorem CleapLibraryModule.K.Core.runtime : True := trivial\n" = ([.runtime], [])
#guard textFacts `K.Core "public theorem CleapLibraryModule.K.Other.runtime : True := trivial" =
  ([], ["I9: K.Core declares the marker of K.Other, not its own"])
#guard textFacts `K.Core "theorem CleapLibraryModule.K.Other.runtime : True := trivial" =
  ([], ["I9: K.Core declares the marker of K.Other, not its own"])
#guard textFacts `M "library_module example" =
  ([], ["I9: M states `example`, which is not a library category"])
-- Indented text (a code block in a docstring) is not a fact.
#guard textFacts `M "  library_module bridge" = ([], [])

/-! ## `library_module` emits no declaration (step I9)

The command is outside the registration enumeration (`Audit.Registration.generatorModuleSet` leaves
out the foundation): it records the module's category in an extension and adds no constant. Shown
here on a scratch elaboration, after which the environment is restored, so this leaf module states no
fact; a second fact in one module is refused. -/

open Lean Elab Command in
run_cmd do
  let before ← getEnv
  let consts (env : Environment) := env.constants.map₂.foldl (fun n _ _ => n + 1) 0
  elabCommand (← `(command| library_module bridge))
  let after ← getEnv
  unless consts after == consts before do
    throwError "library_module added {(consts after : Nat) - consts before} constant(s)"
  unless Cleap.Meta.Inventory.categoryOf? after after.mainModule == some .bridge do
    throwError "library_module recorded no fact"
  unless (Cleap.Meta.Inventory.librarySetOf after).contains after.mainModule do
    throwError "library_module: the module is not in the environment's library set"
  -- A second fact is refused.
  let msgs := (← get).messages
  elabCommand (← `(command| library_module runtime))
  unless (← get).messages.hasErrors do throwError "a second library_module was accepted"
  modify fun s => { s with messages := msgs }
  setEnv before
  unless Cleap.Meta.Inventory.categoryOf? (← getEnv) (← getEnv).mainModule == none do
    throwError "the scratch fact was not removed"

end Audit.InventoryTests
