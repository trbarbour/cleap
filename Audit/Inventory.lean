import Audit.Library
import Audit.InventoryExamples

/-!
# Audit.Inventory: the rest of the module inventory, and the import check (step E4.1, E4.2)

doc/TASK-E4.md H1–H5, H13. With `Cleap.Meta.Inventory` (the library categories) this module is the
inventory: it lists the example and fixture modules, the excepted import edges, and the audit's job
modules (H6). Every module of the project is in exactly one of the six lists (H2). One entry per
line, sorted by name.

`check` is the import check of E4.2, a pure function of the tree's modules and their imports, so the
executable `lake exe inventory` (`Audit/InventoryMain.lean`) only reads the tree. It reports:

* H2: a module of the tree in no list (unclassified), an entry with no module in the tree, and a
  module listed twice;
* H3: an import that `mayImport` forbids and that is not an excepted edge;
* H13: an excepted edge that the tree no longer has, or that the table now allows;
* H5: a library module whose name says Example, Test or Milestone and that has no reason.

A tooling module, an example or a fixture added under any directory is unclassified until listed.
-/

namespace Audit.Inventory

open Lean Cleap.Meta.Inventory

-- `exampleModules` is in `Audit/InventoryExamples.lean`, a data-only file (integration step I4a).

/-- The negative fixtures (H7): excluded from the production audit by name, never by pattern. -/
def fixtureModules : List Entry := [
    (`AuditFixtures, ""),
    (`AuditFixtures.AxiomFree, ""),
    (`AuditFixtures.Bad, ""),
    (`AuditFixtures.Classical, ""),
    (`AuditFixtures.ClassicalComments, ""),
    (`AuditFixtures.ClassicalText, ""),
    (`AuditFixtures.Recovered, ""),
    (`Cleap.Tests.AuditSelfTest, ""),
    (`Cleap.Tests.E10PublicConst, "a generated statement that reaches a test constant (step E10.5, T6); a fixture since step I5, so the generated audit imports leave it out"),
    (`Cleap.Tests.E10RogueBridge, "a bridge-class instance on an owned lift outside its bridge part (step E10.4, T5); a fixture since step I5, so the generated audit imports leave it out"),
    (`Cleap.Tests.E11ClientAB, "a client of the number owner's bridge part and a competing instance, owner first (step E11.2, T2)"),
    (`Cleap.Tests.E11ClientBA, "the same client, competing instance first (step E11.2, T2)"),
    (`Cleap.Tests.E11PublicConst, "the old name of the addition, reached by a generated statement, with no allowance left (step E11.3, T4)"),
    (`Cleap.Tests.E11RogueNumber, "instances on the owned number lift outside its owner and bridge part (step E11, T1, T2)"),
    (`Cleap.Tests.E13Base, "step E13.2 (T2): a recursion whose derived lemma two siblings derive; fixture"),
    (`Cleap.Tests.E13JointAB, "step E13.2 (T2): competing providers refused, the provider imported first; fixture"),
    (`Cleap.Tests.E13JointBA, "step E13.2 (T2): competing providers refused, the sibling imported first; fixture"),
    (`Cleap.Tests.E13ProvA, "step E13.2 (T2): the registered provider of the fixture lemma; fixture"),
    (`Cleap.Tests.E13SibB, "step E13.2 (T2): a sibling that derives the fixture lemma again; fixture"),
    (`Cleap.Tests.E14ThirdB7, "step E14.1 (T1): a third module that derives the claims B7's two tests derive; fixture"),
    (`Cleap.Tests.E14ThirdB7Joint, "step E14.1 (T1): the three derivations in one environment, for coverage to refuse; fixture"),
    (`Cleap.Tests.E14UseAB, "step E14.3 (T3): competing providers refused at the command that uses the lemma, the provider imported first; fixture"),
    (`Cleap.Tests.E14UseBA, "step E14.3 (T3): the same, the sibling imported first; fixture"),
    (`Cleap.Tests.E5RogueInstance, "an instance on an owned lift outside its owner (step E5.2, C4)"),
    (`Cleap.Tests.E6GateFixture, "a declared count gate, audited by no production job (step E6.1, T2)"),
    (`Cleap.Tests.E6GateJob, "a job that imports a gate and doesn't audit it (step E6.1, T2)"),
    (`Cleap.Tests.E6GateJobGated, "T2's control: the same job with the gate audit (step E6.1)"),
    (`Cleap.Tests.E6GateJobLate, "a bypass declared after the gate audit, which must not count as audited (step E6.1)"),
    (`Cleap.Tests.E7GateBypass, "the count gate's three deliberate bypasses, out of every production module (step E7.2)"),
    (`Cleap.Tests.P17Fault, "a generator fault injected into a key proof, out of every production module (step P17, T3)")
  ]

/-- An import that the table forbids, kept until the part that removes it (H13). -/
structure ExceptedEdge where
  importer : Name
  imported : Name
  reason : String
  /-- The part of a brief that removes the edge, and with it this entry. -/
  removedBy : String

/-- **The excepted edges (H13).** Empty since E4.5 moved the runtime's numeral out of
`KicsLean.ReferenceMilestone` (its one entry was `KicsLean.OpenAnswer → KicsLean.ReferenceMilestone`).
Fable's ruling on E4 (3): ask before adding an entry. -/
def exceptedEdges : List ExceptedEdge := []

/-- **The audit's jobs (H6, H8; step E6.1)**: the modules that run the audit commands for production
code: `AuditAll` (`#audit_generated`, `#audit_types`) and `AuditGates` (`#count_gate_audit`). What their
own commands report having checked must equal the pairs recorded in the inventory (`lake exe coverage`). -/
def auditJobs : List Name := [`Cleap.Bridge.AuditAll, `Cleap.Bridge.AuditGates]

/-- **The step-test modules whose programs without keys are fixtures** (step P18.3, G5 of
doc/TASK-P18.md, Fable's ruling D7): modules of `exampleModules` that define programs to exercise a
key-proof rule or its failure. The coverage tool marks their entries and counts them apart, so a
change in counts they cause is never read as a regression. One list, by module; no per-declaration
marker. -/
def stepTestModules : List Name :=
  [`Cleap.Bridge.P15Tests, `Cleap.Bridge.P16Tests, `Cleap.Bridge.P17Tests, `Cleap.Bridge.P18Tests,
    `Cleap.Bridge.P19Tests, `Cleap.Tests.P19Fixtures]

-- Every step-test module is an example module.
#guard stepTestModules.all fun m => exampleModules.any (·.1 == m)

/-- **Modules loaded on their own** by the coverage check (H6): each cannot share one environment
with the rest, for the reason given. Each must contribute no generated name of its own (checked). -/
def separateModules : List Entry := [
    (`Audit.Coverage, "defines `main`"),
    (`Audit.InventoryMain, "defines `main`"),
    (`Audit.Main, "defines `main`"),
    (`Bench, "defines `main`"),
    (`BenchY4, "defines `main`"),
    (`CleapCompat.With, "declares the same names as `CleapCompat.Without` (TASK-3y S3)"),
    (`CleapCompat.Without, "declares the same names as `CleapCompat.With` (TASK-3y S3)"),
    (`CleapTests, "imports the fixture `Cleap.Tests.AuditSelfTest`"),
    (`Experiments, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Audit, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.AuditSelfTest, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Meta.Audit, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Meta.Ext, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Meta.LiftFun, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Meta.LiftType, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Meta.LogicDef, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Meta.Shape, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Meta.Testing, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Meta.Tier, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Placeholders, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.Prelude, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.X1.Choice, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.X1.Surface, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.X2.Defs, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.X2.Names, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.X3.Types, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.X4.Core, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.X4.IR, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.X4.Skeletons, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)"),
    (`Experiments.X5.Tiers, "the experiments' own placeholders clash with `Cleap.Placeholders` (`Logic.choice`)")
  ]

/-- The whole inventory: every module with its category and reason. -/
def inventory : List (Name × Category × String) :=
  libraryEntries ++
  exampleModules.map (fun (m, r) => (m, .«example», r)) ++
  fixtureModules.map (fun (m, r) => (m, .fixture, r))

/-- **The main environment**: every module of the inventory except the fixtures and the modules
loaded on their own. All of them load together; the coverage check (H6) and rule R9 of
`lake exe audit` read it (E4.3b). -/
def mainEnvironment : List Name :=
  let skip : NameSet := (fixtureModules ++ separateModules).foldl (fun s (m, _) => s.insert m) {}
  (inventory.map (·.1)).filter (!skip.contains ·)

/-- Whether a name has a component that says Example, Test or Milestone (H5). -/
def soundsLikeExample (m : Name) : Bool :=
  m.components.any fun c =>
    let s := c.toString
    (s.splitOn "Example").length > 1 || (s.splitOn "Test").length > 1 ||
      (s.splitOn "Milestone").length > 1

/-- **The import check (E4.2)** over the tree's modules and their direct imports. Returns the
violations, each naming its module or edge; empty when the tree conforms. -/
def check (inv : List (Name × Category × String)) (excepted : List ExceptedEdge)
    (tree : List (Name × List Name)) (separate : List Entry := []) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cat : NameMap Category := {}
  -- H2: no duplicates.
  for (m, c, _) in inv do
    if cat.contains m then out := out.push s!"H2: {m} is listed twice"
    cat := cat.insert m c
  let treeSet : NameSet := tree.foldl (fun s (m, _) => s.insert m) {}
  -- H2: every module of the tree is listed, and every entry is a module of the tree.
  for (m, _) in tree do
    unless cat.contains m do out := out.push s!"H2: {m} is in no category (add it to the inventory)"
  for (m, _, _) in inv do
    unless treeSet.contains m do out := out.push s!"H2: {m} is listed but no such module exists"
  -- Loaded separately: each an inventory module that isn't a fixture.
  for (m, _) in separate do
    match cat.find? m with
    | some .fixture => out := out.push s!"H6: the fixture {m} is listed as loaded separately"
    | some _ => pure ()
    | none => out := out.push s!"H6: {m} is loaded separately but is in no category"
  -- H5: a library module named like an example says why.
  for (m, c, r) in inv do
    if c.isLibrary && soundsLikeExample m && r.isEmpty then
      out := out.push s!"H5: library module {m} is named like an example and gives no reason"
  -- H3 and H13.
  let isExcepted (a b : Name) := excepted.any fun e => e.importer == a && e.imported == b
  for (m, imps) in tree do
    let some cm := cat.find? m | continue
    for i in imps do
      let some ci := cat.find? i | continue
      -- The foundation (step I9) is imported by every library category, as Lean's toolchain is.
      if foundationModules.any (·.1 == i) then continue
      unless mayImport cm ci || isExcepted m i do
        out := out.push s!"H3: {m} ({cm.describe}) imports {i} ({ci.describe}), which the table forbids"
  for e in excepted do
    let present := tree.any fun (m, imps) => m == e.importer && imps.contains e.imported
    if !present then
      out := out.push s!"H13: the excepted edge {e.importer} → {e.imported} no longer exists; remove its entry"
    else
      match cat.find? e.importer, cat.find? e.imported with
      | some a, some b =>
        if mayImport a b then
          out := out.push s!"H13: the excepted edge {e.importer} → {e.imported} is allowed by the table; remove its entry"
      | _, _ => pure ()
  return out.toList

/-- **The coverage comparison** (step E4 H6, step E6.1 Q1): pairs of audit kind and declaration name.
`expected` holds what the recording extensions hold (kind, name, recording module), `checked` what the
audit jobs report having run (kind, name). A missing pair fails even when the totals agree (C5 of E4);
a checked pair nothing expects fails too, so the two sets must be equal. Both differences are printed. -/
def coverageDiff (expected : List (String × Name × Name)) (checked : List (String × Name)) :
    List String := Id.run do
  let key (k : String) (n : Name) : Name := Name.str n k
  let chk : NameSet := checked.foldl (fun s (k, n) => s.insert (key k n)) {}
  let exp : NameSet := expected.foldl (fun s (k, n, _) => s.insert (key k n)) {}
  let mut out : Array String := #[]
  for (k, n, m) in expected do
    unless chk.contains (key k n) do
      out := out.push s!"E6: {k} {n} (recorded in {m}) is checked by no audit job"
  let mut seen : NameSet := {}
  for (k, n) in checked do
    unless exp.contains (key k n) || seen.contains (key k n) do
      seen := seen.insert (key k n)
      out := out.push s!"E6: {k} {n} is reported checked by an audit job, but no module of the inventory records it"
  return out.toList

/-- **The modules that may name the audit's record of what it checked** (step E6.1): the extension
in `Cleap.Meta.Ext` that holds it and its writer, `auditRunTokens`. A job's record is trusted as the audit command's own
report (REPORT-E6), so no other module may write it; `lake exe inventory` checks the sources. -/
def auditRunModules : List Name :=
  [`Audit.Coverage, `Audit.Types, `Cleap.Meta.AuditChecks, `Cleap.Meta.CountGate, `Cleap.Meta.Ext]

/-- The tokens that name the record (built here so that this module doesn't contain them). -/
def auditRunTokens : List String := ["auditRun" ++ "Ext", "auditBypass" ++ "Ext", "record" ++ "Checked",
  "auditProfile" ++ "Ext", "record" ++ "Profiles"]

/-- The modules outside `auditRunModules` whose source names the record (`files`: module, text). -/
def auditRunViolations (files : List (Name × String)) : List String :=
  files.filterMap fun (m, text) =>
    if auditRunModules.contains m then none
    else match auditRunTokens.find? (fun t => (text.splitOn t).length > 1) with
      | some t => some s!"E6: {m} names `{t}`; only the audit commands may write what the audit checked ({auditRunModules})"
      | none => none

/-! ## Library facts against the list (step I9, L3; doc/TASK-I9.md T2, T3)

Each library module states its category (`Cleap.Category`): by `library_module c` after its imports,
or, in the runtime and the source semantics, which import nothing of Lean, by the marker theorem
`CleapLibraryModule.<module>.<c>`. The list in `Audit/Library.lean` is the check of those facts.
`factViolations` is one pure function of the inventory and the facts as read; `lake exe inventory`
reads the facts from the tree's text (`textFacts`, every module, fixtures included), and `lake exe
audit` from the loaded environment (`Cleap.Meta.Inventory.categoryOf?`) and checks that the two
readings agree (T2). -/

/-- The library category a fact's word names (`runtime`, `source`, `generator`, `bridge`). -/
def factCategory? (w : String) : Option Category :=
  Cleap.Meta.Inventory.libraryCategories.find? (·.keyword == w)

/-- **The facts a module's text states** (L1): each `library_module c` line and each marker theorem
`theorem CleapLibraryModule.<n>.<c> : True := trivial` at the start of a line, in order, with the
errors of the reading: a word that is no library category, and a marker that names another module
than `m`. A fact inside a comment would be read too; Lean reads none there, and T2 compares the two
readings. -/
def textFacts (m : Name) (text : String) : List Category × List String := Id.run do
  let mut cats : Array Category := #[]
  let mut errs : Array String := #[]
  let markerPre := "theorem " ++ toString Cleap.Meta.Inventory.markerRoot ++ "."
  for line in text.splitOn "\n" do
    let line := line.trimRight
    if line.startsWith "library_module " then
      let w := (line.drop "library_module ".length).trim
      match factCategory? w with
      | some c => cats := cats.push c
      | none => errs := errs.push s!"I9: {m} states `{w}`, which is not a library category"
    else if line.startsWith markerPre then
      let rest := line.drop markerPre.length
      match rest.splitOn " " with
      | full :: _ =>
        let parts := full.splitOn "."
        let w := parts.getLast!
        let named := String.intercalate "." parts.dropLast
        match factCategory? w with
        | some c =>
          if named == toString m then cats := cats.push c
          else errs := errs.push s!"I9: {m} declares the marker of {named}, not its own"
        | none => errs := errs.push s!"I9: {m} declares a marker for `{w}`, which is not a library category"
      | [] => pure ()
  return (cats.toList, errs.toList)

/-- **The leaf check of the facts** (L3, T3): for every module of the inventory and every module that
states a fact, the fact matches the list. A library module states exactly its listed category; an
example or a fixture states none; a module in no list states none. `facts`: the modules with at least
one fact read, and the categories read, in order. Each violation names its module. -/
def factViolations (inv : List (Name × Category × String)) (facts : List (Name × List Category)) :
    List String := Id.run do
  let stated : NameMap (List Category) := facts.foldl (fun s (m, cs) => s.insert m cs) {}
  let listed : NameMap Category := inv.foldl (fun s (m, c, _) => s.insert m c) {}
  let mut out : Array String := #[]
  for (m, c, _) in inv do
    let cs := (stated.find? m).getD []
    if c.isLibrary then
      match cs with
      | [] => out := out.push s!"I9: library module {m} states no category; add `library_module {c.keyword}` after its imports (or, in the runtime and the source semantics, the marker `theorem {Cleap.Meta.Inventory.markerName m c} : True := trivial`)"
      | [c'] => if c' != c then out := out.push s!"I9: {m} states category {c'.describe}, but the list gives {c.describe}"
      | _ => out := out.push s!"I9: {m} states a category {cs.length} times"
    else unless cs.isEmpty do
      out := out.push s!"I9: {m} states category {cs.head!.describe}, but the list calls it {if c == .fixture then "a fixture" else "an example"}"
  for (m, cs) in facts do
    if !listed.contains m && !cs.isEmpty then
      out := out.push s!"I9: {m} states category {cs.head!.describe}, but is in no list of the inventory"
  return out.toList

/-! ## Generated files (integration step I4a, doc/CHECKS.md "Integration rules" rule 4)

Three files are written whole by `lake exe inventory --write` and checked equal by `lake exe inventory`:
the audit job's imports (`Cleap.Bridge.AuditAllImports`), the registration fixtures' aggregator
(`Cleap.Bridge.E5Fixtures`), both computed from the inventory and the import graph, and the list of
examples (`Audit.InventoryExamples`), sorted. Each holds nothing written by hand except the examples'
entry lines, so git's union merge (`.gitattributes`) cannot damage any other text: whatever a union
leaves, the check fails until the tool rewrites the file (review of PR 246 on I4a). -/

/-- The first line of every generated file. -/
def generatedNotice : String :=
  "-- Generated by `lake exe inventory --write` (integration step I4a, doc/CHECKS.md \"Integration rules\" rule 4). Do not edit."

/-- The modules of `tree` that import, directly or not, a module of `targets`. -/
def importersOf (tree : List (Name × List Name)) (targets : NameSet) : NameSet := Id.run do
  let mut r : NameSet := {}
  let mut changed := true
  -- At most one round per module: each round adds a module or stops.
  for _ in [:tree.length + 1] do
    unless changed do break
    changed := false
    for (m, is) in tree do
      if !r.contains m && is.any (fun i => targets.contains i || r.contains i) then
        r := r.insert m
        changed := true
  return r

/-- The module that holds the audit job's imports, imported by `Cleap.Bridge.AuditAll`. -/
def auditImportsModule : Name := `Cleap.Bridge.AuditAllImports

/-- The registration fixtures' aggregator (convention of step I4a: one fixture module per generator
under `Cleap/Bridge/E5Fixtures/`). -/
def e5FixturesAggregator : Name := `Cleap.Bridge.E5Fixtures

/-- **What the audit job imports** (replaces `AuditAll`'s hand list): every example module of the
main environment that is in `tree`, except the audit jobs, the modules that import one (they would
form a cycle) and the generated imports module itself, sorted and without repeats. `examples` is the
normalised list of examples (`normaliseEntries`), so this and the examples file are computed from one
value. Library modules arrive through these; CI2 (`lake exe coverage`) still fails on any generated
name the job doesn't visit. -/
def auditJobImports (examples : List Entry) (tree : List (Name × List Name)) : List Name :=
  let jobs : NameSet := auditJobs.foldl (·.insert ·) {}
  let above := importersOf tree jobs
  let skip : NameSet := (fixtureModules ++ separateModules).foldl (fun s (m, _) => s.insert m)
    (NameSet.empty.insert auditImportsModule)
  let inTree : NameSet := tree.foldl (fun s (m, _) => s.insert m) {}
  (examples.map (·.1)).eraseDups.filter (fun m => inTree.contains m && !jobs.contains m &&
    !above.contains m && !skip.contains m) |>.mergeSort (fun a b => a.toString ≤ b.toString)

/-- What the aggregator imports: every module under `Cleap.Bridge.E5Fixtures`, sorted. -/
def e5FixtureImports (tree : List (Name × List Name)) : List Name :=
  (tree.map (·.1)).filter (fun m => e5FixturesAggregator.isPrefixOf m && m != e5FixturesAggregator)
    |>.eraseDups.mergeSort (fun a b => a.toString ≤ b.toString)

/-- The whole text of a generated imports module. -/
def renderImportsFile (purpose : String) (mods : List Name) : String :=
  "\n".intercalate ([generatedNotice, s!"-- {purpose}"] ++ mods.map (fun m => s!"import {m}")) ++ "\n"

#guard renderImportsFile "p" [`B, `C] == s!"{generatedNotice}\n-- p\nimport B\nimport C\n"
#guard (importersOf [(`A, [`J]), (`B, [`A]), (`C, [`D])] (NameSet.empty.insert `J)).toList.length == 2

/-! ### The data-only list of examples (step I4a) -/

/-- The marker lines around the entries of `Audit/InventoryExamples.lean`. -/
def entriesBegin : String := "-- BEGIN entries: one per line, any order; `lake exe inventory --write` sorts them"
def entriesEnd : String := "-- END entries"

/-- An entry as a line of the data file. -/
def renderEntry (e : Entry) : String := s!"    (`{e.1}, {e.2.quote}),"

/-- The entries sorted by module name, exact duplicates dropped (what a union merge may leave). Two
reasons for one module are both kept, never one picked: H2 ("listed twice") refuses them. -/
def normaliseEntries (es : List Entry) : List Entry :=
  let sorted := es.mergeSort (fun a b => a.1.toString < b.1.toString ||
    (a.1.toString == b.1.toString && a.2 ≤ b.2))
  sorted.foldr (fun e acc => match acc with
    | e' :: _ => if e == e' then acc else e :: acc
    | [] => [e]) []

#guard normaliseEntries [(`B, "b"), (`A, "a"), (`B, "b")] == [(`A, "a"), (`B, "b")]
#guard (normaliseEntries [(`B, "x"), (`B, "y")]).length == 2
#guard renderEntry (`A.B, "say \"hi\"") == "    (`A.B, \"say \\\"hi\\\"\"),"

/-- **Repeated entries** (`doc/TASK-I5.md` C4): the modules listed more than once with one reason
(exact duplicates, which `normaliseEntries` removes and the tool reports), and those listed with
different reasons (refused, naming every reason: no winner is picked). -/
def repeatedEntries (es : List Entry) : List Name × List (Name × List String) :=
  let mods := (es.map (·.1)).eraseDups
  mods.foldr (fun m (exact, conflicting) =>
    let rs := (es.filter (·.1 == m)).map (·.2)
    if rs.length ≤ 1 then (exact, conflicting)
    else if rs.eraseDups.length == 1 then (m :: exact, conflicting)
    else (exact, (m, rs.eraseDups) :: conflicting)) ([], [])

#guard repeatedEntries [(`A, "a"), (`B, "x"), (`A, "a"), (`B, "y"), (`C, "")] ==
  ([`A], [(`B, ["x", "y"])])

/-- The whole text of `Audit/InventoryExamples.lean` for the entries `es`, normalised. -/
def renderExamplesFile (es : List Entry) : String :=
  "\n".intercalate ([generatedNotice,
    "-- The examples of the module inventory (`Audit/Inventory.lean`): tests, clients, examples, tools.",
    "-- Add an entry as one line between the markers; the rest of this file is rewritten by the tool.",
    "import Audit.Library", "", "namespace Audit.Inventory", "",
    "open Lean Cleap.Meta.Inventory", "",
    "/-- The examples: tests, clients, examples, tools (`Audit/InventoryExamples.lean`, step I4a). -/",
    "def exampleModules : List Entry := [", entriesBegin] ++
    (normaliseEntries es).map renderEntry ++ [entriesEnd, "  ]", "", "end Audit.Inventory"]) ++ "\n"

/-- The entry lines of an examples file (between the markers, trimmed, blank lines dropped), sorted
and without repeats; `none` unless each marker occurs exactly once, in order. -/
def entryLines (text : String) : Option (List String) :=
  match text.splitOn entriesBegin with
  | [_, rest] => match rest.splitOn entriesEnd with
    | [body, _] => some ((body.splitOn "\n").map (·.trim) |>.filter (· ≠ "") |>.eraseDups
        |>.mergeSort (· ≤ ·))
    | _ => none
  | _ => none

/-- **The compiled examples are the file's** (review of PR 246 on I4a): the entry lines of `text`
equal those of `es` as a set. A program built before the file last changed fails this, so it can
neither check nor rewrite the file from a stale list. -/
def entriesMatch (text : String) (es : List Entry) : Option Bool :=
  (entryLines text).map fun ls =>
    ls == ((normaliseEntries es).map (fun e => (renderEntry e).trim) |>.eraseDups |>.mergeSort (· ≤ ·))

#guard entriesMatch (renderExamplesFile [(`B, "b"), (`A, "")]) [(`A, ""), (`B, "b")] == some true
-- A union may leave the lines unsorted and doubled: still the same set.
#guard entriesMatch s!"{entriesBegin}\n  (`B, \"b\"),\n(`A, \"\"),\n(`B, \"b\"),\n{entriesEnd}"
  [(`A, ""), (`B, "b")] == some true
-- An entry added after the program was built.
#guard entriesMatch (renderExamplesFile [(`A, ""), (`C, "")]) [(`A, "")] == some false
-- A doubled marker (a union of two marker edits) is refused.
#guard entriesMatch s!"{entriesBegin}\n{entriesBegin}\n{entriesEnd}" [] == none

/-- The generated files: each module and its whole text. -/
def generatedFiles (examples : List Entry) (tree : List (Name × List Name)) : List (Name × String) :=
  [(auditImportsModule, renderImportsFile
      "What the audit job `Cleap.Bridge.AuditAll` imports: every example module that doesn't import an audit job."
      (auditJobImports examples tree)),
   (e5FixturesAggregator, renderImportsFile
      "Every registration fixture module `Cleap.Bridge.E5Fixtures.*`, so that `#registration_complete` (E9Tests) sees each."
      (e5FixtureImports tree)),
   (`Audit.InventoryExamples, renderExamplesFile examples)]

-- T2 of doc/TASK-I5.md: an exact duplicate left by a union gives one entry and one import.
#guard auditJobImports (normaliseEntries [(`X.T, "t"), (`X.T, "t")]) [(`X.T, [])] == [`X.T]
#guard entryLines (renderExamplesFile [(`X.T, "t"), (`X.T, "t")]) == some [renderEntry (`X.T, "t") |>.trim]

-- T2 of doc/TASK-I5.md: an exact duplicate left by a union gives one entry and one import.
#guard auditJobImports (normaliseEntries [(`X.T, "t"), (`X.T, "t")]) [(`X.T, [])] == [`X.T]
#guard entryLines (renderExamplesFile [(`X.T, "t"), (`X.T, "t")]) == some [renderEntry (`X.T, "t") |>.trim]

end Audit.Inventory
