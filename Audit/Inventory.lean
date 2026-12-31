import Audit.Library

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

-- `exampleModules` is in the module `Audit.InventoryExamples`, which the build writes from the examples' entry files
-- (`Audit/examples/<Module>.entry`, steps I10.3 and I43). What needs it is in `Audit.InventoryAll`.

/-- The negative fixtures (H7): excluded from the production audit by name, never by pattern. Each is imported in
`CleapTests.lean`, directly or through another test, or it is never compiled (`forgottenFixtures`, step I33). -/
def fixtureModules : List Entry := [
    (`AuditFixtures, ""),
    (`AuditFixtures.AxiomFree, ""),
    (`AuditFixtures.Bad, ""),
    (`AuditFixtures.Classical, ""),
    (`AuditFixtures.ClassicalComments, ""),
    (`AuditFixtures.ClassicalText, ""),
    (`AuditFixtures.Recovered, ""),
    (`Cleap.Tests.AuditSelfTest, ""),
    (`Cleap.Tests.AuditSelfTest.Grounds, "check 3's grounds and messages, on axioms of its own (step I23.1, T1, T2)"),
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
marker. That each is in `exampleModules` is checked in `Audit.InventoryTests` and not here: the tool that
generates `exampleModules` compiles this file, so a check here would refuse a new module before it could be added. -/
def stepTestModules : List Name :=
  [`Cleap.Bridge.P15Tests, `Cleap.Bridge.P16Tests, `Cleap.Bridge.P17Tests, `Cleap.Bridge.P18Tests,
    `Cleap.Bridge.P19Tests, `Cleap.Tests.P19Fixtures, `Cleap.Bridge.P20Tests, `Cleap.Bridge.P21Tests,
    `Cleap.Bridge.P22Tests, `Cleap.Bridge.P23Tests, `Cleap.Bridge.P24Tests]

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

/-- The whole inventory for a list of examples: every module with its category and reason. -/
def inventoryOf (examples : List Entry) : List (Name × Category × String) :=
  libraryEntries ++
  examples.map (fun (m, r) => (m, .«example», r)) ++
  fixtureModules.map (fun (m, r) => (m, .fixture, r))

/-! ### The examples' entry files (step I10.3, K5 of doc/TASK-I10.md)

Each example module has one file, `Audit/examples/<Module>.entry`, that holds its reason on one line (empty
when there is none), so two changes that each add an example never edit one file. `lake exe inventory`
reads them, and the build writes `Audit.InventoryExamples` from them, the list that `Audit.Main` and
`Audit.Coverage` compile in. -/

/-- The directory of the entry files, relative to the tree. -/
def entriesDir : String := "Audit/examples"

/-- The entry file of a module, relative to the tree. -/
def entryPath (m : Name) : String := s!"{entriesDir}/{m}.entry"

/-- **One entry file read**: its name and text give an entry, or say what is wrong. The file name is the
module's name and `.entry`; the text is one line, the reason, with no space around it. -/
def parseEntryFile (fileName text : String) : Except String Entry := do
  unless fileName.endsWith ".entry" do
    throw s!"I10: {entriesDir}/{fileName} is not named <Module>.entry"
  let stem := (fileName.dropEnd ".entry".length).copy
  let m := stem.toName
  unless !m.isAnonymous && toString m == stem do
    throw s!"I10: {entriesDir}/{fileName}: `{stem}` is not a module name"
  let reason := text.dropEndWhile (· == '\n') |>.copy
  unless text == reason ++ "\n" && reason.trimAscii.copy == reason && !reason.contains '\n' do
    throw s!"I10: {entriesDir}/{fileName} must hold one line, the reason (or an empty line)"
  return (m, reason)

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
    unless cat.contains m do out := out.push s!"H2: {m} is in no category (add it to the inventory; an example: a file {entryPath m})"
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
`theorem CleapLibraryModule.<n>.<c> : True := trivial` (or the same with `public`) at the start of a line, in order, with the
errors of the reading: a word that is no library category, and a marker that names another module
than `m`. A fact inside a comment would be read too; Lean reads none there, and T2 compares the two
readings. -/
def textFacts (m : Name) (text : String) : List Category × List String := Id.run do
  let mut cats : Array Category := #[]
  let mut errs : Array String := #[]
  let markerPre := "theorem " ++ toString Cleap.Meta.Inventory.markerRoot ++ "."
  for line in text.splitOn "\n" do
    let line := line.trimAsciiEnd.copy
    -- In a file with a `module` header the marker is `public`, so that its importers see it (step I15.3).
    let line := if line.startsWith ("public " ++ markerPre) then (line.drop "public ".length).copy else line
    if line.startsWith "library_module " then
      let w := (line.drop "library_module ".length).trimAscii.copy
      match factCategory? w with
      | some c => cats := cats.push c
      | none => errs := errs.push s!"I9: {m} states `{w}`, which is not a library category"
    else if line.startsWith markerPre then
      let rest := (line.drop markerPre.length).copy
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

/-! ## Generated files (steps I4a and I43, doc/CHECKS.md "Integration rules" rule 4)

Three files are written by every build (the target `write` of the package `lists/`, which runs `lake exe inventory --lists`)
into `.lake/build/lists/`, and are not in git: the audit job's imports (`Cleap.Bridge.AuditAllImports`), the registration
fixtures' aggregator (`Cleap.Bridge.E5Fixtures`) and the list of examples (`Audit.InventoryExamples`). They are functions of
the entry files (step I10.3), the hand lists below and the names in the fixtures' directory. -/

/-- The first line of every generated file. -/
def generatedNotice : String :=
  "-- Written by the build (`lake exe inventory --lists`, step I43; doc/CHECKS.md \"Integration rules\" rule 4). Not in git."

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

/-- **The modules that stand above the audit's subjects and aren't audited** (step I19, K1), each with its
reason. They import everything that the audit job imports, so the job can't import them. Any other module
that gets there by an import line is a lost subject (`lostSubjects`). An entry here has no generated declaration or
proof of its own; `lake exe coverage` checks that. -/
def aboveAudit : List Entry := [
    (`Cleap.Bridge.AuditEqual, "the audit's memos against the reference walks, over the job's roots"),
    (`Cleap.Bridge.E4Boundary, "two structural walks over every generated name that the job visits"),
    (`Cleap.Bridge.P15Inventory, "the programs without keys over everything that the job imports"),
    (`Cleap.Bridge.V18Tests, "the validator on every supported lift that the job imports")
  ]

/-- A shortest path of imports from `m` to a module of `targets`, both ends included; empty if there is none. -/
def importPath (tree : List (Name × List Name)) (targets : NameSet) (m : Name) : List Name := Id.run do
  let imports : NameMap (List Name) := tree.foldl (fun r (m, is) => r.insert m is) {}
  let mut seen : NameSet := NameSet.empty.insert m
  let mut front : List (List Name) := [[m]]
  -- Each round goes one import further, so there are at most as many as modules.
  for _ in [:tree.length + 1] do
    let mut next : List (List Name) := []
    for p in front do
      for i in (imports.find? (p.headD .anonymous)).getD [] do
        if targets.contains i then return (i :: p).reverse
        unless seen.contains i do
          seen := seen.insert i
          next := (i :: p) :: next
    if next.isEmpty then return []
    front := next.reverse
  return []

/-- **Lost subjects** (step I19, K1): `jobs` are the modules that audit and the one that holds their imports,
`audited` is what that module imports, `subjects` is every module that must be audited, and `above` the modules that
aren't, each with its reason. A violation for each subject that `audited` doesn't reach, with the path of imports that
took it out; for each entry of `above` that has no reason, or that no longer stands above the audit. -/
def lostSubjects (tree : List (Name × List Name)) (jobs : NameSet) (audited subjects : List Name)
    (above : List Entry) : List String := Id.run do
  let imports : NameMap (List Name) := tree.foldl (fun r (m, is) => r.insert m is) {}
  let mut reached : NameSet := {}
  let mut front := audited
  for _ in [:tree.length + 1] do
    let new := front.filter (!reached.contains ·)
    if new.isEmpty then break
    reached := new.foldl (·.insert ·) reached
    front := new.flatMap fun m => (imports.find? m).getD []
  let mut out : Array String := #[]
  for m in subjects do
    if jobs.contains m || reached.contains m || above.any (·.1 == m) then continue
    let why := match importPath tree jobs m with
      | [] => "no module that the audit imports reaches it"
      | p => s!"it imports the audit: {" → ".intercalate (p.map toString)}"
    out := out.push s!"I19: {m} is not audited: {why} (cut the import, or give a reason in `aboveAudit`)"
  for (m, r) in above do
    if r.isEmpty then out := out.push s!"I19: {m} is in `aboveAudit` without a reason"
    if (importPath tree jobs m).isEmpty then
      out := out.push s!"I19: {m} is in `aboveAudit` but doesn't import the audit; remove its entry"
  return out.toList

/-- **What the audit job imports**: every example module of the main environment, except the audit jobs, what stands above
them (`aboveAudit`) and the generated module itself, sorted and without repeats. It is computed from the entry files and the
hand lists alone (step I43), so that the build can write it before it compiles anything; `lostSubjects` checks `aboveAudit`
against the import graph. Library modules arrive through these; `lake exe coverage` fails on any generated name that the job
doesn't visit. -/
def auditImports (examples : List Entry) : List Name :=
  let skip : NameSet := (fixtureModules ++ separateModules ++ aboveAudit).foldl (fun s (m, _) => s.insert m)
    (auditJobs.foldl (·.insert ·) (NameSet.empty.insert auditImportsModule))
  (examples.map (·.1)).eraseDups.filter (!skip.contains ·) |>.mergeSort (fun a b => a.toString ≤ b.toString)

/-- The lost subjects of a tree, with the project's lists: the subjects are the main environment, whose complement
is `fixtureModules` and `separateModules`, each entry with its reason. -/
def lostSubjectsOf (examples : List Entry) (tree : List (Name × List Name)) : List String :=
  let skip : NameSet := (fixtureModules ++ separateModules).foldl (fun s (m, _) => s.insert m) {}
  let jobs := auditJobs.foldl (·.insert ·) (NameSet.empty.insert auditImportsModule)
  -- A module that has come to import the audit is on the job's list, and Lake would refuse the cycle: it isn't audited.
  let above := importersOf tree jobs
  lostSubjects tree jobs ((auditImports examples).filter (!above.contains ·)) (((inventoryOf examples).map (·.1)).filter (!skip.contains ·)) aboveAudit

/-- **The fixtures that no build compiles, on purpose** (step I33), each with its reason. -/
def uncompiledFixtures : List Entry := [
    (`AuditFixtures.ClassicalComments, "read as text by scripts/checks.d/010-text-rules.sh"),
    (`AuditFixtures.ClassicalText, "read as text by scripts/checks.d/010-text-rules.sh; it breaks the rule that it tests")
  ]

/-- **Where CI's builds of fixtures start** (step I33): `CleapTests` and every module under `Cleap.Bridge` (its library's
glob) are default targets; scripts/checks.d/020-audit-fixtures.sh builds `AuditFixtures`. -/
def fixtureHead (m : Name) : Bool := m == `CleapTests || m == `AuditFixtures || (`Cleap.Bridge).isPrefixOf m

/-- **Forgotten fixtures** (step I33): each fixture is a head, or a head imports it at some number of steps, or `uncompiled`
gives the reason why not. -/
def forgottenFixtures (tree : List (Name × List Name)) (head : Name → Bool) (fixtures uncompiled : List Entry) : List String :=
  let built (m : Name) := head m || (importersOf tree (NameSet.empty.insert m)).any head
  (fixtures.filter fun (m, _) => !uncompiled.any (·.1 == m) && !built m).map (fun (m, _) =>
    s!"I33: the fixture {m} is compiled by no build: import it in CleapTests.lean, or give a reason in `uncompiledFixtures`") ++
  (uncompiled.filter fun (m, r) => r.isEmpty || built m || !fixtures.any (·.1 == m)).map (fun (m, _) =>
    s!"I33: {m} in `uncompiledFixtures` has no reason, is no fixture, or is compiled after all")

/-- What the aggregator imports: the modules `fixtures` of the directory `Cleap/Bridge/E5Fixtures/`, sorted. -/
def e5FixtureImports (fixtures : List Name) : List Name :=
  fixtures.eraseDups.mergeSort (fun a b => a.toString ≤ b.toString)

/-- The whole text of a generated imports module. -/
def renderImportsFile (purpose : String) (mods : List Name) : String :=
  "\n".intercalate ([generatedNotice, s!"-- {purpose}"] ++ mods.map (fun m => s!"import {m}")) ++ "\n"

#guard renderImportsFile "p" [`B, `C] == s!"{generatedNotice}\n-- p\nimport B\nimport C\n"
#guard (importersOf [(`A, [`J]), (`B, [`A]), (`C, [`D])] (NameSet.empty.insert `J)).toList.length == 2

/-! ### The compiled list of examples (steps I4a, I10.3) -/

/-- An entry as a line of the generated list. -/
def renderEntry (e : Entry) : String := s!"    (`{e.1}, {e.2.quote}),"

/-- The entries sorted by module name. The entry files give each module once. -/
def sortEntries (es : List Entry) : List Entry :=
  es.mergeSort (fun a b => a.1.toString ≤ b.1.toString)

#guard sortEntries [(`B, "b"), (`A, "a")] == [(`A, "a"), (`B, "b")]
#guard renderEntry (`A.B, "say \"hi\"") == "    (`A.B, \"say \\\"hi\\\"\"),"

/-- The import lines of the generated list of examples. -/
def examplesFileImports : List Name := [`Audit.Library]

/-- How many entries one list literal of the generated module holds. Lean elaborates a literal by recursion over it, and one
of some 1,630 entries passes the default `maxRecDepth` (step I49). -/
def blockSize : Nat := 100

/-- `es` in blocks of `size` entries, the last one perhaps shorter. -/
def blocksOf (size : Nat) (es : List Entry) : List (List Entry) :=
  (List.range ((es.length + size - 1) / size)).map fun i => (es.drop (i * size)).take size

#guard blocksOf 2 [] == []
#guard blocksOf 2 [(`A, ""), (`B, "")] == [[(`A, ""), (`B, "")]]
#guard blocksOf 2 [(`A, ""), (`B, ""), (`C, "")] == [[(`A, ""), (`B, "")], [(`C, "")]]
-- Nothing is lost and the order stays, at every length around the edge of a block.
#guard [0, 1, 99, 100, 101, 1650].all fun n =>
  let es : List Entry := (List.range n).map fun i => (Name.mkSimple s!"M{i}", "")
  (blocksOf blockSize es).flatten == es && (blocksOf blockSize es).all (fun b => 0 < b.length && b.length ≤ blockSize)

/-- One block of the generated list, as a definition of its own. -/
def renderBlock (i : Nat) (es : List Entry) : String :=
  "\n".intercalate ([s!"private def block{i} : List Entry := ["] ++ es.map renderEntry ++ ["  ]", ""])

/-- The whole text of the module `Audit.InventoryExamples` for the entries `es`. -/
def renderExamplesFile (es : List Entry) : String :=
  let blocks := blocksOf blockSize (sortEntries es)
  "\n".intercalate ([generatedNotice,
    "-- The examples of the module inventory (`Audit/Inventory.lean`): tests, clients, examples, tools.",
    s!"-- Its source is one file for each module, `{entriesDir}/<Module>.entry` (step I10.3): add an entry there.",
    "\n".intercalate (examplesFileImports.map (s!"import {·}")), "", "namespace Audit.Inventory", "",
    "open Lean Cleap.Meta.Inventory", ""] ++
    blocks.mapIdx renderBlock ++ [
    s!"/-- The examples: tests, clients, examples, tools (from `{entriesDir}/`). -/",
    "def exampleModules : List Entry := [",
    ",\n".intercalate ((List.range blocks.length).map (s!"    block{·}")), "  ].flatten", "", "end Audit.Inventory"]) ++ "\n"

/-- **The generated files** (step I43): each module, what it imports and its whole text, for the examples' entries and the
modules of the fixtures' directory. -/
def generatedFiles (examples : List Entry) (fixtures : List Name) : List (Name × List Name × String) :=
  let job := auditImports examples
  let e5 := e5FixtureImports fixtures
  [(auditImportsModule, job, renderImportsFile
      "What the audit job `Cleap.Bridge.AuditAll` imports: every example module that doesn't import an audit job or this module." job),
   (e5FixturesAggregator, e5, renderImportsFile
      "Every registration fixture module `Cleap.Bridge.E5Fixtures.*`, so that `#registration_complete` (E9Tests) sees each." e5),
   (`Audit.InventoryExamples, examplesFileImports, renderExamplesFile examples)]

/-- Where the build writes the generated files, relative to the project (`srcDir` of the library `AuditLists`). -/
def listsDir : System.FilePath := ".lake/build/lists"

/-- The source file of a module, relative to the project. -/
def sourcePath (m : Name) : System.FilePath :=
  let file : System.FilePath := (m.components.map toString |> String.intercalate "/") ++ ".lean"
  if (generatedFiles [] []).any (·.1 == m) then listsDir / file else file

#guard sourcePath `Audit.Inventory == "Audit/Inventory.lean" && sourcePath auditImportsModule == listsDir / "Cleap/Bridge/AuditAllImports.lean"

end Audit.Inventory
