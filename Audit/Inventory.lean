import Cleap.Meta.Inventory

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

/-- The examples: tests, clients, examples, tools. -/
def exampleModules : List Entry := [
    (`Audit.Contract, "tooling: the owners' contract check of step E6.3"),
    (`Audit.Coverage, ""),
    (`Audit.ExceptionData, "tooling leaf"),
    (`Audit.Exceptions, "tooling leaf"),
    (`Audit.Inventory, ""),
    (`Audit.InventoryMain, ""),
    (`Audit.InventoryTests, "tooling leaf"),
    (`Audit.Main, "tooling leaf"),
    (`Audit.Registration, "tooling: the registration check of step E5.1"),
    (`Audit.TestSubjects, "tooling leaf"),
    (`Audit.Types, "tooling: the type audit of step E6.2"),
    (`Bench, ""),
    (`BenchY4, ""),
    (`Cleap.Bridge.AbsCases, "step A2: absence by a case split, through projections, with two unknowns; imports the library module `Cleap.Bridge.AbsRules`"),
    (`Cleap.Bridge.AbsCasesTests, "the tests of step A2 (T1-T7, J1-J5)"),
    (`Cleap.Bridge.AbsTests, "the tests of step A1 (C1-C5, T1-T5)"),
    (`Cleap.Bridge.AllocRec, "registers a claim for one allocating recursion"),
    (`Cleap.Bridge.AtomPaired, ""),
    (`Cleap.Bridge.AtomPairedGen, ""),
    (`Cleap.Bridge.AtomPairedGenF, "imports the example `Cleap.Bridge.AtomPairedGen` (H3)"),
    (`Cleap.Bridge.AuditAll, ""),
    (`Cleap.Bridge.AuditGates, "the count gate's audit job (step E6.1)"),
    (`Cleap.Bridge.Axioms, "a pin of axioms (step E5.3: example import dropped; a pin is a leaf, J7)"),
    (`Cleap.Bridge.AxiomsOpen, "pins axioms of `Cleap.Bridge.OpenPaired`'s theorems (`#print axioms OpenPaired.b1`, …): the import is used by its commands (step E5.3)"),
    (`Cleap.Bridge.B4Tests, ""),
    (`Cleap.Bridge.B5Tests, ""),
    (`Cleap.Bridge.B6ConflictA, ""),
    (`Cleap.Bridge.B6ConflictAB, "a conflict test: needs the registrations of `B6ConflictA` and `B6ConflictB` (step E5.3)"),
    (`Cleap.Bridge.B6ConflictB, ""),
    (`Cleap.Bridge.B6ConflictBase, ""),
    (`Cleap.Bridge.B6PairEnc, "a test: a swapped encoding the check refuses"),
    (`Cleap.Bridge.B6Tests, ""),
    (`Cleap.Bridge.B6View, ""),
    (`Cleap.Bridge.B6ViewAfter, "imports the example `Cleap.Bridge.B6ViewFacts` (H3)"),
    (`Cleap.Bridge.B6ViewFacts, "registers facts (`attribute [logic_view oneB6]`) of theorems of `Cleap.Bridge.B6View` (step E5.3)"),
    (`Cleap.Bridge.B7Base, ""),
    (`Cleap.Bridge.B7BindingSearch, "a census (step E5.3: example import dropped; a census is a leaf, J7)"),
    (`Cleap.Bridge.B7Decode, "imports the example `Cleap.Bridge.B7Names` (H3)"),
    (`Cleap.Bridge.B7Evidence, "a census of `B6ViewAfter`'s and `B5Tests`' registrations (`#logic_evidence_census`, step E5.3)"),
    (`Cleap.Bridge.B7FastA, "a test of step B7"),
    (`Cleap.Bridge.B7FastB, "a test of step B7"),
    (`Cleap.Bridge.B7Goodness, "checks goodness of `B7Base.b7q`, a query of the example `B7Names` imports (step E5.3)"),
    (`Cleap.Bridge.B7Names, ""),
    (`Cleap.Bridge.B7NamesOne, ""),
    (`Cleap.Bridge.B7Owners, "imports the example `Cleap.Bridge.B7Names` (H3)"),
    (`Cleap.Bridge.B8Abbrev, "a second registration of `qa`'s source, through an abbreviation; the route's lookup only (step B8, Codex review)"),
    (`Cleap.Bridge.B8Bypass, "test only: writes the registry directly, loaded apart from the audit job (step B8, T4/T5)"),
    (`Cleap.Bridge.B8Client, ""),
    (`Cleap.Bridge.B8Diamond, "a local instance changes the fixed statement after registration (step B8)"),
    (`Cleap.Bridge.B8Refusals, ""),
    (`Cleap.Bridge.BoolOwnerNoImport, "a test of step E3 (C8)"),
    (`Cleap.Bridge.BoolOwnerTests, ""),
    (`Cleap.Bridge.CallReading, ""),
    (`Cleap.Bridge.Capability, ""),
    (`Cleap.Bridge.CapabilityFixtures, ""),
    (`Cleap.Bridge.CapabilityRecordTests, ""),
    (`Cleap.Bridge.CaseRecGen, ""),
    (`Cleap.Bridge.CaseRecTests, ""),
    (`Cleap.Bridge.CheckedOps, "imports the example `Cleap.Bridge.CheckedPaired` (H3)"),
    (`Cleap.Bridge.CheckedPaired, ""),
    (`Cleap.Bridge.ClaimsTests, ""),
    (`Cleap.Bridge.ClaimsTypingTests, ""),
    (`Cleap.Bridge.E10Tests, "a test of step E10 (T1-T6): the readable theorem's record, the walk's fuel, owners, public constants"),
    (`Cleap.Bridge.E11Client, "a client naming `N`, `num`, `add`, `gn` at their library homes, through M1's commands (step E11.3, T3)"),
    (`Cleap.Bridge.E3Census, ""),
    (`Cleap.Bridge.E3CompanyV5, ""),
    (`Cleap.Bridge.E3CompanyV7, ""),
    (`Cleap.Bridge.E3Isolation, ""),
    (`Cleap.Bridge.E4Boundary, ""),
    (`Cleap.Bridge.E4Tests, ""),
    (`Cleap.Bridge.E5OwnerScan, "the owner scan on a local instance (step E5.2, C5)"),
    (`Cleap.Bridge.E5Registration, "the registration fixtures of step E5.1"),
    (`Cleap.Bridge.E5Roles, "the role table tests of step E5.4 (C9)"),
    (`Cleap.Bridge.E6Tests, "the owners' contracts and the scoped memo (step E6, T4, T5)"),
    (`Cleap.Bridge.E8Rollback, "tooling: the rollback check of step E8 (T1)"),
    (`Cleap.Bridge.E8SpecClient, "a test of step E8.5: the minimal client of a fixture specialisation"),
    (`Cleap.Bridge.E8SpecProviders, "a test of step E8.5: two providers of one class, fixtures"),
    (`Cleap.Bridge.E8SpecTests, "a test of step E8.5 (T5)"),
    (`Cleap.Bridge.E8Tests, "a test of step E8 (T1-T3)"),
    (`Cleap.Bridge.E9Tests, "a test of step E9 (T1-T6): registration and rollback completeness, the client view"),
    (`Cleap.Bridge.ExtractRecTests, ""),
    (`Cleap.Bridge.ExtractTests, ""),
    (`Cleap.Bridge.FirstPage, "the first page: a query, its source theorem and claims, importing only the library (step V14.4, R6)"),
    (`Cleap.Bridge.G1Mutant, "the mutant test of step G1.4 (T1, Y5)"),
    (`Cleap.Bridge.G1Query, "the query tests of step G1.3 (T2, T4)"),
    (`Cleap.Bridge.G1Scratch, "the scratch test of step G1 (T3)"),
    (`Cleap.Bridge.G2Query, "the query tests of step G2 (T1-T7, B1-B4)"),
    (`Cleap.Bridge.G3Query, "the query tests of step G3 (T1-T6)"),
    (`Cleap.Bridge.G4Query, "the query tests of step G4 (T1-T4, C4-C7)"),
    (`Cleap.Bridge.G4Tutorial, "the tutorial of step G4: a query with a public pair, importing only the generator modules (T2)"),
    (`Cleap.Bridge.G5Pair, "the pair tests of step G5 (G5.0, G5.4, B3): a private unknown beside a public pair, generated (G7.2; hand proofs kept as H1 references)"),
    (`Cleap.Bridge.G5Query, "the query tests of step G5 (G5.0-G5.3, T1-T3): a private witness beside a public number"),
    (`Cleap.Bridge.G6Mixed, "step G6.5 (D3): a number and a pair input in one query, generated (G7.3; hand proofs kept as H1 references)"),
    (`Cleap.Bridge.G6OrderA, "step G6 T1: the graph commands, number route's module imported first"),
    (`Cleap.Bridge.G6OrderB, "step G6 T1: the graph commands, pair route's module imported first"),
    (`Cleap.Bridge.G6T2, "step G6 T2: a number binder with a pair result, and a pair binder with a number result, generated (G7; hand proofs kept as H1 references)"),
    (`Cleap.Bridge.G6Tests, "the tests of step G6 (G6.3, G6.4: owner's bridge part, T3, T4)"),
    (`Cleap.Bridge.G7Client, "the client of step G7 (criterion 2): the joint route through the public commands, importing only the pair route"),
    (`Cleap.Bridge.G7Regressions, "the permanent regressions of step G7.5 (T1-T3, I4)"),
    (`Cleap.Bridge.G7Tests, "the tests of step G7 (T4-T7, refusals, harness negative)"),
    (`Cleap.Bridge.GeneratedEvidenceTests, ""),
    (`Cleap.Bridge.GuardSupp, ""),
    (`Cleap.Bridge.KxChoice, ""),
    (`Cleap.Bridge.LawsDiamond, "a conflict test on `B5Tests`' registrations (step E5.3)"),
    (`Cleap.Bridge.LetFuelCall, ""),
    (`Cleap.Bridge.M1Client, "the client of step M1: one bounded private query through the public commands"),
    (`Cleap.Bridge.M1Tests, "the tests of step M1 (F1-F5, T1-T5, registration, rollback, client view)"),
    (`Cleap.Bridge.MissingReadingTests, ""),
    (`Cleap.Bridge.Mutants, "imports the example `Cleap.Bridge.Paired` (H3)"),
    (`Cleap.Bridge.NEG3Complement, "the tests of step NEG3 (T1-T7, E2-E5)"),
    (`Cleap.Bridge.NEG4Atom, "step NEG4.5: the runtime atom translated to NEG3's bounds example (B6, T7)"),
    (`Cleap.Bridge.NEG4ConflictA, "one of two conflicting negative-claim registrations (step NEG4, T5)"),
    (`Cleap.Bridge.NEG4ConflictB, "the other conflicting negative-claim registration (step NEG4, T5)"),
    (`Cleap.Bridge.NEG4Tests, "the tests of step NEG4 (T1-T7, B3-B5)"),
    (`Cleap.Bridge.NegReply, "absence over an environment query and the reply to a negative request (step G4); imports the example `Cleap.Bridge.GraphPair` (H3)"),
    (`Cleap.Bridge.NegTable, "the declared rule table and the reply computed from a request and one run (step R1); imports the example `Cleap.Bridge.NegReply` (H3)"),
    (`Cleap.Bridge.NegTableGen, "the commands `#logic_neg_table` and `#logic_neg_show` (step R1); imports the example `Cleap.Bridge.GraphGenPair` (H3)"),
    (`Cleap.Bridge.OpenPaired, ""),
    (`Cleap.Bridge.P10Tests, ""),
    (`Cleap.Bridge.P11Alias, ""),
    (`Cleap.Bridge.P11Client, ""),
    (`Cleap.Bridge.P11Mutants, ""),
    (`Cleap.Bridge.P11Query, ""),
    (`Cleap.Bridge.P11Surface, ""),
    (`Cleap.Bridge.P12Tests, ""),
    (`Cleap.Bridge.P15Inventory, "the keys inventory of step P15.1 over the audit job's imports: imports `Cleap.Bridge.AuditAll` (H3)"),
    (`Cleap.Bridge.P15Tests, "imports the example `Cleap.Bridge.P12Tests` (H3)"),
    (`Cleap.Bridge.P16Tests, "the tests of step P16 (T1-T4); imports the example `Cleap.Bridge.P15Tests` (H3)"),
    (`Cleap.Bridge.P6Client, ""),
    (`Cleap.Bridge.PairCheckedEx, ""),
    (`Cleap.Bridge.PairEnvGenTests, ""),
    (`Cleap.Bridge.PairEnvGuardTests, ""),
    (`Cleap.Bridge.PairEnvTests, ""),
    (`Cleap.Bridge.PairFrameTests, ""),
    (`Cleap.Bridge.PairGenDryRun, "imports the example `Cleap.Bridge.S5Call5` (H3)"),
    (`Cleap.Bridge.PairGenPins, "pins of `S5Guard`'s and `LetFuelCall`'s generated pairing (step E5.3)"),
    (`Cleap.Bridge.PairGenReg, ""),
    (`Cleap.Bridge.PairGenTests, ""),
    (`Cleap.Bridge.PairIterates, ""),
    (`Cleap.Bridge.PairOutside, "imports the example `Cleap.Bridge.PairFrameTests` (H3)"),
    (`Cleap.Bridge.PairRecGen, ""),
    (`Cleap.Bridge.PairRouteClient, ""),
    (`Cleap.Bridge.PairRunP8, "step P8's one constrained pair through the running search"),
    (`Cleap.Bridge.PairRunP8Source, "imports the example `Cleap.Bridge.PairRunP8` (H3)"),
    (`Cleap.Bridge.PairSourceGen, ""),
    (`Cleap.Bridge.PairSourceNest, ""),
    (`Cleap.Bridge.PairTypingTests, ""),
    (`Cleap.Bridge.PairUnifyGen, ""),
    (`Cleap.Bridge.Paired, "imports the example `Cleap.Bridge.Target` (H3)"),
    (`Cleap.Bridge.ProdCoreOnly, "a test of step P6 (I4)"),
    (`Cleap.Bridge.ProdDiamond, "imports the example `Cleap.Bridge.ProdLegA` (H3)"),
    (`Cleap.Bridge.ProdLegA, ""),
    (`Cleap.Bridge.ProdLegB, ""),
    (`Cleap.Bridge.ProdNoOwner, "a test of the product owner"),
    (`Cleap.Bridge.ProdOwnerOnly, "a test of the product owner"),
    (`Cleap.Bridge.R1Client, "the client of step R1: the public pair's declared table and generated replies (T4, T5, A4, A5, T7)"),
    (`Cleap.Bridge.R1Tests, "the tests of step R1 (T1-T3, T6, refusals, registration, rollback)"),
    (`Cleap.Bridge.R2Tests, "the tests of step R2 (T1-T8, C3 for the generated query)"),
    (`Cleap.Bridge.ReadSetTerm, ""),
    (`Cleap.Bridge.ReadingDiagnosticsTests, ""),
    (`Cleap.Bridge.ReadingTests, ""),
    (`Cleap.Bridge.RecPaired, ""),
    (`Cleap.Bridge.S10Surface, "step S10's surface pins (I7)"),
    (`Cleap.Bridge.S10Tests, "step S10's tests: legality per reference"),
    (`Cleap.Bridge.S11Tests, "step S11's tests: one preparation per visited post"),
    (`Cleap.Bridge.S12Tests, "step S12's tests: one decision in the pruned visit"),
    (`Cleap.Bridge.S5Call5, ""),
    (`Cleap.Bridge.S5Guard, ""),
    (`Cleap.Bridge.SlotA, ""),
    (`Cleap.Bridge.SlotAB, "imports the example `Cleap.Bridge.SlotA` (H3)"),
    (`Cleap.Bridge.SlotB, ""),
    (`Cleap.Bridge.SlotBA, "imports the example `Cleap.Bridge.SlotB` (H3)"),
    (`Cleap.Bridge.SlotSurvivor, "a test of slot survival on `B5Tests`' registrations (step E5.3)"),
    (`Cleap.Bridge.SumChoice, ""),
    (`Cleap.Bridge.SumToOpen, ""),
    (`Cleap.Bridge.T6Joint, ""),
    (`Cleap.Bridge.T6Run, ""),
    (`Cleap.Bridge.Target, ""),
    (`Cleap.Bridge.TargetCompare, "tooling: the comparison harness of step G7.1 (generated statement against its hand target)"),
    (`Cleap.Bridge.TypingSourceTests, ""),
    (`Cleap.Bridge.U1Tests, "the user layer's tests (step U1: T1-T3, T5, G3)"),
    (`Cleap.Bridge.U2Tests, "the readable graph with numerals and a private unknown (step U2: E3, E4, T1-T4)"),
    (`Cleap.Bridge.V10Tests, ""),
    (`Cleap.Bridge.V11Tests, ""),
    (`Cleap.Bridge.V14Tests, "atoms of several terms, the independent-pair mutant, refusals (step V14, T1-T4)"),
    (`Cleap.Bridge.V2Regressions, ""),
    (`Cleap.Bridge.V5Client, ""),
    (`Cleap.Bridge.V5Emission, ""),
    (`Cleap.Bridge.V7Client, ""),
    (`Cleap.Bridge.V7Controls, "imports the example `Cleap.Bridge.V5Client` (H3)"),
    (`Cleap.Bridge.V7Tests, ""),
    (`Cleap.Bridge.V8Tests, ""),
    (`Cleap.Source.Axioms, "axiom pins of the source semantics' tests"),
    (`Cleap.Source.Controls, "tests of the source semantics"),
    (`Cleap.Source.Examples, "step S1's distinguishing examples; what the library uses moved to `Cleap.Source.Witnesses` (step E5.3, J8)"),
    (`Cleap.Source.UnknownControls, "tests of the source semantics"),
    (`Cleap.Tests.Admissible, ""),
    (`Cleap.Tests.AltBound, ""),
    (`Cleap.Tests.AtomSurface, ""),
    (`Cleap.Tests.Audit, ""),
    (`Cleap.Tests.AuditCycle, ""),
    (`Cleap.Tests.Basic, ""),
    (`Cleap.Tests.Boundaries, ""),
    (`Cleap.Tests.Branch, ""),
    (`Cleap.Tests.Capability, ""),
    (`Cleap.Tests.CapabilityRecordChecked, ""),
    (`Cleap.Tests.Capsule, ""),
    (`Cleap.Tests.CapsuleCount, ""),
    (`Cleap.Tests.Combinations, ""),
    (`Cleap.Tests.Connect, ""),
    (`Cleap.Tests.Constrained, ""),
    (`Cleap.Tests.Constraints, ""),
    (`Cleap.Tests.Correspondence, ""),
    (`Cleap.Tests.Cost, ""),
    (`Cleap.Tests.Counters, ""),
    (`Cleap.Tests.DeliveryPolicy, ""),
    (`Cleap.Tests.Derive, ""),
    (`Cleap.Tests.E7Shape, "one product TypedShape with both owner modules; no record of selections (step E7)"),
    (`Cleap.Tests.E7ShapeGen, "the product's TypedShape with only Cleap.Std.ProdGen imported (step E7.1)"),
    (`Cleap.Tests.E7ShapeInst, "the product's TypedShape with only Cleap.Std.ProdInst imported (step E7.1)"),
    (`Cleap.Tests.EmptyLog, ""),
    (`Cleap.Tests.Evidence, ""),
    (`Cleap.Tests.ExactStore, ""),
    (`Cleap.Tests.Exhibits, ""),
    (`Cleap.Tests.Fairness, ""),
    (`Cleap.Tests.Grounding, ""),
    (`Cleap.Tests.IndexedRounds, ""),
    (`Cleap.Tests.IntervalCloser, ""),
    (`Cleap.Tests.IntervalRefine, ""),
    (`Cleap.Tests.K7Rounds, ""),
    (`Cleap.Tests.LocalDiscovery, ""),
    (`Cleap.Tests.Milestone, ""),
    (`Cleap.Tests.Names, ""),
    (`Cleap.Tests.NamesDefs, ""),
    (`Cleap.Tests.NegProjection, ""),
    (`Cleap.Tests.Negation, ""),
    (`Cleap.Tests.OpenAnswer, ""),
    (`Cleap.Tests.Operators, ""),
    (`Cleap.Tests.ParPrune, ""),
    (`Cleap.Tests.Parallel, ""),
    (`Cleap.Tests.ParallelTasks, ""),
    (`Cleap.Tests.Precondition, ""),
    (`Cleap.Tests.Prediction, ""),
    (`Cleap.Tests.ProdP4, ""),
    (`Cleap.Tests.ProdP5, ""),
    (`Cleap.Tests.Prune, ""),
    (`Cleap.Tests.Q16, ""),
    (`Cleap.Tests.RegressCore, ""),
    (`Cleap.Tests.RegressFuns, ""),
    (`Cleap.Tests.RegressTypes, ""),
    (`Cleap.Tests.ReservePolicy, ""),
    (`Cleap.Tests.ResourceContracts, ""),
    (`Cleap.Tests.Review, ""),
    (`Cleap.Tests.Rigid, ""),
    (`Cleap.Tests.RigidInstances, ""),
    (`Cleap.Tests.Rounds, ""),
    (`Cleap.Tests.RunGenerated, ""),
    (`Cleap.Tests.RunTheorem, ""),
    (`Cleap.Tests.S5Evidence, ""),
    (`Cleap.Tests.S5Keys, ""),
    (`Cleap.Tests.S5Legal, ""),
    (`Cleap.Tests.ScopedConservation, ""),
    (`Cleap.Tests.ScopedProducts, ""),
    (`Cleap.Tests.SearchDiff, ""),
    (`Cleap.Tests.Shapes, ""),
    (`Cleap.Tests.Sharing, ""),
    (`Cleap.Tests.Solver, ""),
    (`Cleap.Tests.SolverProgress, ""),
    (`Cleap.Tests.SortedAnswers, ""),
    (`Cleap.Tests.StoreBuilt, ""),
    (`Cleap.Tests.SumTo, ""),
    (`Cleap.Tests.Surface, ""),
    (`Cleap.Tests.Witness, ""),
    (`CleapCompat.With, ""),
    (`CleapCompat.Without, ""),
    (`CleapTests, ""),
    (`Experiments, ""),
    (`Experiments.Audit, ""),
    (`Experiments.AuditSelfTest, ""),
    (`Experiments.Meta.Audit, ""),
    (`Experiments.Meta.Ext, ""),
    (`Experiments.Meta.LiftFun, ""),
    (`Experiments.Meta.LiftType, ""),
    (`Experiments.Meta.LogicDef, ""),
    (`Experiments.Meta.Shape, ""),
    (`Experiments.Meta.Testing, ""),
    (`Experiments.Meta.Tier, ""),
    (`Experiments.Placeholders, ""),
    (`Experiments.Prelude, ""),
    (`Experiments.X1.Choice, ""),
    (`Experiments.X1.Surface, ""),
    (`Experiments.X2.Defs, ""),
    (`Experiments.X2.Names, ""),
    (`Experiments.X3.Types, ""),
    (`Experiments.X4.Core, ""),
    (`Experiments.X4.IR, ""),
    (`Experiments.X4.Skeletons, ""),
    (`Experiments.X5.Tiers, ""),
    (`KicsLean, "the library root, an aggregator that imports the runtime's tests"),
    (`KicsLean.EqualityTests, ""),
    (`KicsLean.GoodPrograms, "imports the example `KicsLean.Tests` (H3)"),
    (`KicsLean.ProductQueries, "closed reference programs pairSucc, pairFresh, pairDiag over N.L with theorems (step R2); was runtime until E4.5 (H5)"),
    (`KicsLean.ReferenceMilestone, ""),
    (`KicsLean.RigidTests, ""),
    (`KicsLean.S9Matrix, "step S9's tests at the pair post"),
    (`KicsLean.SortedTests, ""),
    (`KicsLean.Tests, "")
  ]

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
    (`Cleap.Tests.E10PublicConst, "a generated statement that reaches a test constant (step E10.5, T6)"),
    (`Cleap.Tests.E10RogueBridge, "a bridge-class instance on an owned lift outside its bridge part (step E10.4, T5)"),
    (`Cleap.Tests.E11ClientAB, "a client of the number owner's bridge part and a competing instance, owner first (step E11.2, T2)"),
    (`Cleap.Tests.E11ClientBA, "the same client, competing instance first (step E11.2, T2)"),
    (`Cleap.Tests.E11PublicConst, "the old name of the addition, reached by a generated statement, with no allowance left (step E11.3, T4)"),
    (`Cleap.Tests.E11RogueNumber, "instances on the owned number lift outside its owner and bridge part (step E11, T1, T2)"),
    (`Cleap.Tests.E5RogueInstance, "an instance on an owned lift outside its owner (step E5.2, C4)"),
    (`Cleap.Tests.E6GateFixture, "a declared count gate, audited by no production job (step E6.1, T2)"),
    (`Cleap.Tests.E6GateJob, "a job that imports a gate and doesn't audit it (step E6.1, T2)"),
    (`Cleap.Tests.E6GateJobGated, "T2's control: the same job with the gate audit (step E6.1)"),
    (`Cleap.Tests.E6GateJobLate, "a bypass declared after the gate audit, which must not count as audited (step E6.1)"),
    (`Cleap.Tests.E7GateBypass, "the count gate's three deliberate bypasses, out of every production module (step E7.2)")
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
  [`Audit.Coverage, `Audit.Types, `Cleap.Meta.Audit, `Cleap.Meta.CountGate, `Cleap.Meta.Ext]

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

end Audit.Inventory
