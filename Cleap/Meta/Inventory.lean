import Lean

/-!
# Cleap.Meta.Inventory: the library part of the module inventory (step E4, H1–H3)

doc/TASK-E4.md H1. Every module of the project has exactly one *category*. This module holds the
categories, the import rule between them (H3), and the modules of the four **library** categories,
one entry per line, sorted. The example and fixture entries, the excepted edges and the audit's jobs
are in `Audit/Inventory.lean`, which imports this module; together the two lists are the inventory
(Fable's ruling on E4, 1). The split keeps the generator's closure small: adding a test or an example
edits only `Audit/Inventory.lean`, which nothing in the library imports.

The library list is read by the checks and by two policies (E4.4, H9): which dependencies a claim's
record lists as evidence, and where the audit's structural walk goes. A module that is not in the
library list (an example, a fixture, or a client's own module) is treated the same by both policies,
so no import can change a verdict (V2).

Imports nothing from the project: `lake exe inventory` builds it, and the import check runs, without
building the rest (Fable's ruling, 4).
-/

namespace Cleap.Meta.Inventory

open Lean

/-- The categories of H1. -/
inductive Category where
  /-- The verified runtime: `KicsLean` without its tests, `Cleap.Prelude*`, and runtime helpers. -/
  | runtime
  /-- The source semantics (L15, D34): judges the implementation, so it imports none of it. -/
  | source
  /-- The generator's metaprograms, and the owned lifts shipped with it (`Cleap.Std`'s lifts). -/
  | generator
  /-- The reusable bridge between the source semantics and the generated code. -/
  | bridge
  /-- Tests, examples, clients, tools: everything a library module must not import. -/
  | «example»
  /-- Negative fixtures, which the checks expect to fail (H7). -/
  | fixture
  deriving DecidableEq, Repr, Inhabited

/-- The four library categories. -/
def Category.isLibrary : Category → Bool
  | .runtime | .source | .generator | .bridge => true
  | .«example» | .fixture => false

/-- How a category is written in messages. -/
def Category.describe : Category → String
  | .runtime => "runtime"
  | .source => "source"
  | .generator => "generator"
  | .bridge => "reusable bridge"
  | .«example» => "example"
  | .fixture => "fixture"

/-- **The import rule (H3)**: whether a module of the first category may import one of the second.
Examples and fixtures import anything; nothing but examples and fixtures imports them. The source
semantics imports only itself, the runtime only itself, and the generator neither the source nor the
bridge (the lakefile's comment on `CleapBridge`, checked here for the first time). Lean's toolchain
(`Init`, `Std`, `Lean`, `Lake`) is outside the table; `scripts/check-source-deps.sh` keeps the source
semantics' stricter allowlist of it. -/
def mayImport : Category → Category → Bool
  | .«example», _ | .fixture, _ => true
  | .source, .source => true
  | .runtime, .runtime => true
  | .generator, .runtime | .generator, .generator => true
  | .bridge, .runtime | .bridge, .source | .bridge, .generator | .bridge, .bridge => true
  | _, _ => false

/-- An entry of the inventory: a module, and the reason for its category where it is not obvious
(H5: required for a library module whose name says Example, Test or Milestone). -/
abbrev Entry := Name × String

/-- The runtime's modules. -/
def runtimeModules : List Entry := [
    (`Cleap.Placeholders, ""),
    (`Cleap.Prelude, ""),
    (`Cleap.PreludeAlts, ""),
    (`Cleap.PreludeProofs, ""),
    (`Cleap.PreludeTyping, ""),
    (`Cleap.Std.Ground, "imports only the runtime"),
    (`Cleap.Std.HoleSW, "imports only the runtime; imported by `Cleap.Meta.Connect`"),
    (`KicsLean.Accumulated, ""),
    (`KicsLean.Agreement, ""),
    (`KicsLean.AliasBranch, ""),
    (`KicsLean.AliasMatrix, ""),
    (`KicsLean.AltBound, ""),
    (`KicsLean.Answers, ""),
    (`KicsLean.AtomGuard, ""),
    (`KicsLean.AtomTheory, ""),
    (`KicsLean.BoolUnifyMono, ""),
    (`KicsLean.Branch, ""),
    (`KicsLean.BranchDelivery, ""),
    (`KicsLean.BranchPar, ""),
    (`KicsLean.BranchParTasks, ""),
    (`KicsLean.BranchPrune, ""),
    (`KicsLean.BranchReserve, ""),
    (`KicsLean.BranchRounds, ""),
    (`KicsLean.BranchSearch, ""),
    (`KicsLean.BranchTransport, ""),
    (`KicsLean.Canonize, ""),
    (`KicsLean.Capability, ""),
    (`KicsLean.Capsule, ""),
    (`KicsLean.CapsuleCount, ""),
    (`KicsLean.Complement, ""),
    (`KicsLean.Completeness, ""),
    (`KicsLean.Constrained, ""),
    (`KicsLean.Core, ""),
    (`KicsLean.Cost, ""),
    (`KicsLean.Counters, ""),
    (`KicsLean.DeliveryPolicy, ""),
    (`KicsLean.DepthFirst, ""),
    (`KicsLean.Derive, ""),
    (`KicsLean.Equality, ""),
    (`KicsLean.ExactStore, ""),
    (`KicsLean.ExtremalCloser, ""),
    (`KicsLean.Fair, ""),
    (`KicsLean.FairDiscovery, ""),
    (`KicsLean.FairSound, ""),
    (`KicsLean.GoodGeneric, ""),
    (`KicsLean.Goodness, ""),
    (`KicsLean.Graph, ""),
    (`KicsLean.Grounding, ""),
    (`KicsLean.IndexedRounds, ""),
    (`KicsLean.IntervalCloser, ""),
    (`KicsLean.IntervalRefine, ""),
    (`KicsLean.Invariants, ""),
    (`KicsLean.KeyShape, ""),
    (`KicsLean.Legal, ""),
    (`KicsLean.LegalHole, ""),
    (`KicsLean.Levels, ""),
    (`KicsLean.Lifted, ""),
    (`KicsLean.Linear, ""),
    (`KicsLean.LocalDiscovery, ""),
    (`KicsLean.Meaning, ""),
    (`KicsLean.MonoGeneric, ""),
    (`KicsLean.MonoSem, ""),
    (`KicsLean.NegCertified, ""),
    (`KicsLean.NegProjection, ""),
    (`KicsLean.Negation, ""),
    (`KicsLean.Numerals, "the runtime's numeral (E4.5), moved out of the milestone"),
    (`KicsLean.OpenAnswer, ""),
    (`KicsLean.Order, ""),
    (`KicsLean.PairField, ""),
    (`KicsLean.Parallel, ""),
    (`KicsLean.ParallelTasks, ""),
    (`KicsLean.Prediction, ""),
    (`KicsLean.Prepare, ""),
    (`KicsLean.Products, ""),
    (`KicsLean.Proofs, ""),
    (`KicsLean.RefSolver, ""),
    (`KicsLean.Reference, ""),
    (`KicsLean.Rigid, ""),
    (`KicsLean.RigidCond, ""),
    (`KicsLean.RigidGood, ""),
    (`KicsLean.RigidMono, ""),
    (`KicsLean.RigidProofs, ""),
    (`KicsLean.S7Matrix, ""),
    (`KicsLean.S8Matrix, ""),
    (`KicsLean.Schedule, ""),
    (`KicsLean.ScopedRepair, ""),
    (`KicsLean.Search, ""),
    (`KicsLean.SearchSound, ""),
    (`KicsLean.SemLemmas, ""),
    (`KicsLean.Solver, ""),
    (`KicsLean.SolverProgress, ""),
    (`KicsLean.SortCounterexample, ""),
    (`KicsLean.SortedAnswers, ""),
    (`KicsLean.SortedGeneric, ""),
    (`KicsLean.SortedModel, ""),
    (`KicsLean.SortedSearch, ""),
    (`KicsLean.SortedUnify, ""),
    (`KicsLean.Sorts, ""),
    (`KicsLean.SplitComplete, ""),
    (`KicsLean.StoreBuilt, ""),
    (`KicsLean.Transport, ""),
    (`KicsLean.Unification, ""),
    (`KicsLean.WellScoped, "")
  ]

/-- The source semantics' modules. -/
def sourceModules : List Entry := [
    (`Cleap.Source.Checked, ""),
    (`Cleap.Source.PairObs, ""),
    (`Cleap.Source.Recursion, ""),
    (`Cleap.Source.Renaming, ""),
    (`Cleap.Source.Semantics, ""),
    (`Cleap.Source.Syntax, ""),
    (`Cleap.Source.Unknowns, ""),
    (`Cleap.Source.Value, ""),
    (`Cleap.Source.Witnesses, "terms the library states facts against: `v0`, `same`, E1, E5 (step E5.3, J8)")
  ]

/-- The generator's modules, and the owned lifts shipped with it. -/
def generatorModules : List Entry := [
    (`Cleap, ""),
    (`Cleap.Meta.Admissible, ""),
    (`Cleap.Meta.Alts, ""),
    (`Cleap.Meta.Atomic, ""),
    (`Cleap.Meta.Audit, ""),
    (`Cleap.Meta.Capability, ""),
    (`Cleap.Meta.CaseTree, ""),
    (`Cleap.Meta.Connect, ""),
    (`Cleap.Meta.CountGate, ""),
    (`Cleap.Meta.Evidence, ""),
    (`Cleap.Meta.Ext, ""),
    (`Cleap.Meta.Goodness, ""),
    (`Cleap.Meta.Inventory, ""),
    (`Cleap.Meta.Keys, ""),
    (`Cleap.Meta.Legal, ""),
    (`Cleap.Meta.Lift, ""),
    (`Cleap.Meta.Messages, "the option of the short and the long message mode (step U1.3)"),
    (`Cleap.Meta.MonoTac, ""),
    (`Cleap.Meta.Names, ""),
    (`Cleap.Meta.NegClaim, ""),
    (`Cleap.Meta.ParamEvidence, ""),
    (`Cleap.Meta.Plan, ""),
    (`Cleap.Meta.Provider, "one provider for a derived lemma: `#logic_provider`, `#provider_check` (step E13.2)"),
    (`Cleap.Meta.Shape, ""),
    (`Cleap.Meta.Surface, ""),
    (`Cleap.Meta.Types, ""),
    (`Cleap.Meta.Typing, ""),
    (`Cleap.Std.Add, "a @[logic] library function over the owned lift `Cleap.Std.Peano`"),
    (`Cleap.Std.Bool, "owned lift shipped with the generator; derived with it"),
    (`Cleap.Std.Contract, "the owners' capability contracts, as data (step E6.3)"),
    (`Cleap.Std.Peano, "owned lift shipped with the generator; derived with it"),
    (`Cleap.Std.Prod, "owned lift shipped with the generator (the product)"),
    (`Cleap.Std.ProdBranch, "owned lift shipped with the generator (the product)"),
    (`Cleap.Std.ProdCore, "owned lift shipped with the generator (the product)"),
    (`Cleap.Std.ProdDemand, "the product owner's demand bound (P10.1), an owned lift's instance"),
    (`Cleap.Std.ProdGen, "the product owner's facts for the generator's walks on a pair result (P10.3)"),
    (`Cleap.Std.ProdInst, "owned lift shipped with the generator (the product)"),
    (`Cleap.Std.ProdJoint, "owned lift shipped with the generator (the product)"),
    (`Cleap.Std.ProdLegal, "the product owner's legality and its probe (P11.1)"),
    (`Cleap.Std.ProdModel, "owned lift shipped with the generator (the product)"),
    (`Cleap.Std.ProdProj, "the product owner's projections of an unopened pair, read as atom operands (P11.0)"),
    (`Cleap.Std.ProdProjSem, "the meaning of a pair hole and its projections (P11)"),
    (`Cleap.Std.ProdStep, "owned lift shipped with the generator (the product)")
  ]

/-- The reusable bridge's modules. -/
def bridgeModules : List Entry := [
    (`Cleap.Bridge.AbsRules, "step A1's rules of absence, indexed by certificate; reusable since step R2.6"),
    (`Cleap.Bridge.AbsSearch, "the admissible certificates and the search by root of step R2 (B3-B6, C1, C2)"),
    (`Cleap.Bridge.AddRefRec, "the provider of the addition's derived lemma `Cleap.Std.add.toRef_rec` (step E13.1)"),
    (`Cleap.Bridge.Binder, "the typed public binder of step G6 (D1, D2): laws, selections, the number and pair instances"),
    (`Cleap.Bridge.BitType, "the type `Bit` and its encoding, owned by the library since step G6.3 (the pair readers have rules for it)"),
    (`Cleap.Bridge.CaseRec, ""),
    (`Cleap.Bridge.CaseRecIndexed, ""),
    (`Cleap.Bridge.CheckedOp, ""),
    (`Cleap.Bridge.ChoiceBind, "a non-deterministic dependent binding: one runtime term with a footprint, the sequential rule, C3's instance (step G9.3); the field rule of a shared choice, `Reads` (step G10.1)"),
    (`Cleap.Bridge.ChoicePick, "the value of a shared binary choice, picked by one decision on its root (step G10.1)"),
    (`Cleap.Bridge.CoverJoint, ""),
    (`Cleap.Bridge.DetBind, "a deterministic dependent binding: the law `DetT` (step G9.2)"),
    (`Cleap.Bridge.DetTrack, "a deterministic binding read by the one shared runtime term (step G9.2)"),
    (`Cleap.Bridge.Encoding, ""),
    (`Cleap.Bridge.Extract, ""),
    (`Cleap.Bridge.Faithful, ""),
    (`Cleap.Bridge.FaithfulProd, ""),
    (`Cleap.Bridge.Graph, ""),
    (`Cleap.Bridge.GraphDecide, "the request `#logic_graph_decide`: a point of a graph decided from its readable theorem (step G10.2)"),
    (`Cleap.Bridge.GraphGen, "the generator commands `#logic_graph`, `#logic_graph_sound`, `#logic_graph_covers` (steps G1.3, G2); imports the bridge"),
    (`Cleap.Bridge.GraphGenPair, "the pair route of the graph commands (steps G4, G6)"),
    (`Cleap.Bridge.GraphPair, "the graph of an environment query from readers (steps G4, G5)"),
    (`Cleap.Bridge.GraphPrivs, "two private binders: the simultaneous extension and the choice by dependence (step G8.3)"),
    (`Cleap.Bridge.GraphRead, "the readable graph: deterministic bodies evaluated to an approximant, atoms read as arithmetic (step U1.4)"),
    (`Cleap.Bridge.GraphTele, "the private bindings as one typed telescope: realisation, soundness, coverage (steps G9.2, G9.4)"),
    (`Cleap.Bridge.LinBounds, "unary bounds and their complement, the bound of a linear relation; from the examples of steps NEG3 and NEG4 (step R2.6)"),
    (`Cleap.Bridge.NEG4Absence, ""),
    (`Cleap.Bridge.NoAtomRules, ""),
    (`Cleap.Bridge.PVal, ""),
    (`Cleap.Bridge.PairCase, ""),
    (`Cleap.Bridge.PairChecked, ""),
    (`Cleap.Bridge.PairComplete, ""),
    (`Cleap.Bridge.PairCompleteF, ""),
    (`Cleap.Bridge.PairEnv, "reusable since step G6.3"),
    (`Cleap.Bridge.PairEnvAtom, "reusable since step G6.3"),
    (`Cleap.Bridge.PairEnvAtomField, "the class `AtomField`, below the number owner's bridge part (step E11.2)"),
    (`Cleap.Bridge.PairEnvAtomMixed, "the mixed atom reader of step G5.4; reusable since step G6.3"),
    (`Cleap.Bridge.PairEnvGuard, "reusable since step G6.3"),
    (`Cleap.Bridge.PairEnvJoint, "reusable since step G6.3"),
    (`Cleap.Bridge.PairEnvKit, "reusable since step G6.3 (the example `Cleap.Tests.OpenAnswer` no longer imported; `Bit` from `Cleap.Bridge.BitType`)"),
    (`Cleap.Bridge.PairFrame, "reusable since step G6.3 (the example `Cleap.Tests.OpenAnswer` no longer imported)"),
    (`Cleap.Bridge.PairGenRules, ""),
    (`Cleap.Bridge.PairLetF, ""),
    (`Cleap.Bridge.PairRec, ""),
    (`Cleap.Bridge.PairRecRules, ""),
    (`Cleap.Bridge.PairResultRun, ""),
    (`Cleap.Bridge.PairRoute, ""),
    (`Cleap.Bridge.PairRouteAt, ""),
    (`Cleap.Bridge.PairSound, ""),
    (`Cleap.Bridge.PairSource, ""),
    (`Cleap.Bridge.PairSourceLemma, ""),
    (`Cleap.Bridge.PairUnify, "the bind guard's rules beside atoms; reusable since step E5.3 (example import dropped, nothing of it used; no instance, attribute or registration)"),
    (`Cleap.Bridge.PathRun, ""),
    (`Cleap.Bridge.PeanoBridge, "the number owner's bridge part: its instances of bridge classes on `N.L` (step E11.2)"),
    (`Cleap.Bridge.Printer, "the printer of source terms with the skeleton's names (step U1.2); no theorem reads its output"),
    (`Cleap.Bridge.ReachSupp, ""),
    (`Cleap.Bridge.RecLSLift, ""),
    (`Cleap.Bridge.RecSupply, ""),
    (`Cleap.Bridge.Regions, ""),
    (`Cleap.Bridge.SourceTrees, ""),
    (`Cleap.Bridge.StableIdentity, ""),
    (`Cleap.Bridge.Statement, ""),
    (`Cleap.Meta.PairEnvEmit, "the pair source emitter of step V9; imports the bridge; reusable since step G6.3"),
    (`Cleap.Meta.PairGen, "imports the bridge; not reachable from the root `Cleap`"),
    (`Cleap.Meta.PairTarget, "imports the bridge; not reachable from the root `Cleap`")
  ]

/-- The library entries with their categories. -/
def libraryEntries : List (Name × Category × String) :=
  runtimeModules.map (fun (m, r) => (m, .runtime, r)) ++
  sourceModules.map (fun (m, r) => (m, .source, r)) ++
  generatorModules.map (fun (m, r) => (m, .generator, r)) ++
  bridgeModules.map (fun (m, r) => (m, .bridge, r))

/-- The library modules, as a set (build it once per walk). -/
def librarySet : NameSet :=
  libraryEntries.foldl (fun s (m, _, _) => s.insert m) {}

/-- **The metaprograms** (Fable's ruling 3 on E4): library modules of the generator or the bridge
whose findings under R2 (non-total declarations) and R6 (non-structural) are waived by `lake exe audit`, since
metaprograms run at elaboration and are not verified code; every other rule applies to them. Exactly
the modules with such a finding; a listed module without one is a violation (stale). Sorted. -/
def metaprograms : List Name := [
  `Cleap.Meta.Alts,
  `Cleap.Meta.Audit,
  `Cleap.Meta.CaseTree,
  `Cleap.Meta.Evidence,
  `Cleap.Meta.Goodness,
  `Cleap.Meta.Keys,
  `Cleap.Meta.Lift,
  `Cleap.Meta.MonoTac,
  `Cleap.Meta.Names,
  `Cleap.Meta.PairEnvEmit,
  `Cleap.Meta.PairGen,
  `Cleap.Meta.PairTarget,
  `Cleap.Meta.Plan,
  `Cleap.Meta.Surface,
  `Cleap.Meta.Types,
  `Cleap.Meta.Typing]

/-- Lean's toolchain: library for both policies, by prefix (the only prefix rule). -/
def toolchainRoots : List Name := [`Init, `Std, `Lean, `Lake]

/-- Whether a module is library for the two policies of E4.4: in the library list, or the
toolchain's. A module absent from the list (example, fixture, or a client's own) is not. -/
def isLibraryModule (lib : NameSet) (m : Name) : Bool :=
  lib.contains m || toolchainRoots.any (·.isPrefixOf m)

end Cleap.Meta.Inventory
