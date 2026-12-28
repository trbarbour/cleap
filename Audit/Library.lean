import Cleap.Category

/-!
# Audit.Library: the library part of the module inventory, at a leaf (steps E4 H1–H3, I9 L3)

doc/TASK-E4.md H1, doc/TASK-I9.md L3. Every module of the project has exactly one *category*. This
module holds the import rule between categories (H3) and the modules of the four **library**
categories, one entry per line, sorted. The example and fixture entries, the excepted edges and the
audit's jobs are in `Audit/Inventory.lean`, which imports this module; together the two lists are the
inventory (Fable's ruling on E4, 1).

**A leaf since step I9.** Before, this list was `Cleap.Meta.Inventory`, under the generators: the audit
and two generators read it, and adding a library module rebuilt two thirds of the tree. Each library
module now states its category itself (`Cleap.Category`: `library_module c`, or a marker theorem in
the runtime and the source semantics), and the policies read those facts from the environment. This
list is the check that every stated fact matches it (`Audit.Inventory.factViolations`, run by
`lake exe inventory` on the tree's text and by `lake exe audit` on the loaded environment), and nothing
in the library imports it. Adding a library module edits that module and this list, and nothing
between. The namespace stays `Cleap.Meta.Inventory` (renames are out of I9's scope).

Imports only `Cleap.Category`: `lake exe inventory` builds it, and the import check runs, without
building the rest (Fable's ruling on E4, 4).
-/

namespace Cleap.Meta.Inventory

open Lean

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
    (`KicsLean.CountDerivations, "a count is the number of derivations (step C5)"),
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
    (`KicsLean.Instances, "core's instances on numbers without choice (step I17, U4)"),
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
    (`KicsLean.Nth, "the look-up of a position without axioms (step I17, U2)"),
    (`KicsLean.Numerals, "the runtime's numeral (E4.5), moved out of the milestone"),
    (`KicsLean.OpenAnswer, ""),
    (`KicsLean.Order, ""),
    (`KicsLean.PairField, ""),
    (`KicsLean.Parallel, ""),
    (`KicsLean.ParallelTasks, ""),
    (`KicsLean.Prediction, ""),
    (`KicsLean.Prepare, ""),
    (`KicsLean.Printing, "core's printing of lists, pairs and integers without axioms (step I17)"),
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
    (`Cleap.Source.CaseRefine, "a case refined in its branches; a whole term refined, and its positions (steps A5, A6)"),
    (`Cleap.Source.Checked, ""),
    (`Cleap.Source.PairObs, ""),
    (`Cleap.Source.Recursion, ""),
    (`Cleap.Source.RecursionTwo, ""),
    (`Cleap.Source.Renaming, ""),
    (`Cleap.Source.Semantics, ""),
    (`Cleap.Source.Syntax, ""),
    (`Cleap.Source.Trace, "a small language and its traces: the choices that a run makes, as data (step C6.2)"),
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
    (`Cleap.Meta.AuditChecks, ""),
    (`Cleap.Meta.Body, "a constant's body, or that it isn't available (step I15, N5)"),
    (`Cleap.Meta.Capability, ""),
    (`Cleap.Meta.CaseTree, ""),
    (`Cleap.Meta.ChoiceScope, "where a choice ends the guards before it, for the warning of `Cleap.Meta.Surface` (step LU5)"),
    (`Cleap.Meta.Connect, ""),
    (`Cleap.Meta.CountGate, ""),
    (`Cleap.Meta.Evidence, ""),
    (`Cleap.Meta.Ext, ""),
    (`Cleap.Meta.Goodness, ""),
    (`Cleap.Meta.Keys, ""),
    (`Cleap.Meta.Legal, ""),
    (`Cleap.Meta.LetNames, "the variable that a `let` or an applied `fun` gives another name (steps A11, A12)"),
    (`Cleap.Meta.Lift, ""),
    (`Cleap.Meta.Messages, "the option of the short and the long message mode (step U1.3)"),
    (`Cleap.Meta.MonoTac, ""),
    (`Cleap.Meta.Names, ""),
    (`Cleap.Meta.NegClaim, ""),
    (`Cleap.Meta.ParamEvidence, ""),
    (`Cleap.Meta.Plan, ""),
    (`Cleap.Meta.Reason, "the reasons of a missing connection proof, shared by the connections (step P19.1)"),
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
    (`Cleap.Bridge.A6Refine, "a pairing about the refined term, carried back to the original (step A6, Z2)"),
    (`Cleap.Bridge.A7Case, "the reference forms of a matcher that ignores its predecessor and of three alternatives (step A7)"),
    (`Cleap.Bridge.A7Rules, "the pairing rules for both, sound and complete (step A7, H1 to H3)"),
    (`Cleap.Bridge.A8RecTwo, "the pairing rules of a recursion that steps by two, and the generated functions they read (step A8, H3)"),
    (`Cleap.Bridge.A8Unused, "a binding that nothing reads: its rules, and the graph without it (step A8, H1)"),
    (`Cleap.Bridge.AbsRules, "step A1's rules of absence, indexed by certificate; reusable since step R2.6"),
    (`Cleap.Bridge.AbsSearch, "the admissible certificates and the search by root of step R2 (B3-B6, C1, C2)"),
    (`Cleap.Bridge.AddRefRec, "the provider of the addition's derived lemma `Cleap.Std.add.toRef_rec` (step E13.1)"),
    (`Cleap.Bridge.BagObserve, "what an observation of bags keeps when multiplicity is forgotten (step REP1.3)"),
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
    (`Cleap.Bridge.G12Agree, "the joint route realises the description of the bindings, and the graphs of the two routes agree (step G12.3)"),
    (`Cleap.Bridge.G12Bind, "one description of a query's private bindings, as data, and what it states (step G12.3)"),
    (`Cleap.Bridge.G12Bindings, "the request `#logic_graph_bindings`: the description with its proof (step G12.3)"),
    (`Cleap.Bridge.G12Claims, "the request `#logic_claims_table`: which kind of query gets which claims (step G12.4)"),
    (`Cleap.Bridge.G12Read, "the readable graph: a binding that always fails, a branch in the body (steps G12.1, G12.2)"),
    (`Cleap.Bridge.G12Reason, "why a query has no readable graph, as a list of reasons (step G12)"),
    (`Cleap.Bridge.G13Fixed, "a private unknown fixed by a field of the result: the laws (step G13.2)"),
    (`Cleap.Bridge.G13Solve, "a point of a readable graph decided by the fields that fix its unknowns (step G13.2)"),
    (`Cleap.Bridge.G14Numeral, "a numeral, or a successor, in a field of a pair (step G14.1)"),
    (`Cleap.Bridge.G15Atom, "the reader of an atom over numbers, with no field of a pair in it (step G15.2)"),
    (`Cleap.Bridge.G15Open, "the rule for a match on an unknown pair, read as one opening (step G15.1)"),
    (`Cleap.Bridge.G16Guards, "the rule that takes the guards and openings of a program one at a time, and the readers of named fields (step G16)"),
    (`Cleap.Bridge.G17Proj, "a projection of a pair means the match that returns the field (step G17)"),
    (`Cleap.Bridge.G17Unknown, "an unknown that is bound behind a guard: readers that keep the roots in scope (step G17.2)"),
    (`Cleap.Bridge.Graph, ""),
    (`Cleap.Bridge.GraphDecide, "the request `#logic_graph_decide`: a point of a graph decided from its readable theorem (step G10.2)"),
    (`Cleap.Bridge.GraphGen, "the generator commands `#logic_graph`, `#logic_graph_sound`, `#logic_graph_covers` (steps G1.3, G2); imports the bridge"),
    (`Cleap.Bridge.GraphGenPair, "the pair route of the graph commands (steps G4, G6)"),
    (`Cleap.Bridge.GraphPair, "the graph of an environment query from readers (steps G4, G5)"),
    (`Cleap.Bridge.GraphPrivs, "two private binders: the simultaneous extension and the choice by dependence (step G8.3)"),
    (`Cleap.Bridge.GraphRead, "the readable graph: deterministic bodies evaluated to an approximant, atoms read as arithmetic (step U1.4)"),
    (`Cleap.Bridge.GraphTele, "the private bindings as one typed telescope: realisation, soundness, coverage (steps G9.2, G9.4)"),
    (`Cleap.Bridge.LinBounds, "unary bounds and their complement, the bound of a linear relation; from the examples of steps NEG3 and NEG4 (step R2.6)"),
    (`Cleap.Bridge.M10Edges, "a guard that is a difference once lower bounds are known (step M10.1)"),
    (`Cleap.Bridge.M11Edges, "edges from a guard divided by its common factor, and from the bounds after a few rounds; the cycles among a term's guards (step M11)"),
    (`Cleap.Bridge.M11Trial, "which raised points are tried for a witness; nothing is concluded from them (steps M10.2, M11.2)"),
    (`Cleap.Bridge.M12Trial, "shares of what a guard lacks within the upper bounds of the single unknowns; nothing is concluded from them (step M12.2)"),
    (`Cleap.Bridge.M5Fibre, "the recognised sum, the fibre of a sum of two private numbers as data, and its checked covers (step M5)"),
    (`Cleap.Bridge.M7Alts, "a term with choices as a list of terms without: one for each path of decisions, a shared choice decided once (step M7.3)"),
    (`Cleap.Bridge.M7Fixed, "a sum that reads one of several private numbers, which the requested value fixes (step M7.1)"),
    (`Cleap.Bridge.M7Least, "the least solution of guards that push up at most one private number each, or the guard that nothing meets (step M7.2)"),
    (`Cleap.Bridge.M7One, "a sum that reads one private number, any number of times: the value fixes it, or has no preimage (step M7.1)"),
    (`Cleap.Bridge.M8Diff, "guards that are differences as a graph: their least solution, or a cycle that refutes them (step M8.2)"),
    (`Cleap.Bridge.M8Split, "a guard that pushes up two private numbers, shared out in every way in turn (step M8.3)"),
    (`Cleap.Bridge.M9Cases, "a system refuted by a checked tree of cases, or numbers that solve it (step M9)"),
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
    (`Cleap.Bridge.REP11Four, "REP5's four tests as four generated queries, and when they decide every source client (step REP11)"),
    (`Cleap.Bridge.REP11Rounds, "what a complete round and a cut round show of a generated query (step REP11)"),
    (`Cleap.Bridge.REP11See, "what a client sees of a generated query at a list of alternatives, against the outcome of its source (step REP11)"),
    (`Cleap.Bridge.REP12Moved, "following a source term up to a fixed relation between site numbers (step REP12)"),
    (`Cleap.Bridge.REP12Sites, "the relation between two numberings of one program, computed before any answer (step REP12)"),
    (`Cleap.Bridge.REP14Insert, "a program in the place of a use of its name runs as the named code does, at any depth (step REP14)"),
    (`Cleap.Bridge.REP14Subst, "renaming and substitution for the language of step C6, without capture (step REP14)"),
    (`Cleap.Bridge.REP15Cond, "a generated `match` on a bit as a consumer of its condition, and the translation with it (step REP15)"),
    (`Cleap.Bridge.REP15Name, "which generated function a claim about a conditional names, read without reduction (step REP15)"),
    (`Cleap.Bridge.REP16Nested, "which constructor demands of a nested product can be deleted, and the tight tests that decide every client (step REP16)"),
    (`Cleap.Bridge.REP17Constructor, "a generated `match` that uses neither field, as step REP9's constructor test, with a supplied table of places (step REP17)"),
    (`Cleap.Bridge.REP18Envs, "one environment, a coin at a place of its own, decides every environment and client of an open piece (step REP18)"),
    (`Cleap.Bridge.REP18Fresh, "a piece in its environment and with a coin of its own for its free name, step by step (step REP18)"),
    (`Cleap.Bridge.REP18Pack, "a shared name and the result of an open piece as one shared pair, and the tests for a fixed environment (step REP18)"),
    (`Cleap.Bridge.REP20Index, "what the common term of four generated queries enforces: which query of another source it takes, and which it refuses (step REP20)"),
    (`Cleap.Bridge.REP20Table, "which tables of places are right for a generated query, and a source with its labels changed (step REP20)"),
    (`Cleap.Bridge.REP21Code, "a piece run at each use in a fixed environment: decided by the tests of the shared pair of its free bit and its result (step REP21)"),
    (`Cleap.Bridge.REP21Move, "two translations of one program at different supplies and numbers, read alike (step REP21)"),
    (`Cleap.Bridge.REP23Residual, "the joint relation of a pair with unknowns, decided by tests of its fields after refinement (step REP23)"),
    (`Cleap.Bridge.REP24Count, "total assignments of a finite set of choices, the occurrences that stand for them and their values, counted apart (step REP24)"),
    (`Cleap.Bridge.REP24Regions, "where a round of the search puts each valuation: an answer, a failure, a cut or a waiting path (step REP24)"),
    (`Cleap.Bridge.REP26Five, "five generated observations of one closed pair of bits, the constructor test included, against every client of the language with that test (step REP26)"),
    (`Cleap.Bridge.REP26Marked, "the constructor test of a pair as an ordinary term, with the reference's test as its translation (step REP26)"),
    (`Cleap.Bridge.REP27Follow, "two demands made in one order, made in the other with the same decisions (step REP27)"),
    (`Cleap.Bridge.REP27Pair, "a shared result in a fixed environment that is a pair of bits: decided by eight ordered tests (step REP27)"),
    (`Cleap.Bridge.REP28Guard, "assignments counted by the paths of a search and cut down by a decidable guard (step REP28)"),
    (`Cleap.Bridge.REP28Runtime, "the product formula for paths with posted equalities, and which guards can be posted (step REP28)"),
    (`Cleap.Bridge.REP29Decide, "whether two pieces agree for every client in a fixed environment, computed from the trees of all runs (step REP29)"),
    (`Cleap.Bridge.REP29Fields, "a shared result in a fixed environment with any fields: the ordered tests that decide it, 26 for three fields (step REP29)"),
    (`Cleap.Bridge.REP2Alike, "a generated value and a reference value of the same shape, true of every term's translation (step REP2)"),
    (`Cleap.Bridge.REP2Follows, "the command `#logic_follows`: a generated query against a supplied term (step REP2)"),
    (`Cleap.Bridge.REP30Origin, "from an identity to the operator in the written text of a closed pair, and why the term doesn't tell where that is (step REP30)"),
    (`Cleap.Bridge.REP31Linked, "terms whose search tree has only decisions and equalities of a finite world, at every fuel (step REP31)"),
    (`Cleap.Bridge.REP31Source, "a small source language of draws, sharing, equality and tests, its translation, and the count of its results by the search (step REP31)"),
    (`Cleap.Bridge.REP32Cost, "how many choices a reading makes on average, over all lists of alternatives, the same for two orders of its demands (step REP32)"),
    (`Cleap.Bridge.REP32Fields, "a shared result in a fixed environment with any fields: fewer ordered tests decide it, 23 for three fields (step REP32)"),
    (`Cleap.Bridge.REP32Inside, "a piece that waits for a choice of its environment is inside the demand of one field (step REP32)"),
    (`Cleap.Bridge.REP34Assemble, "a bundle of five from five programs and one fact about each, with the term's own table of places (step REP34)"),
    (`Cleap.Bridge.REP3Demand, "what a consumer of a pair needs to know about the pair: its constructor in step, and the fields it reads (step REP3)"),
    (`Cleap.Bridge.REP5Basis, "the finite list of tests that decides every client of a value, and the four tests for a pair of bits (step REP5)"),
    (`Cleap.Bridge.REP5Client, "a client keeps what its names have in common: the induction over the language of step C6 (step REP5)"),
    (`Cleap.Bridge.REP5Consumer, "the consumers with one hole, with and without the constructor test, and their basis (step REP5)"),
    (`Cleap.Bridge.REP5Suffices, "agreement under the tests is agreement under every client, shared or run at each use (step REP5)"),
    (`Cleap.Bridge.REP5Walk, "demands of single bits of a lifted value, and when two values give a client the same (step REP5)"),
    (`Cleap.Bridge.REP6Follows, "the command `#logic_follows_match`: a query with one `match` on a pair, against a supplied term (step REP6)"),
    (`Cleap.Bridge.REP6Match, "a generated `match` on a known pair of bits stands for a projection of the source (step REP6)"),
    (`Cleap.Bridge.REP7Read, "the command `#logic_written`: a reader of written logic definitions, for tests (step REP7)"),
    (`Cleap.Bridge.REP7Text, "from written declarations to a source term, with the place of each choice (step REP7)"),
    (`Cleap.Bridge.REP8Read, "the command `#logic_written_match`: from a written `match` to a proof about the generated query (step REP8)"),
    (`Cleap.Bridge.REP8Text, "written declarations with a `match` on a pair, as a source term (step REP8)"),
    (`Cleap.Bridge.REP9Basis, "the tests that decide every client of a shared value that can demand a constructor, and the five for a pair of bits (step REP9)"),
    (`Cleap.Bridge.REP9Demand, "sequences of demands, of constructors and of bits, and which of them can be deleted (step REP9)"),
    (`Cleap.Bridge.REP9Mark, "the language with the constructor test inside step C6's: each pair with a bit in front (step REP9)"),
    (`Cleap.Bridge.REP9Source, "step C6's language with a test that demands a pair's constructor and goes on, and its evaluator (step REP9)"),
    (`Cleap.Bridge.ReachSupp, ""),
    (`Cleap.Bridge.RecLSLift, ""),
    (`Cleap.Bridge.RecSupply, ""),
    (`Cleap.Bridge.Regions, ""),
    (`Cleap.Bridge.SourceTrees, ""),
    (`Cleap.Bridge.StableIdentity, ""),
    (`Cleap.Bridge.Statement, ""),
    (`Cleap.Bridge.TraceCount, "traces and derivations one to one, and a count from the source alone (steps C6.3, C6.4)"),
    (`Cleap.Bridge.TraceGenerated, "a generated program that asks what the reference asks has the traces and counts of its source (step REP1.2)"),
    (`Cleap.Bridge.TraceReader, "a map into what is read is determined by its reading: the derivations of step C6 (step REP1.1)"),
    (`Cleap.Bridge.TraceSim, "the evaluator of `Cleap.Source.Trace` and the search choose in step (step C6.3)"),
    (`Cleap.Bridge.TraceTranslation, "the traced language in lifted types, as the generator translates (step C6.3)"),
    (`Cleap.Bridge.TraceValues, "the values with a trace are those the source semantics derives (step C6.3)"),
    (`Cleap.Bridge.TraceWalk, "a lifted value read with a list of alternatives, against the search's probe (step C6.3)"),
    (`Cleap.Meta.PairEnvEmit, "the pair source emitter of step V9; imports the bridge; reusable since step G6.3"),
    (`Cleap.Meta.PairGen, "imports the bridge; not reachable from the root `Cleap`"),
    (`Cleap.Meta.PairTarget, "imports the bridge; not reachable from the root `Cleap`"),
    (`Cleap.Meta.Provider, "one provider for a derived lemma: `#logic_provider`, `#provider_check`, and the guard on the commands that use one (steps E13.2, E14.3); imports the pairing generator")
  ]

/-- **The foundation** (step I9, Fable's ruling): `Cleap.Category`, which every library category may
import, as it may import Lean's toolchain; the import rule (H3) doesn't apply to an edge into it. It
states category generator (its command is the generator's). One element. -/
def foundationModules : List Entry := [
    (`Cleap.Category, "states the facts every library module records; imported by all four library categories (step I9)")
  ]

/-- The library entries with their categories. -/
def libraryEntries : List (Name × Category × String) :=
  runtimeModules.map (fun (m, r) => (m, .runtime, r)) ++
  sourceModules.map (fun (m, r) => (m, .source, r)) ++
  generatorModules.map (fun (m, r) => (m, .generator, r)) ++
  bridgeModules.map (fun (m, r) => (m, .bridge, r)) ++
  foundationModules.map (fun (m, r) => (m, .generator, r))

/-- The library modules of the list, as a set (build it once per walk). The library's own policies
read `Cleap.Meta.Inventory.librarySetOf env` instead; this is the list they are checked against. -/
def librarySet : NameSet :=
  libraryEntries.foldl (fun s (m, _, _) => s.insert m) {}

/-- **The metaprograms** (Fable's ruling 3 on E4): library modules of the generator or the bridge
whose findings under R2 (non-total declarations) and R6 (non-structural) are waived by `lake exe audit`, since
metaprograms run at elaboration and are not verified code; every other rule applies to them. Exactly
the modules with such a finding; a listed module without one is a violation (stale). Sorted. -/
def metaprograms : List Name := [
  `Cleap.Meta.Alts,
  `Cleap.Meta.Audit,
  `Cleap.Meta.AuditChecks,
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

end Cleap.Meta.Inventory
