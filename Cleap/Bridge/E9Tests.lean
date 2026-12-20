import Cleap.Bridge.E8Tests
import Cleap.Bridge.G4Query
import Cleap.Bridge.B8Client
import Cleap.Bridge.R1Tests
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Step E9: the new elaborators: registration, rollback, and what a client sees (tests)

doc/TASK-E9.md. This module imports every registration fixture (`Cleap.Bridge.E5Registration` for the
library's generator modules, `Cleap.Bridge.B8Client` for `#logic_pair_source`,
`Cleap.Bridge.G4Query` for the pair route of the graph requests) and every rollback check (those
modules and `Cleap.Bridge.E8Tests`), so the completeness checks run here. Every fixture that would
emit runs in `#e8_dry … #e8_dry_end`, so this module keeps no generated declaration.

* **E9.1, T1** `#registration_scope`: every module of `Cleap.Meta` and every `Cleap.Bridge.*Gen*`
  module that declares an entry point is enumerated; the enumeration, now with the five entry points
  of `Cleap.Meta.PairEnvEmit` and `Cleap.Bridge.GraphGenPair`; `#logic_pair_shape`'s fixture;
  `#logic_pair_source` with `qt.sourceA` left unrecorded (`cleap.test.dropRecord`): the check fails,
  naming it; then the same request without the hook passes; `#registration_complete`.
* **E9.2, T2** `#e8_rollback_complete` (17 generators) and `#e9_injection_complete` (the injection
  points inside the pair elaborators and the rule-table command; the checks are in `Cleap/Bridge/G4Query.lean` and `Cleap/Bridge/R1Tests.lean`).
* **E9.3, T3** what this client, which imports the generating modules, sees of two queries: the
  claims in their slots with the command that registered each, the instances each claim's statement
  uses with their modules, and the declarations generated for the query with their commands; by name
  (W3). With one claim's contents changed and the count unchanged the check fails.
* **E9.3, T4** a successful sibling and a failed dependent claim in one request: `#logic_claims`
  shows exactly what was committed; a graph request whose prerequisite was rolled back lists nothing.
* **E9.5, T6** `statementDiff`: different heads and different argument counts, two messages.
* **E9.6** a generated term with an orphan matcher is refused at emission.
-/

namespace Cleap.Bridge.E9Tests

open Lean Elab Command Meta
open Cleap.Tests (N)
open Cleap.Std.N

set_option guard_msgs.diff false

/-! ## E9.1: the registration audit sees the pair elaborators -/

/--
info: registration: every imported module of `Cleap.Meta` and every `Cleap.Bridge.*Gen*` module that declares an entry point is enumerated (3 of them outside the library list: [Cleap.Bridge.GraphGenPair,
 Cleap.Meta.PairEnvEmit,
 Cleap.Bridge.NegTableGen])
-/
#guard_msgs in
#registration_scope

-- A module named like a generator module and outside both lists is reported (the pure part).
open Audit.Registration in
#guard isGeneratorNamed `Cleap.Meta.NewThing && isGeneratorNamed `Cleap.Bridge.FooGenBar &&
  !isGeneratorNamed `Cleap.Bridge.Graph && !isGeneratorNamed `Cleap.Std.Prod

/-- info: #logic_pair_shape: a guarded pair at every fuel checked (fuel 0 and 1 agree)
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairShape`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairShape in
#logic_pair_shape Cleap.Bridge.P11Query.qa.L

/-! ### T1: `#logic_pair_source` with one emitted declaration left unrecorded, then the fix -/

/--
info: Cleap.Bridge.E9Tests.qt.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.E9Tests.qt.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 0 of the pair on [0] (GSA, GCA; keeps the realisation)
result: keeps the realisation
registered as `source`
---
error: registration: the command `Cleap.Meta.PairEnvEmit.elabLogicPairSource` emitted 1 declaration(s) that no recording extension holds and no clause accounts for: [Cleap.Bridge.E9Tests.qt.sourceA] (J1 of doc/TASK-E5.md)
recorded 1, types 0, source 0, auxiliaries 0, known 0, remainder 1
  recorded Cleap.Bridge.E9Tests.qt.guard_shape (Cleap.Meta.generatedProofExt)
  REMAINDER Cleap.Bridge.E9Tests.qt.sourceA
-/
#guard_msgs in
#e8_dry
@[logic] def qt : N × N := let p : N × N := free; atom!(3 ≤ p.1) &> p
set_option cleap.test.dropRecord "Cleap.Bridge.E9Tests.qt.sourceA" in
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source qt
#e8_dry_end

/--
info: Cleap.Bridge.E9Tests.qt.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.E9Tests.qt.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 0 of the pair on [0] (GSA, GCA; keeps the realisation)
result: keeps the realisation
registered as `source`
---
info: registration: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E9Tests.qt.guard_shape (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.E9Tests.qt.sourceA (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#e8_dry
@[logic] def qt : N × N := let p : N × N := free; atom!(3 ≤ p.1) &> p
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairSource in
#logic_pair_source qt
#e8_dry_end

/-! ### The enumeration and its completeness -/

/--
info: 51 entry points:
  attribute logic_capability
  attribute logic_evidence
  attribute logic_narrowing
  attribute logic_neg_claim
  attribute logic_rigid
  attribute logic_schedule
  attribute logic_schedule_fact
  attribute logic_view
  deriving handler Cleap.Lifted
  command Cleap.Meta.«_aux_Cleap_Meta_Admissible___elabRules_Cleap_Meta_command#logic_witness__1»
  command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_capabilities__1»
  command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_claims__1»
  command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_encoding__1»
  command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_evidence_census__1»
  command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_instances__1»
  command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_outcomes__1»
  command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_owner_scanAll_1»
  command Cleap.Meta.«_aux_Cleap_Meta_Capability___elabRules_Cleap_Meta_command#logic_record__1»
  command Cleap.Meta.«_aux_Cleap_Meta_Connect___elabRules_Cleap_Meta_command#logic_connection__1»
  command Cleap.Meta.«_aux_Cleap_Meta_Evidence___elabRules_Cleap_Meta_command#logic_evidence__1»
  command Cleap.Meta.«_aux_Cleap_Meta_NegClaim___elabRules_Cleap_Meta_command#logic_neg_claims__1»
  command Cleap.Meta.elabCountGate
  command Cleap.Meta.elabCountGateAudit
  command Cleap.Meta.elabCountGateReport
  command Cleap.Meta.elabLogicAlts
  command Cleap.Meta.elabLogicDef
  command Cleap.Meta.elabLogicKeys
  command Cleap.Meta.elabLogicKeysInventory
  command Cleap.Meta.elabLogicLegal
  command Cleap.Meta.elabLogicMutual
  command Cleap.Meta.elabLogicTier
  command Cleap.Meta.elabLogicTyping
  command Cleap.Bridge.GraphGen.elabLogicGraph
  command Cleap.Bridge.GraphGen.elabLogicGraphCovers
  command Cleap.Bridge.GraphGen.elabLogicGraphSound
  command Cleap.Bridge.GraphGenPair.elabLogicGraphCoversPair
  command Cleap.Bridge.GraphGenPair.elabLogicGraphPair
  command Cleap.Bridge.GraphGenPair.elabLogicGraphSoundPair
  command Cleap.Bridge.NegTableGen.elabLogicNegShow
  command Cleap.Bridge.NegTableGen.elabLogicNegTable
  command Cleap.Bridge.Printer.elabLogicPrint
  command Cleap.Meta.PairEnvEmit.elabLogicPairShape
  command Cleap.Meta.PairEnvEmit.elabLogicPairSource
  command Cleap.Meta.PairGen.«_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_rec_supply__1»
  command Cleap.Meta.PairGen.«_aux_Cleap_Meta_PairTarget___elabRules_Cleap_Meta_PairGen_command#logic_target__1»
  command Cleap.Meta.PairGen.elabLogicDeriveClaims
  command Cleap.Meta.PairGen.elabLogicPairing
  command Cleap.Meta.PairGen.elabLogicPairingCmpF
  command Cleap.Meta.PairGen.elabLogicPairingQ
  command Cleap.Meta.PairGen.elabLogicPairingSnd
  command Cleap.Meta.PairGen.elabLogicSummary
-/
#guard_msgs in
#registration_entry_points

/--
info: registration: all 51 entry points of the generator have a passing registration fixture; 0 known unrecorded declarations, all met
-/
#guard_msgs in
#registration_complete

/-! ## E9.2: rollback, at the end and inside the pair elaborators -/

/--
info: rollback: all 18 generators that emit several declarations, and the 3 that emit one, leave nothing after an injected failure, and a retry succeeds
-/
#guard_msgs in
#e8_rollback_complete

/--
info: rollback: all 7 injection points inside 5 generators leave nothing after an injected failure, and a retry succeeds
-/
#guard_msgs in
#e9_injection_complete

/-! ## E9.3: what an importing client sees, by name (W3)

The view of a query `q` in this environment, one line per item, sorted:
* `claim <slot> = <theorem> by <command>, statement #<hash>`: the registration that survives in each
  of `q`'s slots, the command that registered it (`by hand` for an attribute written by hand), and
  the hash of the theorem's statement (its contents: a claim of the same name with another statement
  changes it);
* `instance <instance> from <module>`: each instance the claims' statements use, and the module
  that provides it (the provider this client resolves);
* `decl <name> by <command>`: each declaration generated for `q` (`q.*`) with a recorded origin.

`#client_expect q [lines]` compares the view with the expected lines as sets of strings and fails,
naming each missing and each unexpected line, whatever the counts are. -/

/-- The constants of `e` that are instances, without repeats, sorted. -/
def instancesIn (env : Environment) (e : Expr) : Array Name :=
  (e.getUsedConstants.filter (Lean.Meta.isInstanceCore env)).toList.eraseDups.toArray.qsort Name.lt

/-- The module that declares `n` (this one when local). -/
def moduleText (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]?.getD .anonymous).toString
  | none => env.mainModule.toString

/-- Every key of `ext` under `q`, from the imported modules and this one. -/
def keysOf (ext : Cleap.Meta.MapExt Name) (env : Environment) (q : Name) : Array (Name × Name) := Id.run do
  let mut out : Array (Name × Name) := #[]
  for i in [:env.header.moduleNames.size] do
    for (k, v) in ext.getModuleEntries env i do
      if q.isPrefixOf k && k != q && !out.any (·.1 == k) then out := out.push (k, v)
  for (k, v) in ext.getEntries env do
    if q.isPrefixOf k && k != q && !out.any (·.1 == k) then out := out.push (k, v)
  return out

/-- **The view of `q`** that this client has (W3 of doc/TASK-E9.md). -/
def clientView (q : Name) : CoreM (List String) := do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut insts : Array Name := #[]
  for k in Cleap.Meta.keysUnder env q do
    let some thm := Cleap.Meta.slotFind env k | continue
    let some ci := env.find? thm
      | out := out.push s!"claim {Cleap.Meta.slotLabel q k} = {thm} (missing)"
    out := out.push s!"claim {Cleap.Meta.slotLabel q k} = {thm} {Cleap.Meta.regOriginText env k thm}, statement #{hash ci.type}"
    for i in instancesIn env ci.type do
      unless insts.contains i do insts := insts.push i
  for i in insts do
    out := out.push s!"instance {i} from {moduleText env i}"
  for (d, cmd) in keysOf Cleap.Meta.declOriginExt env q do
    out := out.push s!"decl {d} by `{cmd}`"
  return (out.qsort (· < ·)).toList

/-- `#client_view q`: prints the view of `q`. -/
elab "#client_view " id:ident : command => do
  let q := id.getId
  let v ← liftCoreM <| clientView q
  logInfo m!"{v.length} lines:\n{"\n".intercalate v}"

/-- `#client_expect q [lines]`: the view of `q` is exactly `lines`, compared as strings. -/
elab "#client_expect " id:ident " [" ls:str,* "]" : command => do
  let q := id.getId
  let v ← liftCoreM <| clientView q
  let want := ls.getElems.toList.map (·.getString)
  let missing := want.filter (!v.contains ·)
  let extra := v.filter (!want.contains ·)
  unless missing.isEmpty && extra.isEmpty do
    throwError "client view of `{q}`: {v.length} lines seen, {want.length} expected; they differ by name\n{"\n".intercalate (missing.map (s!"  missing:    {·}") ++ extra.map (s!"  unexpected: {·}"))}"
  logInfo m!"client view of `{q}`: exactly the {v.length} expected lines"

/-- info: client view of `Cleap.Bridge.P11Query.qa`: exactly the 29 expected lines -/
#guard_msgs in
#client_expect Cleap.Bridge.P11Query.qa [
  "claim certified = Cleap.Bridge.P11Query.qa.certified by `#logic_derive_claims`, statement #2571504496",
  "claim covered (reader, all, at Cleap.Bridge.B7FastA.fast) = Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast by `#logic_derive_claims`, statement #3597274217",
  "claim covered (reader, all, at Cleap.Bridge.defaultSchedule) = Cleap.Bridge.P11Query.qa.covered by `#logic_derive_claims`, statement #918773534",
  "claim sound (reader) = Cleap.Bridge.P11Query.qa.sound by `#logic_derive_claims`, statement #4258685447",
  "claim source = Cleap.Bridge.P11Query.qa.sourceA by `#logic_pair_source`, statement #3320298747",
  "decl Cleap.Bridge.P11Query.qa.certified by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.correct by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.correct_at.Cleap.Bridge.B7FastA.fast by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.covered by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.guard_shape by `#logic_pair_source`",
  "decl Cleap.Bridge.P11Query.qa.sound by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.sourceA by `#logic_pair_source`",
  "instance Cleap.Bridge.instFaithfulNNat from Cleap.Bridge.Encoding",
  "instance Cleap.Bridge.instFaithfulProd from Cleap.Bridge.FaithfulProd",
  "instance Cleap.Std.ProdBranch.instBranchTerm from Cleap.Std.ProdBranch",
  "instance Cleap.Std.ProdBranch.instJointSem from Cleap.Std.ProdBranch",
  "instance Cleap.Std.ProdInst.instSemantics from Cleap.Std.ProdInst",
  "instance Cleap.Std.ProdInst.instSimulates from Cleap.Std.ProdInst",
  "instance Cleap.Std.ProdInst.instTermTyping from Cleap.Std.ProdInst",
  "instance Cleap.Std.N.L.instBranchTerm from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instNonDet from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instNormalize from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instSemantics from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instSimulates from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instTermTyping from Cleap.Std.Peano",
  "instance Prod.L.instNonDet from Cleap.Std.ProdCore",
  "instance Prod.L.instNormalize from Cleap.Std.ProdCore",
  "instance instOfNatNat from Init.Prelude"]

/-- info: client view of `Cleap.Bridge.G4Query.qp`: exactly the 30 expected lines -/
#guard_msgs in
#client_expect Cleap.Bridge.G4Query.qp [
  "claim source = Cleap.Bridge.G4Query.qp.sourceA by `#logic_pair_source`, statement #2039972800",
  "decl Cleap.Bridge.G4Query.qp.body by `#logic_graph`",
  "decl Cleap.Bridge.G4Query.qp.coveredOfGraph by `#logic_graph_covers`",
  "decl Cleap.Bridge.G4Query.qp.coversAt by `#logic_graph_covers`",
  "decl Cleap.Bridge.G4Query.qp.coversAtRead by `#logic_graph_covers`",
  "decl Cleap.Bridge.G4Query.qp.env by `#logic_graph`",
  "decl Cleap.Bridge.G4Query.qp.envReads by `#logic_graph`",
  "decl Cleap.Bridge.G4Query.qp.graph by `#logic_graph`",
  "decl Cleap.Bridge.G4Query.qp.graphCovers by `#logic_graph_covers`",
  "decl Cleap.Bridge.G4Query.qp.graphSound by `#logic_graph_sound`",
  "decl Cleap.Bridge.G4Query.qp.graph_iff by `#logic_graph`",
  "decl Cleap.Bridge.G4Query.qp.guard_shape by `#logic_pair_source`",
  "decl Cleap.Bridge.G4Query.qp.opened by `#logic_graph`",
  "decl Cleap.Bridge.G4Query.qp.pub by `#logic_graph`",
  "decl Cleap.Bridge.G4Query.qp.pubTyped by `#logic_graph`",
  "decl Cleap.Bridge.G4Query.qp.sel by `#logic_graph`",
  "decl Cleap.Bridge.G4Query.qp.soundAt by `#logic_graph_sound`",
  "decl Cleap.Bridge.G4Query.qp.soundAtRead by `#logic_graph_sound`",
  "decl Cleap.Bridge.G4Query.qp.soundOfGraph by `#logic_graph_sound`",
  "decl Cleap.Bridge.G4Query.qp.sourceA by `#logic_pair_source`",
  "instance Cleap.Bridge.instFaithfulNNat from Cleap.Bridge.Encoding",
  "instance Cleap.Bridge.instFaithfulProd from Cleap.Bridge.FaithfulProd",
  "instance Cleap.Std.N.L.instBranchTerm from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instNonDet from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instNormalize from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instSemantics from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instSimulates from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instTermTyping from Cleap.Std.Peano",
  "instance Cleap.Std.ProdBranch.instJointSem from Cleap.Std.ProdBranch",
  "instance instOfNatNat from Init.Prelude"]

/-! ### T3: equal counts, one claim's contents changed

The same number of lines as the client sees, with one line changed: the slot `sound` holding another
theorem; an instance provided by another module. Each fails, naming the line, though the counts are
equal (so a check by count passes both). -/

/--
error: client view of `Cleap.Bridge.P11Query.qa`: 29 lines seen, 29 expected; they differ by name
  missing:    claim sound (reader) = Cleap.Bridge.P11Query.qa.covered by `#logic_derive_claims`, statement #4258685447
  unexpected: claim sound (reader) = Cleap.Bridge.P11Query.qa.sound by `#logic_derive_claims`, statement #4258685447
-/
#guard_msgs in
#client_expect Cleap.Bridge.P11Query.qa [
  "claim certified = Cleap.Bridge.P11Query.qa.certified by `#logic_derive_claims`, statement #2571504496",
  "claim covered (reader, all, at Cleap.Bridge.B7FastA.fast) = Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast by `#logic_derive_claims`, statement #3597274217",
  "claim covered (reader, all, at Cleap.Bridge.defaultSchedule) = Cleap.Bridge.P11Query.qa.covered by `#logic_derive_claims`, statement #918773534",
  "claim sound (reader) = Cleap.Bridge.P11Query.qa.covered by `#logic_derive_claims`, statement #4258685447",
  "claim source = Cleap.Bridge.P11Query.qa.sourceA by `#logic_pair_source`, statement #3320298747",
  "decl Cleap.Bridge.P11Query.qa.certified by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.correct by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.correct_at.Cleap.Bridge.B7FastA.fast by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.covered by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.guard_shape by `#logic_pair_source`",
  "decl Cleap.Bridge.P11Query.qa.sound by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.sourceA by `#logic_pair_source`",
  "instance Cleap.Bridge.instFaithfulNNat from Cleap.Bridge.Encoding",
  "instance Cleap.Bridge.instFaithfulProd from Cleap.Bridge.FaithfulProd",
  "instance Cleap.Std.ProdBranch.instBranchTerm from Cleap.Std.ProdBranch",
  "instance Cleap.Std.ProdBranch.instJointSem from Cleap.Std.ProdBranch",
  "instance Cleap.Std.ProdInst.instSemantics from Cleap.Std.ProdInst",
  "instance Cleap.Std.ProdInst.instSimulates from Cleap.Std.ProdInst",
  "instance Cleap.Std.ProdInst.instTermTyping from Cleap.Std.ProdInst",
  "instance Cleap.Std.N.L.instBranchTerm from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instNonDet from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instNormalize from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instSemantics from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instSimulates from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instTermTyping from Cleap.Std.Peano",
  "instance Prod.L.instNonDet from Cleap.Std.ProdCore",
  "instance Prod.L.instNormalize from Cleap.Std.ProdCore",
  "instance instOfNatNat from Init.Prelude"]

/--
error: client view of `Cleap.Bridge.P11Query.qa`: 29 lines seen, 29 expected; they differ by name
  missing:    instance Cleap.Bridge.instFaithfulProd from Cleap.Std.ProdInst
  unexpected: instance Cleap.Bridge.instFaithfulProd from Cleap.Bridge.FaithfulProd
-/
#guard_msgs in
#client_expect Cleap.Bridge.P11Query.qa [
  "claim certified = Cleap.Bridge.P11Query.qa.certified by `#logic_derive_claims`, statement #2571504496",
  "claim covered (reader, all, at Cleap.Bridge.B7FastA.fast) = Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast by `#logic_derive_claims`, statement #3597274217",
  "claim covered (reader, all, at Cleap.Bridge.defaultSchedule) = Cleap.Bridge.P11Query.qa.covered by `#logic_derive_claims`, statement #918773534",
  "claim sound (reader) = Cleap.Bridge.P11Query.qa.sound by `#logic_derive_claims`, statement #4258685447",
  "claim source = Cleap.Bridge.P11Query.qa.sourceA by `#logic_pair_source`, statement #3320298747",
  "decl Cleap.Bridge.P11Query.qa.certified by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.correct by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.correct_at.Cleap.Bridge.B7FastA.fast by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.covered by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.covered_at.Cleap.Bridge.B7FastA.fast by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.guard_shape by `#logic_pair_source`",
  "decl Cleap.Bridge.P11Query.qa.sound by `#logic_derive_claims`",
  "decl Cleap.Bridge.P11Query.qa.sourceA by `#logic_pair_source`",
  "instance Cleap.Bridge.instFaithfulNNat from Cleap.Bridge.Encoding",
  "instance Cleap.Bridge.instFaithfulProd from Cleap.Std.ProdInst",
  "instance Cleap.Std.ProdBranch.instBranchTerm from Cleap.Std.ProdBranch",
  "instance Cleap.Std.ProdBranch.instJointSem from Cleap.Std.ProdBranch",
  "instance Cleap.Std.ProdInst.instSemantics from Cleap.Std.ProdInst",
  "instance Cleap.Std.ProdInst.instSimulates from Cleap.Std.ProdInst",
  "instance Cleap.Std.ProdInst.instTermTyping from Cleap.Std.ProdInst",
  "instance Cleap.Std.N.L.instBranchTerm from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instNonDet from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instNormalize from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instSemantics from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instSimulates from Cleap.Std.Peano",
  "instance Cleap.Std.N.L.instTermTyping from Cleap.Std.Peano",
  "instance Prod.L.instNonDet from Cleap.Std.ProdCore",
  "instance Prod.L.instNormalize from Cleap.Std.ProdCore",
  "instance instOfNatNat from Init.Prelude"]

/-! ## T4: a successful sibling and a failed dependent claim in one request (W4)

The claims request validates every claim, then emits each in its own unit: a failure injected in the
emission of `sound` (after `certified` is committed) rolls back `sound` alone; `covered`, which
doesn't need it, is committed; `correct`, which needs it, is absent. `#logic_claims` shows exactly
that. -/

open Cleap.Bridge.E5Registration in
/--
info: #logic_derive_claims Cleap.Bridge.E5Registration.e5s at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.E5Registration.e5s.certified: added, registered as `certified`
  Cleap.Bridge.E5Registration.e5s.sound: absent (validated, but its emission failed and was rolled back, alone: cleap.test: injected kernel failure: (kernel) declaration type mismatch, 'Cleap.Meta.Atomic.injected' has type
  True
but it is expected to have type
  False)
  Cleap.Bridge.E5Registration.e5s.covered: added, registered as `covered`
  Cleap.Bridge.E5Registration.e5s.correct: absent (needs `Cleap.Bridge.E5Registration.e5s.sound`, whose emission failed)
---
info: Cleap.Bridge.E5Registration.e5s:
  certified: proved by Cleap.Bridge.E5Registration.e5s.certified (registered); typed certification: the conjunction with typing (`Cleap.Bridge.E5Registration.e5s.typed`, generated)
  covered: proved by Cleap.Bridge.E5Registration.e5s.covered (registered); schedule: Cleap.Bridge.defaultSchedule; specification: the reader's; every observation; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation
-/
#guard_msgs in
#e8_dry
set_option cleap.test.injectFailureAt "Cleap.Bridge.E5Registration.e5s.sound" in
#logic_derive_claims e5s
#logic_claims e5s
#e8_dry_end

/-! A graph request whose prerequisite was rolled back: the first request of a public pair fails
after its first bundle; nothing of it remains, the next request is refused for want of it, and the
query lists no capability beyond its source theorem. -/

/--
info: Cleap.Bridge.E9Tests.qg.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.E9Tests.qg.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 0 of the pair on [0] (GSA, GCA; keeps the realisation)
result: keeps the realisation
registered as `source`
---
error: cleap.test: injected kernel failure: (kernel) declaration type mismatch, 'Cleap.Meta.Atomic.injected' has type
  True
but it is expected to have type
  False
---
error: #logic_graph_sound: missing [Cleap.Bridge.E9Tests.qg.pubs,
 Cleap.Bridge.E9Tests.qg.sel,
 Cleap.Bridge.E9Tests.qg.body,
 Cleap.Bridge.E9Tests.qg.opened,
 Cleap.Bridge.E9Tests.qg.graph,
 Cleap.Bridge.E9Tests.qg.pubsTyped,
 Cleap.Bridge.E9Tests.qg.pubsNodup]: run `#logic_graph Cleap.Bridge.E9Tests.qg public x` first
---
info: Cleap.Bridge.E9Tests.qg:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.E9Tests.qg.good, Cleap.Bridge.E9Tests.qg.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.E9Tests.qg.typed`, generated)
  covered: unsupported: no coverage theorem registered at `Cleap.Bridge.defaultSchedule`; the schedule's evidence is registered, so a derivation gives one (`#logic_derive_claims` for a generated query; `Cleap.Bridge.coversObs_of_run` for each observation)
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
---
info: 13 lines:
claim source = Cleap.Bridge.E9Tests.qg.sourceA by `#logic_pair_source`, statement #2091103634
decl Cleap.Bridge.E9Tests.qg.guard_shape by `#logic_pair_source`
decl Cleap.Bridge.E9Tests.qg.sourceA by `#logic_pair_source`
instance Cleap.Bridge.instFaithfulNNat from Cleap.Bridge.Encoding
instance Cleap.Bridge.instFaithfulProd from Cleap.Bridge.FaithfulProd
instance Cleap.Std.N.L.instBranchTerm from Cleap.Std.Peano
instance Cleap.Std.N.L.instNonDet from Cleap.Std.Peano
instance Cleap.Std.N.L.instNormalize from Cleap.Std.Peano
instance Cleap.Std.N.L.instSemantics from Cleap.Std.Peano
instance Cleap.Std.N.L.instSimulates from Cleap.Std.Peano
instance Cleap.Std.N.L.instTermTyping from Cleap.Std.Peano
instance Cleap.Std.ProdBranch.instJointSem from Cleap.Std.ProdBranch
instance instOfNatNat from Init.Prelude
-/
#guard_msgs in
#e8_dry
@[logic] def qg : N × N := let p : N × N := free; atom!(4 ≤ p.1) &> p
#logic_pair_source qg
set_option cleap.test.injectAt "bundle" in
#logic_graph qg public p
#logic_graph_sound qg
#logic_claims qg
#client_view Cleap.Bridge.E9Tests.qg
#e8_dry_end

/-! ## T6: why the parts of two statements can't be compared (W6) -/

open Lean Elab Term Meta in
/--
info: different heads:
the parts can't be compared: the statements have different heads: `LE.le` in the theorem's type, `LT.lt` rebuilt here; the theorem's whole type:
  1 ≤ 2
---
info: different argument counts:
the parts can't be compared: the statements apply the head `Nat.add` to different numbers of arguments: 1 in the theorem's type, 2 rebuilt here; the theorem's whole type:
  Nat.add 1
-/
#guard_msgs in
#eval show TermElabM Unit from do
  let le ← elabTerm (← `((1 : Nat) ≤ 2)) none
  let lt ← elabTerm (← `((1 : Nat) < 2)) none
  logInfo m!"different heads:{← Cleap.Meta.statementDiffLines le lt}"
  let one ← elabTerm (← `(Nat.add 1)) none
  let two ← elabTerm (← `(Nat.add 1 2)) none
  logInfo m!"different argument counts:{← Cleap.Meta.statementDiffLines one two}"

/-! ## E9.6: a generated term with an orphan matcher is refused at emission (W7)

The matcher's number depends on how many this module made before, so the refusal is shown with
the numbers of matchers dropped. -/

/-- The text of a message with the numbers of matchers dropped (`match_12` ↦ `match_n`). -/
def dropDigits (t : String) : String :=
  match t.splitOn "match_" with
  | [] => t
  | p :: ps => ps.foldl (fun acc q => acc ++ "match_n" ++ String.mk (q.toList.dropWhile Char.isDigit)) p

open Lean Elab Term Meta in
/--
info: refused: internal: the generated term of `Cleap.Bridge.E9Tests.e9w7` uses the matcher(s) [_private.Cleap.Bridge.E9Tests.0.match_n], which belong to no declaration: a generated term avoids pattern-matching syntax (`let ⟨..⟩ := ..`, `match`), or its generator records the auxiliary (W7 of doc/TASK-E9.md)
-/
#guard_msgs in
#e8_dry
#eval show TermElabM Unit from do
  let ty ← elabType (← `(∀ p : Nat × Nat, let ⟨a, _⟩ := p; a = a))
  synthesizeSyntheticMVarsNoPostponing
  let v ← elabTermEnsuringType (← `(fun p => Eq.refl p.1)) ty
  synthesizeSyntheticMVarsNoPostponing
  try
    Cleap.Meta.PairGen.addGenTheorem `Cleap.Bridge.E9Tests.e9w7 (← instantiateMVars ty)
      (← instantiateMVars v)
    logInfo "accepted"
  catch e => logInfo m!"refused: {dropDigits (← e.toMessageData.toString)}"
#e8_dry_end

end Cleap.Bridge.E9Tests
