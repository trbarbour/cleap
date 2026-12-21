import Lean
import Cleap.Meta.Ext
import Audit.Library
import Cleap.Meta.CountGate

/-!
# Audit.Registration: what a generator emits against what it records (step E5.1)

doc/TASK-E5.md J1–J3, with Fable's ruling (`/mnt/project-files/e5/fable-ruling.md`). The audit and
its coverage check (step E4) read the names that generators record. A generator that emits a
declaration and records it nowhere is invisible to both. This module tests registration directly:

* **`#registration_check k E in cmd`** elaborates `cmd`, a controlled invocation of the generator
  entry point `E` of kind `k` (`command`, `attribute`, `deriving`), with asynchronous elaboration off,
  and takes the declarations the module gained. Each is sorted into one part:
  - **recorded**: in a row of `recordingTable` this invocation added to;
  - **type**: a generated inductive type, by the types' clause below;
  - **source**: the skeleton of a `@[logic]` definition, by the source clause below;
  - **auxiliary**: a declaration Lean adds, by the rule `auxKind?` below, whose parent chain ends at
    a recorded name, a type, or a source declaration of the same invocation;
  - **known**: listed in `knownUnrecorded` (a real gap, pinned until its fix lands);
  - **remainder**: anything else, a fault (J1) that fails the command, named.
  It prints every name of every part with its reason, sorted, so a fixture's `#guard_msgs` pins the
  generator's whole output (C2).
* **`#registration_complete`** enumerates the generator's entry points (`entryPoints`, J3) and fails,
  naming it, on one with no passing `#registration_check` in the environment, on a check of a name
  that is not an entry point, and on an entry of `knownUnrecorded` no check met (stale).

Completeness of registration is never inferred from coverage of registered names (J1): the two
omissions have two tests, step E4's coverage (omission from an audit job) and this one.

## The recording table (Fable's ruling, 3)

An extension counts as recording only if a check reads it: `generatedExt` (the audit's three checks),
`generatedProofExt` (the audit's rule P), `gateDeclExt` (`#count_gate_audit`). `skeletonExt`,
`liftedTypeExt` and the claim registries are not rows: an entry there accounts for nothing alone.

## Types (Fable's ruling, 1)

An added inductive type is accounted for when all of these hold:
1. it is the lifted type of a `liftedTypeExt` entry this invocation added, or that name extended by
   one component of `liftedPredicateSuffixes` (`SW`, `AW`, `Approx`, `Legal`, `TY`), or in the same
   mutual group (`InductiveVal.all`) as one of those;
2. it is not `unsafe`;
3. a declaration this invocation recorded uses it in its type or value (computed), so the audit's
   dependency walk (check 3) reaches it.
No other name is admitted by prefix. Since step E6.2 (doc/TASK-E6.md Q3) a generator also records each
inductive type it emits in `generatedTypeExt`, which the type audit (`Audit/Types.lean`) reads. The
clause above stays the fixtures' own account, independent of that record: a type the clause admits and
`generatedTypeExt` did not gain fails the check (`TYPE NOT RECORDED`). `generatedTypeExt` is not a row of
the recording table, so a recorded type the clause doesn't admit stays in the remainder.

## Source (Fable's ruling, 4)

A skeleton is the user's own body, re-declared as a plain definition: source, not generated code. It
is accounted for when `skeletonExt` gained `pub ↦ LogicSkel.pub` in this invocation, and the command
holds exactly as many `@[logic]` definitions as skeletons were gained. The fixtures show, with
`#registration_same_source`, that a skeleton's type and value equal the same definition elaborated
without the attribute: that equality, not the extension, is the guard against hiding generated code
behind a skeleton.

## Lean's auxiliaries (J2; Fable's ruling, 5)

A declaration `c` is an auxiliary when one clause holds; the clause names its parent. Lean's own
predicates decide wherever Lean has one; a suffix clause also requires its parent's kind.

1. `constructor`: `c` is a constructor; parent: its inductive.
2. `recursor`: `c` is a recursor (`ConstantInfo.recInfo`), or tagged by Lean as an auxiliary recursor
   (`Lean.isAuxRecursor`: `casesOn`, `recOn`, `brecOn`, `binductionOn`, `below`); parent: the prefix.
3. `recursor part`: `go` or `eq` under an auxiliary recursor (`brecOn.go`); parent: that recursor.
4. `noConfusion`: tagged by Lean (`Lean.isNoConfusion`); parent: the prefix. Also `C.noConfusion`
   where `C` is a constructor; parent: `C`.
5. `matcher`: a `match` auxiliary (`Lean.Meta.isMatcherCore`); parent: the declaration it belongs to
   (`f.match_1 ↦ f`). Its equation theorems (`Lean.Meta.Match.isMatchEqnTheorem`, or `eq_<n>` under
   a matcher) and its `splitter`; parent: the matcher. Private names are read through
   `privateToUserName?`: Lean declares some of these under a private name.
6. `equation`: an equation theorem Lean registered for its parent (`Lean.Meta.isEqnThm?`), or
   `eq_def`/`eq_unfold` of a declaration; parent: that declaration.
7. `constructor fact`: by the last component, with the parent's kind: `injEq`, `inj`, `sizeOf_spec`,
   `elim` of a constructor; `ctorIdx`, `toCtorIdx`, `ctorElim`, `ctorElimType`, `_sizeOf_inst`,
   `_sizeOf_<n>`, `noConfusionType`, and `below`, `brecOn` (for an inductive predicate Lean builds
   `below` as an inductive of its own and tags neither) of an inductive.
7½. `compilation`: the smart-unfolding copy (`Lean.Meta.smartUnfoldingSuffix`, `_sunfold`) and the
   compiler's implementation (`Lean.Compiler.isUnsafeRecName?`, `_unsafe_rec`) of a definition; parent:
   that definition. Neither occurs in a kernel term, so no use condition; Lean derives both from the
   parent's own equations.
8. `internal`: the last component is an internal detail (`Name.isInternalDetail`: `_sunfold`,
   `_proof_<n>`, …), its prefix is a declaration, **and** the type or value of an accounted
   declaration of the invocation uses it; parent: the prefix.
9. `tactic lemma`: a private theorem of this module whose name, after the private prefix, is one
   internal component (`_simp_<n>`, `_auxLemma`), used by the type or value of an accounted
   declaration; parent: that declaration.

Anything else remains. Not covered by the enumeration: term elaborators and tactics of the generator
(they run inside a command whose check sees what they add) and macros (no generator module defines a
command macro today; the enumeration would not see one).
-/

open Lean Elab Command Meta

namespace Audit.Registration

/-! ## The rule -/

/-- The clause of the rule (J2) that admits an auxiliary. -/
inductive AuxKind where
  | ctor | recursor | recursorPart | noConf | matcher | equation | ctorFact | compilation | internal
  | tacticLemma
  deriving DecidableEq, Repr, Inhabited

/-- How a clause is written in the report. -/
def AuxKind.describe : AuxKind → String
  | .ctor => "constructor"
  | .recursor => "recursor"
  | .recursorPart => "recursor part"
  | .noConf => "noConfusion"
  | .matcher => "matcher"
  | .equation => "equation"
  | .ctorFact => "constructor fact"
  | .compilation => "compilation"
  | .internal => "internal"
  | .tacticLemma => "tactic lemma"

/-- Clause 7, facts of a constructor. -/
def ctorFactSuffixes : List String := ["injEq", "inj", "sizeOf_spec", "elim"]

/-- Clause 7, facts of an inductive type. -/
def inductFactSuffixes : List String :=
  ["ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "_sizeOf_inst", "noConfusionType", "below",
   "brecOn"]

/-- Whether a component is `<pre><digits>`, with at least one digit. -/
def isNumbered (pre s : String) : Bool :=
  s.startsWith pre && !(s.drop pre.length).isEmpty && (s.drop pre.length).all Char.isDigit

/-- A private name's user-facing form: Lean declares some equation theorems of a public matcher under
a private name (`_private.M.0.f.match_1.splitter`), whose parent is the public `f.match_1`. -/
def userName (n : Name) : Name := (privateToUserName? n).getD n

/-- The declaration a matcher belongs to: trailing `match_<n>` components stripped. -/
partial def matcherOwner : Name → Name
  | n@(.str p s) => if isNumbered "match_" s then matcherOwner p else n
  | n => n

/-- **The rule (J2)**, clauses 1–8 without clause 8's use condition: the clause that makes `c` an
auxiliary, with its parent. Clause 8's use condition and clause 9 are checked by `classify`. -/
def auxKind? (c : Name) : CoreM (Option (AuxKind × Name)) := do
  let env ← getEnv
  let some ci := env.find? c | return none
  if let .ctorInfo v := ci then return some (.ctor, v.induct)
  let p := userName c.getPrefix
  if p.isAnonymous then return none
  let isCtor (n : Name) := env.find? n matches some (.ctorInfo _)
  let isInd (n : Name) := env.find? n matches some (.inductInfo _)
  if ci matches .recInfo _ || isAuxRecursor env c then return some (.recursor, p)
  if isNoConfusion env c then return some (.noConf, p)
  if isMatcherCore env c then return some (.matcher, matcherOwner p)
  if Match.isMatchEqnTheorem env c then return some (.matcher, p)
  if let some q ← isEqnThm? c then return some (.equation, q)
  let .str _ s := c | return none
  if (s == "go" || s == "eq") && isAuxRecursor env p then return some (.recursorPart, p)
  if s == "noConfusion" && isCtor p then return some (.noConf, p)
  if (s == "splitter" || isNumbered "eq_" s) && isMatcherCore env p then return some (.matcher, p)
  if (s == "eq_def" || s == "eq_unfold") && env.contains p then return some (.equation, p)
  if ctorFactSuffixes.contains s && isCtor p then return some (.ctorFact, p)
  if (inductFactSuffixes.contains s || isNumbered "_sizeOf_" s) && isInd p then
    return some (.ctorFact, p)
  if (s == smartUnfoldingSuffix || (Compiler.isUnsafeRecName? c).isSome) &&
      env.find? p matches some (.defnInfo _) then
    return some (.compilation, p)
  if Name.isInternalDetail (.str .anonymous s) && env.contains p then return some (.internal, p)
  return none

/-- Clause 9's shape: private, of this module, a theorem, one internal component after the prefix. -/
def isTacticLemma (env : Environment) (c : Name) : Bool :=
  isPrivateName c && (env.getModuleIdxFor? c).isNone &&
    (env.find? c matches some (.thmInfo _)) &&
    match userName c with
    | .str .anonymous s => Name.isInternalDetail (.str .anonymous s)
    | _ => false

/-- The constants a declaration's type and value use. -/
def usesOf (env : Environment) (n : Name) : NameSet :=
  match env.find? n with
  | some ci => (ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants) |>.getD #[])).foldl
      (·.insert ·) {}
  | none => {}

/-! ## The recording table, types, source -/

/-- A row of the recording table: an extension a check reads. -/
structure RecordingRow where
  /-- The extension, as written in the report. -/
  name : Name
  /-- The check that reads it. -/
  readBy : String
  /-- What the extension gained between two environments of the same module. -/
  gained : Environment → Environment → Array Name

/-- The entries a simple array extension gained (its state is the imported entries followed by this
module's, in order). -/
def gainedArray (ext : SimplePersistentEnvExtension Name (Array Name)) (before after : Environment) :
    Array Name :=
  let b := (ext.getState before).size
  (ext.getState after).extract b (ext.getState after).size

/-- The values a map extension gained for keys it did not hold before. -/
def gainedValues (ext : Cleap.Meta.MapExt Name) (before after : Environment) : Array Name :=
  let old := ext.getState before
  (ext.getState after).foldl (init := #[]) fun acc k v => if old.contains k then acc else acc.push v

/-- **The recording table** (Fable's ruling, 3): every extension a check reads. -/
def recordingTable : List RecordingRow :=
  [{ name := `Cleap.Meta.generatedExt, readBy := "the audit (checks 1–3)",
     gained := gainedArray Cleap.Meta.generatedExt },
   { name := `Cleap.Meta.generatedProofExt, readBy := "the audit (rule P)",
     gained := gainedArray Cleap.Meta.generatedProofExt },
   { name := `Cleap.Meta.gateDeclExt, readBy := "`#count_gate_audit`",
     gained := gainedValues Cleap.Meta.gateDeclExt }]

/-- The predicates the lifter generates beside a lifted type (types' clause 1). -/
def liftedPredicateSuffixes : List Name := [`SW, `AW, `Approx, `Legal, `TY]

/-- Types' clause 1: the candidate types of an invocation that added these lifted types. -/
def typeCandidates (env : Environment) (lifted : Array Name) : NameSet := Id.run do
  let mut out : NameSet := {}
  for l in lifted do
    for t in #[l] ++ (liftedPredicateSuffixes.map (l ++ ·)).toArray do
      if let some (.inductInfo v) := env.find? t then
        for m in v.all do out := out.insert m
  return out

/-! ## Sorting what an invocation added -/

/-- What an invocation added, sorted. -/
structure Outcome where
  recorded : Array (Name × Name) := #[]
  types : Array Name := #[]
  source : Array Name := #[]
  auxiliaries : Array (Name × AuxKind × Name) := #[]
  known : Array Name := #[]
  remainder : Array Name := #[]
  /-- Names a recording row gained that the invocation did not add (reported, not a fault). -/
  recordedElsewhere : Array Name := #[]
  /-- Types the types' clause admits that `generatedTypeExt` did not gain (step E6.2): a fault. -/
  typesUnrecorded : Array Name := #[]
  /-- Declarations the invocation reused and found recorded already: its use records
  (`generatedUseExt`, step E12.1 F1), sorted. Reported, not a fault. -/
  reused : Array (Name × String) := #[]
  deriving Inhabited

/-- What an invocation did, as captured. -/
structure Capture where
  added : Array Name
  /-- Recorded names, each with its row. -/
  recorded : Array (Name × Name)
  /-- Lifted types `liftedTypeExt` gained. -/
  lifted : Array Name := #[]
  /-- Skeletons `skeletonExt` gained. -/
  skeletons : Array Name := #[]
  /-- `@[logic]` definitions in the command. -/
  logicDefs : Nat := 0
  /-- Types `generatedTypeExt` gained (step E6.2). -/
  typesRecorded : Array Name := #[]
  /-- Use records `generatedUseExt` gained (step E12.1). -/
  reused : Array (Cleap.Meta.RecordKind × Name) := #[]

/-- **Sorts the added names** (J1, J2): recorded; types; source; auxiliaries, whose parent chain must
end at one of those (computed to a fixed point); known gaps; remainder. -/
def classify (cap : Capture) (known : List Name) : CoreM Outcome := do
  let env ← getEnv
  let addedSet : NameSet := cap.added.foldl (·.insert ·) {}
  let recSet : NameSet := cap.recorded.foldl (fun s (n, _) => (s.insert n).insert (userName n)) {}
  -- Types (Fable's ruling, 1).
  let cands := typeCandidates env cap.lifted
  let recUses : NameSet := cap.recorded.foldl (fun s (n, _) => (usesOf env n).foldl (·.insert ·) s) {}
  let types := cap.added.filter fun c => cands.contains c && recUses.contains c &&
    !(env.find? c |>.any (·.isUnsafe))
  -- Source (Fable's ruling, 4): only when the counts agree.
  let source := if cap.skeletons.size == cap.logicDefs then
    cap.added.filter cap.skeletons.contains else #[]
  let mut accounted : NameSet := recSet
  for t in types do accounted := accounted.insert t
  for s in source do accounted := accounted.insert s
  let mut cands' : Array (Name × Option (AuxKind × Name)) := #[]
  for c in cap.added do
    unless accounted.contains c do cands' := cands'.push (c, ← auxKind? c)
  -- Fixed point over parents, with clause 8's and 9's use conditions.
  let mut admitted : NameMap (AuxKind × Name) := {}
  let mut changed := true
  while changed do
    changed := false
    let acc := admitted.foldl (fun s n _ => s.insert n) accounted
    let uses : NameSet := acc.foldl (fun s n => (usesOf env n).foldl (·.insert ·) s) {}
    for (c, k?) in cands' do
      if admitted.contains c then continue
      match k? with
      | some (k, p) =>
        if (acc.contains p || acc.contains (userName p)) && (k != .internal || uses.contains c) then
          admitted := admitted.insert c (k, p)
          changed := true
      | none =>
        if isTacticLemma env c then
          if let some p := acc.toList.find? fun n => (usesOf env n).contains c then
            admitted := admitted.insert c (.tacticLemma, p)
            changed := true
  let sortN (xs : Array Name) := xs.qsort Name.lt
  let rest := sortN (cands'.filterMap fun (c, _) => if admitted.contains c then none else some c)
  return {
    recorded := (cap.recorded.filter (addedSet.contains ·.1)).qsort (·.1.lt ·.1)
    types := sortN types
    source := sortN source
    auxiliaries := (sortN (cands'.filterMap fun (c, _) => if admitted.contains c then some c else none)).map
      fun c => let (k, p) := (admitted.find? c).get!; (c, k, p)
    known := rest.filter known.contains
    remainder := rest.filter (!known.contains ·)
    recordedElsewhere := sortN ((cap.recorded.filter (!addedSet.contains ·.1)).map (·.1))
    typesUnrecorded := sortN (types.filter (!cap.typesRecorded.contains ·))
    reused := (cap.reused.map fun (k, n) => (n, k.name)).qsort fun a b =>
      a.1.lt b.1 || (a.1 == b.1 && a.2 < b.2) }

/-- A tactic lemma as reported: `_simp_<n>` (the module's counter elided). -/
def tacticLemmaShape (c : Name) : String :=
  match userName c with
  | .str .anonymous s => s!"private {(s.toList.reverse.dropWhile Char.isDigit).reverse.asString}<n>"
  | n => toString n

/-- The report of an outcome, sorted, one line per name. -/
def Outcome.report (o : Outcome) : MessageData := Id.run do
  let mut lines : Array MessageData := #[m!"recorded {o.recorded.size}, types {o.types.size}, source {o.source.size}, auxiliaries {o.auxiliaries.size}, known {o.known.size}, remainder {o.remainder.size}"]
  for (n, r) in o.recorded do lines := lines.push m!"  recorded {n} ({r})"
  for n in o.types do lines := lines.push m!"  type {n}"
  for n in o.source do lines := lines.push m!"  source {n}"
  for (c, k, p) in o.auxiliaries do
    -- A tactic lemma's number is Lean's counter in the module, not part of what is pinned.
    let c' : MessageData := if k == .tacticLemma then m!"{tacticLemmaShape c}" else m!"{c}"
    lines := lines.push m!"  auxiliary {c'} ({k.describe} of {p})"
  for n in o.known do lines := lines.push m!"  known unrecorded {n} (step E5.1b)"
  for n in o.remainder do lines := lines.push m!"  REMAINDER {n}"
  for n in o.recordedElsewhere do lines := lines.push m!"  recorded, not added here: {n}"
  for n in o.typesUnrecorded do lines := lines.push m!"  TYPE NOT RECORDED {n} (generatedTypeExt)"
  for (n, k) in o.reused do lines := lines.push m!"  reused, recorded at its home: {n} ({k})"
  return MessageData.joinSep lines.toList "\n"

/-! ## Entry points (J3) -/

/-- The kind of a generator entry point. -/
inductive EntryKind where
  | command | attribute | deriving
  deriving DecidableEq, Repr, Inhabited

/-- How a kind is written. -/
def EntryKind.describe : EntryKind → String
  | .command => "command"
  | .attribute => "attribute"
  | .deriving => "deriving handler"

/-- An entry point: its kind and its identifier (the elaborator's declaration, the attribute's
name, or the derived class). -/
abbrev EntryPoint := EntryKind × Name

/-- The audit's own modules: their commands (`#audit_generated`, `#axiom_profile`, …) judge the
generator's output and are not a generator. Excluded by module (Fable's ruling, 5); the fixtures show
two of them add nothing. -/
def auditModules : List Name := [`Cleap.Meta.Audit, `Cleap.Meta.AuditChecks]

/-- **Generator modules outside the library list** (step E9.1, doc/TASK-E9.md): the module inventory
classifies them with the examples, since they build on the joint readers, which are not in the
library's reusable bridge; their commands emit declarations all the same. `#logic_pair_source` and
`#logic_pair_shape` (`Cleap.Meta.PairEnvEmit`), and the pair route of the three graph requests
(`Cleap.Bridge.GraphGenPair`, step G4). `#registration_scope` fails on a module that declares an entry
point, is named like a generator module (`isGeneratorNamed`), and is in neither list.

Since step G6.3 the joint readers, `Cleap.Meta.PairEnvEmit` and `Cleap.Bridge.GraphGenPair` are
reusable-bridge modules of the library list, so their entry points are the generator's. What remains is
step R1's rule-table generator, which builds on an example. -/
def exampleGeneratorModules : List Name := [`Cleap.Bridge.NegTableGen]

/-- The modules whose entry points are the generator's: generator and bridge modules of the library
list (the bridge holds the pairing, `Cleap.Meta.PairGen`), minus the audit's and the foundation
(`Cleap.Category`, step I9: its one command, `library_module`, states the module's own category and
emits no declaration, shown by `Audit/InventoryTests.lean`), and the generator modules outside the
library list (`exampleGeneratorModules`). -/
def generatorModuleSet : NameSet :=
  let lib := Cleap.Meta.Inventory.libraryEntries.foldl (init := {}) fun s (m, c, _) =>
    if (c == .generator || c == .bridge) && !auditModules.contains m &&
        !(Cleap.Meta.Inventory.foundationModules.any (·.1 == m)) then s.insert m else s
  exampleGeneratorModules.foldl (·.insert ·) lib

/-- **Named like a generator module** (criterion 1 of doc/TASK-E9.md): a module of `Cleap.Meta`, or a
module of `Cleap.Bridge` whose last component contains `Gen`. -/
def isGeneratorNamed (m : Name) : Bool :=
  (`Cleap.Meta).isPrefixOf m ||
    ((`Cleap.Bridge).isPrefixOf m && match m with
      | .str _ s => (s.splitOn "Gen").length > 1
      | _ => false)

/-- The module that declares `n`, if imported. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.bind fun i => env.header.moduleNames[i.toNat]?

/-- **The enumeration (J3)**: every command elaborator and attribute declared in a generator module,
and every deriving handler of a class in the `Cleap` namespace (a handler is a closure, so its class
names it). Sorted. -/
def entryPoints : CoreM (Array EntryPoint) := do
  let env ← getEnv
  let gen := generatorModuleSet
  let inGen (n : Name) := (moduleOf? env n).any gen.contains
  let mut out : Array EntryPoint := #[]
  let st := commandElabAttribute.ext.getState env
  for (_, es) in st.table.toList do
    for e in es do
      if inGen e.declName && !out.contains (.command, e.declName) then
        out := out.push (.command, e.declName)
  for (name, impl) in (← attributeMapRef.get).toList do
    if inGen impl.ref then out := out.push (.attribute, name)
  for (cls, _) in (← derivingHandlersRef.get).toList do
    if (`Cleap).isPrefixOf cls then out := out.push (.deriving, cls)
  return out.qsort fun a b => a.2.lt b.2 || (a.2 == b.2 && a.1.describe < b.1.describe)

/-- **The scope of the enumeration** (step E9.1): the modules imported here that declare a command
elaborator or an attribute, are named like a generator module, and are neither a generator module
(`generatorModuleSet`) nor the audit's (`auditModules`), with what they declare. Empty when the
enumeration sees every such module. -/
def outOfScope : CoreM (List (Name × Name)) := do
  let env ← getEnv
  let gen := generatorModuleSet
  let out? (n : Name) : Option (Name × Name) := (moduleOf? env n).bind fun m =>
    if isGeneratorNamed m && !gen.contains m && !auditModules.contains m then some (m, n) else none
  let mut out : Array (Name × Name) := #[]
  let st := commandElabAttribute.ext.getState env
  for (_, es) in st.table.toList do
    for e in es do
      if let some p := out? e.declName then
        unless out.contains p do out := out.push p
  for (_, impl) in (← attributeMapRef.get).toList do
    if let some p := out? impl.ref then
      unless out.contains p do out := out.push p
  return (out.qsort fun a b => a.1.lt b.1 || (a.1 == b.1 && a.2.lt b.2)).toList

/-- The entry points each passing `#registration_check` of this environment ran. -/
initialize checkedExt : SimplePersistentEnvExtension EntryPoint (Array EntryPoint) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- The entries of `knownUnrecorded` that a check met. -/
initialize knownSeenExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- **Known gaps** (Fable's ruling, 6): exact names, in the real fixtures, of declarations a generator
emits and records nowhere, pinned until their fix. Empty since step E5.1b, when the lifter began to
record `T.L.instLifted` in `generatedExt`, its one entry until then. An entry no check meets is stale and fails `#registration_complete`; a name not here
fails its check. Synthetic fixtures (C1) get no entry. -/
def knownUnrecorded : List Name := []

/-- **C3**: the entry points with no check, the checks of no entry point, and stale known gaps. -/
def missingChecks (entries checked : Array EntryPoint) (known seen : List Name) : List String :=
  (entries.toList.filter (!checked.contains ·)).map (fun (k, n) =>
      s!"J3: the generator {k.describe} `{n}` has no registration fixture (`#registration_check`)") ++
    ((checked.toList.eraseDups.filter (!entries.contains ·)).map fun (k, n) =>
      s!"J3: a registration fixture checks the {k.describe} `{n}`, which is not an entry point of the generator") ++
    ((known.filter (!seen.contains ·)).map fun n =>
      s!"J1: the known unrecorded declaration `{n}` was not met by any check: remove it from `knownUnrecorded`")

/-! ## The commands -/

/-- The kind of an entry point, as written in `#registration_check`. -/
syntax registrationKind := &"command" <|> &"attribute" <|> &"deriving" <|> &"excluded"

/-- `#registration_check command E in cmd` (or `attribute E`, `deriving E`). `excluded E` runs the same
check on a command outside the enumeration (the audit's own commands, a synthetic generator of a
test) and records nothing for `#registration_complete`. -/
syntax (name := registrationCheck) "#registration_check " registrationKind ident " in " command : command

/-- The number of `@[logic]` attribute instances in a command. -/
partial def countLogicAttrs (stx : Syntax) : Nat :=
  (if stx.getKind == ``Lean.Parser.Term.attrInstance && Cleap.Meta.isLogicAttr stx then 1 else 0) +
    stx.getArgs.foldl (fun n a => n + countLogicAttrs a) 0

/-- The local constants of a module (the current module's declarations). -/
def localConstants (env : Environment) : NameSet :=
  env.constants.map₂.foldl (fun s n _ => s.insert n) {}

/-- Elaborates a command with asynchronous elaboration off and captures what it did. -/
def runCaptured (cmd : Syntax) : CommandElabM Capture := do
  let before ← getEnv
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand cmd
  let after ← getEnv
  let old := localConstants before
  let added := (localConstants after).toArray.filter (!old.contains ·)
  let recorded := recordingTable.foldl (init := #[]) fun acc r =>
    acc ++ (r.gained before after).map (·, r.name)
  let liftedOld := Cleap.Meta.liftedTypeExt.getState before
  let lifted := (Cleap.Meta.liftedTypeExt.getState after).foldl (init := #[]) fun acc k v =>
    if liftedOld.contains k then acc else acc.push v.lifted
  return { added, recorded, lifted, skeletons := gainedValues Cleap.Meta.skeletonExt before after,
           logicDefs := countLogicAttrs cmd,
           typesRecorded := gainedArray Cleap.Meta.generatedTypeExt before after
           reused := (Cleap.Meta.generatedUseExt.getState after).extract
             (Cleap.Meta.generatedUseExt.getState before).size
             (Cleap.Meta.generatedUseExt.getState after).size }

/-- The first atom of a syntax tree. -/
partial def firstAtom? (stx : Syntax) : Option String :=
  if stx.isAtom then some stx.getAtomVal else stx.getArgs.findSome? firstAtom?

@[command_elab registrationCheck] def elabRegistrationCheck : CommandElab := fun stx => do
  let kw := firstAtom? stx[1]
  let kind : EntryKind := match kw with
    | some "attribute" => .attribute
    | some "deriving" => .deriving
    | _ => .command
  let e := stx[2].getId
  let cap ← runCaptured stx[4]
  if (← MonadLog.hasErrors) then
    throwError "registration: the invocation failed, so nothing was checked"
  let o ← liftCoreM <| classify cap knownUnrecorded
  unless o.remainder.isEmpty do
    throwError "registration: the {kind.describe} `{e}` emitted {o.remainder.size} declaration(s) that no recording extension holds and no clause accounts for: {o.remainder.toList} (J1 of doc/TASK-E5.md)\n{o.report}"
  unless o.typesUnrecorded.isEmpty do
    throwError "registration: the {kind.describe} `{e}` emitted the inductive type(s) {o.typesUnrecorded.toList} and did not record them in `generatedTypeExt` (Q3 of doc/TASK-E6.md)\n{o.report}"
  unless kw == some "excluded" do modifyEnv fun env => checkedExt.addEntry env (kind, e)
  for n in o.known do modifyEnv fun env => knownSeenExt.addEntry env n
  logInfo m!"registration: {kind.describe} `{e}`: {o.report}"

/-- `#registration_entry_points`: lists the generator's entry points (J3). -/
elab "#registration_entry_points" : command => do
  let es ← liftCoreM entryPoints
  logInfo m!"{es.size} entry points:\n{MessageData.joinSep (es.toList.map fun (k, n) => m!"  {k.describe} {n}") "\n"}"

/-- `#registration_scope`: every imported module named like a generator module that declares an entry
point is enumerated (step E9.1); a module outside `generatorModuleSet` and `auditModules` fails it,
named with what it declares. -/
elab "#registration_scope" : command => do
  let out ← liftCoreM outOfScope
  unless out.isEmpty do
    throwError "registration: {out.length} entry point(s) in modules named like generator modules and outside the enumeration (add the module to `exampleGeneratorModules`, or to the library list):\n{"\n".intercalate (out.map fun (m, n) => s!"  {m}: {n}")}"
  -- Count-free (integration rule I1, doc/CHECKS.md): the list `exampleGeneratorModules` is the code.
  logInfo m!"registration: every imported module of `Cleap.Meta` and every `Cleap.Bridge.*Gen*` module that declares an entry point is enumerated"

/-- `#registration_complete`: every entry point has a passing check, every check names an entry point,
and every known gap was met (J3, C3). -/
elab "#registration_complete" : command => do
  let es ← liftCoreM entryPoints
  let env ← getEnv
  -- The enumeration sees only the modules this environment imports: each generator module must be
  -- among them, or a generator added in a module the fixtures don't import would go unseen (J3).
  let absent := (generatorModuleSet.toList.filter (!env.header.moduleNames.contains ·)).mergeSort
    (fun a b => a.toString ≤ b.toString)
  let errs := absent.map (fun m =>
      s!"J3: the generator module `{m}` is not imported here, so its entry points are not enumerated: import it in the registration fixtures") ++
    missingChecks es (checkedExt.getState env) knownUnrecorded (knownSeenExt.getState env).toList
  unless errs.isEmpty do throwError "registration: {errs.length} fault(s)\n{"\n".intercalate errs}"
  -- Count-free (integration rule I1): the enumeration is computed, so a total is a whole-tree fact.
  if es.isEmpty then throwError "registration: no entry points enumerated, so nothing was checked"
  logInfo m!"registration: every entry point of the generator has a passing registration fixture; every known unrecorded declaration met"

/-- `#registration_same_source skel plain, skel' plain', …`: each skeleton and its plain definition have
equal types and equal values, up to their own names (Fable's ruling, 4): every constant under a plain
name in a plain definition is read under the paired skeleton's name, so mutual definitions are
compared together, their references to each other included. -/
syntax (name := registrationSameSource)
  "#registration_same_source " sepBy1(ident ident, ", ") : command

elab_rules : command
  | `(#registration_same_source $[$ss $ps],*) => liftTermElabM do
  let pairs ← (ss.zip ps).mapM fun (s, p) => do
    return (← realizeGlobalConstNoOverloadWithInfo s, ← realizeGlobalConstNoOverloadWithInfo p)
  let env ← getEnv
  -- The longest plain name first, so that one plain name that prefixes another can't capture it.
  let sorted := pairs.qsort fun a b => a.2.toString.length > b.2.toString.length
  let rn (e : Expr) : Expr := e.replace fun
    | .const n us => (sorted.find? (·.2.isPrefixOf n)).map fun (skel, plain) =>
        .const (n.replacePrefix plain skel) us
    | _ => none
  for (skel, plain) in pairs do
    let some sc := env.find? skel | throwError "no {skel}"
    let some pc := env.find? plain | throwError "no {plain}"
    unless rn pc.type == sc.type do
      throwError "registration: the skeleton `{skel}` has type{indentExpr sc.type}\nbut the plain definition `{plain}` has{indentExpr pc.type}"
    unless (pc.value?.map rn) == sc.value? do
      throwError "registration: the skeleton `{skel}` and the plain definition `{plain}` have different values"
    logInfo m!"registration: the skeleton `{skel}` equals `{plain}` (type and value)"

end Audit.Registration
