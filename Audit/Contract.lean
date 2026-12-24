import Cleap.Meta.Capability
import Cleap.Std.Contract

/-!
# Audit.Contract: an owned lift against its capability contract (step E6.3)

doc/TASK-E6.md Q5–Q7; doc/DESIGN.md D42. The contracts are data in `Cleap/Std/Contract.lean`. For an
owned lift, the instances checked are the owner's: every instance of a library class on the lift that
the owner scan (`Cleap.Meta.ownerScan`, step E5.2) finds and doesn't flag, global or scoped. The check,
`contractViolations`, is a pure function of the contract and those instances:

* **C1** a class of a row with no instance on the lift (a capability in the table with no instance);
* **C2** an instance whose class is in no row (an instance with no row);
* **C3** an instance taking, as an instance argument, a class its row doesn't list as a hypothesis on
  the fields;
* **C4** an operation of a row that is no field of the row's classes;
* **C5** a fact of a row that is not declared;
* **C6** a class in two rows (each instance has one row);
* **C7** two providers (step E7.3, doc/TASK-E7.md M3): two instances of one class of a row whose
  normalised heads unify (`headsOverlap`), not declared as a specialisation in the row. Hypotheses
  are taken to overlap always: an instance's instance arguments are positive requirements, and Lean
  has no way to state that two of them exclude each other, so a context can supply both;
* **C8** a declared specialisation that is stale: one of its instances is not the owner's, they are
  of different classes or not of the row, or their heads don't overlap.
* **C9** a declared specialisation without its evidence (step E8.5, doc/TASK-E8.md H8): two distinct
  providers, a reason, a minimal client that selects the intended provider, a test under the combined
  imports that selects it too, and, where the providers' executable operations differ at the special
  head, the explicit choice or the preservation theorem (`Specialisation.agreement`). The pure part
  (`contractViolations`) checks that each is given; `specialisationEvidence` checks each against the
  environment: which instance each client's value is (elaboration chose it in the client's module),
  the client's imports, and the data fields of the two instances at the special head.
* **C10** an instance about another provider (step C6.1, doc/TASK-C6.md K1): a class such as
  `KicsLean.OpenSteps α` takes an instance (`Normalize α`) as a parameter, and the owner's instance
  fixes it to one that isn't what resolution gives a client there. Its fact then says nothing of the
  search a client runs. C7 doesn't see it: two such instances have different heads.

Both owner checks stay (Q7): the owner scan says who supplied an instance, Y7's check (step B7) which
instance a claim selected, and this check whether what the owner supplies is what it promises.

`#owner_contract` runs the check for every contract of `Cleap.Std.Contract.all`; it first requires every
module of each owner (`Cleap.Meta.liftOwners`) to be imported, so an instance can't be missed by a
module left out. `#owner_contract_reference C L` compares a lift `L` derived with a comparable shape
against contract `C`: a report, never a failure (Q5).
-/

open Lean Meta Elab Command Cleap.Std.Contract

namespace Audit.Contract

/-- One instance of the owner's on the lift: name, class, and the classes of its instance arguments. -/
structure InstFact where
  inst : Name
  cls : Name
  hyps : List Name
  deriving Repr, Inhabited, BEq

/-- **The check** (C1–C8, C10). `isField cls op`: `op` is a field projection of the class `cls`;
`declared n`: `n` is a declaration; `overlap i j`: the heads of the instances `i` and `j` unify
(`headsOverlap`); `foreign i`: the classes of the instance parameters in the head of `i` that
aren't the instances resolution gives there (`foreignParams`). -/
def contractViolations (c : LiftContract) (insts : List InstFact) (isField : Name → Name → Bool)
    (declared : Name → Bool) (overlap : Name → Name → Bool := fun _ _ => false)
    (foreign : Name → List Name := fun _ => []) : List String := Id.run do
  let mut out : Array String := #[]
  let rowOf (cls : Name) : Option Row := c.rows.find? (·.classes.contains cls)
  for r in c.rows do
    for cls in r.classes do
      unless insts.any (·.cls == cls) do
        out := out.push s!"C1 {c.lift}, row `{r.capability}`: no instance of `{cls}` on the lift"
      if (c.rows.filter (·.classes.contains cls)).length > 1 then
        out := out.push s!"C6 {c.lift}: `{cls}` is in more than one row (row `{r.capability}`)"
    for op in r.operations do
      unless r.classes.any (isField · op) do
        out := out.push s!"C4 {c.lift}, row `{r.capability}`: `{op}` is no field of {r.classes}"
    for f in r.facts do
      unless declared f do
        out := out.push s!"C5 {c.lift}, row `{r.capability}`: the fact `{f}` is not declared"
    -- C7: two providers of one class with overlapping heads, each pair once, in the order found.
    let mine := insts.filter (r.classes.contains ·.cls)
    let declaredPair (i j : Name) : Bool :=
      r.specialisations.any fun s => (s.general == i && s.special == j) || (s.general == j && s.special == i)
    for (i, k) in mine.zipIdx do
      for j in mine.drop (k + 1) do
        if i.cls == j.cls && overlap i.inst j.inst && !declaredPair i.inst j.inst then
          out := out.push s!"C7 {c.lift}, row `{r.capability}`: `{i.inst}` and `{j.inst}` both provide `{i.cls}` for overlapping heads; remove one, or declare it a specialisation of the other, with its reason"
    -- C8: a declared specialisation must name two of the owner's instances of one class of the row,
    -- with overlapping heads.
    for sp in r.specialisations do
      match mine.find? (·.inst == sp.general), mine.find? (·.inst == sp.special) with
      | some g, some t =>
        unless g.cls == t.cls && overlap g.inst t.inst do
          out := out.push s!"C8 {c.lift}, row `{r.capability}`: the specialisation `{sp.special}` of `{sp.general}` is stale: their heads don't overlap or their classes differ"
      | _, _ =>
        out := out.push s!"C8 {c.lift}, row `{r.capability}`: the specialisation `{sp.special}` of `{sp.general}` names an instance that is not the owner's in this row"
      -- C9 (E8.5, H8): the evidence an exception must carry, present.
      let pre := s!"C9 {c.lift}, row `{r.capability}`: the specialisation `{sp.special}` of `{sp.general}`"
      if sp.general == sp.special then
        out := out.push s!"{pre} names one instance twice: an exception needs two distinct providers"
      if sp.reason.trimAscii.copy.isEmpty then
        out := out.push s!"{pre} gives no reason"
      if sp.client.isNone then
        out := out.push s!"{pre} has no minimal client (a definition, in a module importing only the providers, whose value instance resolution chose)"
      if sp.combined.isNone then
        out := out.push s!"{pre} has no test under the combined imports"
  for i in insts do
    match rowOf i.cls with
    | none => out := out.push s!"C2 {c.lift}: the instance `{i.inst}` of `{i.cls}` has no row"
    | some r =>
      for h in i.hyps.eraseDups do
        unless r.fieldHyps.contains h do
          out := out.push s!"C3 {c.lift}, row `{r.capability}`: the instance `{i.inst}` takes `{h}` of a field, not a hypothesis of the row"
      for p in foreign i.inst do
        out := out.push s!"C10 {c.lift}, row `{r.capability}`: the instance `{i.inst}` is about a `{p}` that is not the one resolution gives a client"
  return out.toList

-- The check on a small contract: one row, one instance (C1, C2, C3, C4, C5 each once).
private def tiny : LiftContract :=
  { lift := `T.L, owner := `M,
    rows := [{ capability := "terms", classes := [`C], operations := [`C.op, `C.nope],
               fieldHyps := [`C], facts := [`fact, `missing] }] }
#guard contractViolations tiny [⟨`i, `C, [`C]⟩] (fun c op => op == c ++ `op) (· == `fact) =
  ["C4 T.L, row `terms`: `C.nope` is no field of [C]", "C5 T.L, row `terms`: the fact `missing` is not declared"]
#guard contractViolations tiny [⟨`j, `D, []⟩, ⟨`i, `C, [`E]⟩] (fun c op => op == c ++ `op || op == c ++ `nope)
    (fun _ => true) =
  ["C2 T.L: the instance `j` of `D` has no row",
   "C3 T.L, row `terms`: the instance `i` takes `E` of a field, not a hypothesis of the row"]
#guard contractViolations tiny [] (fun _ _ => true) (fun _ => true) =
  ["C1 T.L, row `terms`: no instance of `C` on the lift"]

-- C7 and C8 on a small contract (T3 of doc/TASK-E7.md, as a pure function; the heads' overlap is
-- tested on real instances below): two providers for one head fail; the same pair declared as a
-- specialisation passes; a declaration naming a missing instance is stale; a class in two rows
-- still fails C6.
private def twoProv (sp : List Specialisation) : LiftContract :=
  { lift := `T.L, owner := `M,
    rows := [{ capability := "terms", classes := [`C], specialisations := sp }] }
private def ov (i j : Name) : Bool := (i == `a && j == `b) || (i == `b && j == `a)
#guard contractViolations (twoProv []) [⟨`a, `C, []⟩, ⟨`b, `C, []⟩] (fun _ _ => true) (fun _ => true) ov =
  ["C7 T.L, row `terms`: `a` and `b` both provide `C` for overlapping heads; remove one, or declare it a specialisation of the other, with its reason"]
#guard contractViolations (twoProv [{
      general := `a, special := `b, reason := "b is faster on T",
      client := some `cl, combined := some `co }]) [⟨`a, `C, []⟩, ⟨`b, `C, []⟩]
    (fun _ _ => true) (fun _ => true) ov = []
#guard contractViolations (twoProv []) [⟨`a, `C, []⟩, ⟨`c, `C, []⟩] (fun _ _ => true) (fun _ => true) ov = []
#guard contractViolations (twoProv [{
      general := `a, special := `z, reason := "gone",
      client := some `cl, combined := some `co }]) [⟨`a, `C, []⟩] (fun _ _ => true) (fun _ => true) ov =
  ["C8 T.L, row `terms`: the specialisation `z` of `a` names an instance that is not the owner's in this row"]
#guard contractViolations (twoProv [{
      general := `a, special := `c, reason := "no overlap",
      client := some `cl, combined := some `co }]) [⟨`a, `C, []⟩, ⟨`c, `C, []⟩]
    (fun _ _ => true) (fun _ => true) ov =
  ["C8 T.L, row `terms`: the specialisation `c` of `a` is stale: their heads don't overlap or their classes differ"]
-- C9's pure part (T5 of doc/TASK-E8.md): an exception with no minimal client, no combined test, no
-- reason, or one instance twice, fails, each named.
#guard contractViolations (twoProv [{ general := `a, special := `b, reason := "b is faster on T" }])
    [⟨`a, `C, []⟩, ⟨`b, `C, []⟩] (fun _ _ => true) (fun _ => true) ov =
  ["C9 T.L, row `terms`: the specialisation `b` of `a` has no minimal client (a definition, in a module importing only the providers, whose value instance resolution chose)",
   "C9 T.L, row `terms`: the specialisation `b` of `a` has no test under the combined imports"]
#guard contractViolations (twoProv [{
      general := `a, special := `a, reason := " ",
      client := some `cl, combined := some `co }]) [⟨`a, `C, []⟩, ⟨`b, `C, []⟩]
    (fun _ _ => true) (fun _ => true) ov =
  ["C7 T.L, row `terms`: `a` and `b` both provide `C` for overlapping heads; remove one, or declare it a specialisation of the other, with its reason",
   "C8 T.L, row `terms`: the specialisation `a` of `a` is stale: their heads don't overlap or their classes differ",
   "C9 T.L, row `terms`: the specialisation `a` of `a` names one instance twice: an exception needs two distinct providers",
   "C9 T.L, row `terms`: the specialisation `a` of `a` gives no reason"]
#guard contractViolations (twoProv []) [⟨`a, `C, []⟩, ⟨`c, `C, []⟩] (fun _ _ => true) (fun _ => true) ov
    (fun i => if i == `c then [`D] else []) =
  ["C10 T.L, row `terms`: the instance `c` is about a `D` that is not the one resolution gives a client"]
private def twoRows : LiftContract :=
  { lift := `T.L, owner := `M,
    rows := [{ capability := "x", classes := [`C] }, { capability := "y", classes := [`C] }] }
#guard (contractViolations twoRows [⟨`a, `C, []⟩] (fun _ _ => true) (fun _ => true) ov).any
  (·.startsWith "C6 ")

/-- **Whether two instances' heads overlap** (C7): each instance's type, its binders opened as fresh
metavariables and reduced to its conclusion (the normalised head), unify at instance transparency.
Then some goal is solved by both. -/
def headsOverlap (i j : Name) : MetaM Bool :=
  withoutModifyingState <| withNewMCtxDepth do
    let (_, _, hi) ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels i))
    let (_, _, hj) ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels j))
    withTransparency .instances (isDefEq hi hj)

-- `headsOverlap` on real instances (T3): a general and a special head overlap, whatever their
-- hypotheses; two different heads don't; a head overlaps itself under renamed variables.
namespace OverlapTest
class E7C (α : Type) where
  x : Nat
class E7H (α : Type) where
instance general {α : Type} [E7H α] : E7C (List α) := ⟨0⟩
instance special : E7C (List Nat) := ⟨1⟩
instance other {α : Type} : E7C (Option α) := ⟨2⟩
instance general' {β : Type} : E7C (List β) := ⟨3⟩
/-- info: [true, false, true, false] -/
#guard_msgs in
run_meta do
  let o (i j : Name) := headsOverlap (`Audit.Contract.OverlapTest ++ i) (`Audit.Contract.OverlapTest ++ j)
  logInfo m!"{[← o `general `special, ← o `general `other, ← o `general `general', ← o `special `other]}"
end OverlapTest

/-- **The instance parameters in an instance's head that resolution wouldn't give** (C10): for each
parameter of the head's class that is itself an instance, the class, if the instance found for the
same type under the instance's own hypotheses isn't definitionally the one written (at instance
transparency). -/
def foreignParams (i : Name) : MetaM (List Name) := do
  let ci ← getConstInfo i
  forallTelescopeReducing ci.type fun _ head => do
    let mut out : Array Name := #[]
    let mut fnType ← inferType head.getAppFn
    for a in head.getAppArgs do
      let .forallE _ _ b bi ← whnfR fnType | break
      fnType := b.instantiate1 a
      if bi.isInstImplicit then
        let cls ← inferType a
        let same ← match ← synthInstance? cls with
          | some j => withTransparency .instances (isDefEq a j)
          | none => pure false
        unless same do out := out.push (cls.getAppFn.constName?.getD .anonymous)
    return out.toList

namespace ForeignTest
class Op (α : Type) where
  op : α
class Law (α : Type) [Op α] : Prop where
  law : (Op.op : α) = Op.op
instance chosen : Op Nat := ⟨0⟩
@[reducible] def other : Op Nat := ⟨1⟩
instance good : Law Nat := ⟨rfl⟩
instance wrong : @Law Nat other := @Law.mk Nat other rfl
instance under {α : Type} [Op α] : Op (List α) := ⟨[Op.op]⟩
instance goodUnder {α : Type} [Op α] : Law (List α) := ⟨rfl⟩
/-- info: [[], [Audit.Contract.ForeignTest.Op], []] -/
#guard_msgs in
run_meta do logInfo m!"{← [``good, ``wrong, ``goodUnder].mapM foreignParams}"
-- The two laws have different heads, so C7 finds no second provider, and C10 names the wrong one.
/-- info: false -/
#guard_msgs in
run_meta do logInfo m!"{← headsOverlap ``good ``wrong}"
end ForeignTest

/-- The overlap relation on a list of instances, computed once per pair of the same class. -/
def overlapOf (insts : List InstFact) : MetaM (Name → Name → Bool) := do
  let mut pairs : Array (Name × Name) := #[]
  for (i, k) in insts.zipIdx do
    for j in insts.drop (k + 1) do
      if i.cls == j.cls && (← headsOverlap i.inst j.inst) then pairs := pairs.push (i.inst, j.inst)
  return fun a b => pairs.contains (a, b) || pairs.contains (b, a)

/-! ### C9 against the environment (step E8.5, H8) -/

/-- **The instance a client selects**: the head of its value, through `inferInstance`,
`inferInstanceAs` and `id` (the instance is their last argument). -/
partial def selectedInstance (e : Expr) : Option Name :=
  let e := e.headBeta
  match e.getAppFn.constName? with
  | some n =>
    if n == ``inferInstance || n == `inferInstanceAs || n == ``id then
      if e.getAppNumArgs == 0 then none else selectedInstance e.appArg!
    else some n
  | none => none

/-- The modules `m` imports, directly. -/
def directImports (env : Environment) (m : Name) : Array Name :=
  match env.getModuleIdx? m with
  | some i => (env.header.moduleData[i.toNat]?.map (·.imports.map (·.module))).getD #[]
  | none => if env.mainModule == m then env.header.imports.map (·.module) else #[]

/-- The modules `m` imports, transitively. -/
partial def importClosure (env : Environment) (m : Name) : NameSet :=
  go (directImports env m).toList {}
where
  go : List Name → NameSet → NameSet
    | [], s => s
    | n :: rest, s => if s.contains n then go rest s else go ((directImports env n).toList ++ rest) (s.insert n)

/-- Whether a module is the project's (not Lean's own). -/
def projectModule (m : Name) : Bool :=
  [`Cleap, `KicsLean, `Audit, `AuditFixtures, `Experiments].any (·.isPrefixOf m)

/-- The module that declares `n`, if imported (or this module). -/
def declModule (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- **The data fields where two instances differ at the special head**: `general` applied where its
head meets `special`'s (its instance arguments resolved there), then each field that is not a proof
compared by definitional equality. `none` when `general` doesn't apply there. -/
def differingFields (cls general special : Name) : MetaM (Option (List Name)) :=
  withoutModifyingState <| withNewMCtxDepth do
    let sC ← mkConstWithFreshMVarLevels special
    forallTelescopeReducing (← inferType sC) fun xs sHead => do
      let sInst := mkAppN sC xs
      let gC ← mkConstWithFreshMVarLevels general
      let (ms, bis, gHead) ← forallMetaTelescopeReducing (← inferType gC)
      unless ← isDefEq gHead sHead do return none
      for (m, bi) in ms.zip bis do
        if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then
          match ← synthInstance? (← inferType m) with
          | some i => m.mvarId!.assign i
          | none => return none
      let gInst ← instantiateMVars (mkAppN gC ms)
      let mut out : List Name := []
      for f in getStructureFieldsFlattened (← getEnv) cls (includeSubobjectFields := false) do
        let pg ← mkProjection gInst f
        let ps ← mkProjection sInst f
        if ← isProp (← inferType pg) then continue
        unless ← isDefEq pg ps do out := out ++ [f]
      return some out

/-- **C9 against the environment**: each client exists and selects the intended provider; the
minimal client's module imports nothing of the project but the providers' modules; the combined test's
test is in a module of its own that imports the client's; where the providers' data fields differ at
the special head, the agreement is named, and it is an explicit choice (a definition whose value uses
the special provider) or a preservation theorem (whose statement names both providers). `cls` is the specialisation's class. -/
def specialisationEvidence (lift : Name) (capability : String) (cls : Name) (sp : Specialisation) :
    MetaM (List String) := do
  let env ← getEnv
  let pre := s!"C9 {lift}, row `{capability}`: the specialisation `{sp.special}` of `{sp.general}`"
  let mut out : Array String := #[]
  let providers := [declModule env sp.general, declModule env sp.special]
  for (role, n?) in [("minimal client", sp.client), ("test under the combined imports", sp.combined)] do
    let some n := n? | continue
    let some ci := env.find? n
      | out := out.push s!"{pre}: its {role} `{n}` is not declared"; continue
    match (Cleap.Meta.valueOrProof? ci).bind selectedInstance with
    | some i =>
      unless i == sp.special do
        out := out.push s!"{pre}: its {role} `{n}` selects `{i}`, not the intended provider `{sp.special}`"
    | none => out := out.push s!"{pre}: its {role} `{n}` is not an instance chosen by resolution"
  if let some cl := sp.client then
    if env.contains cl then
      let m := declModule env cl
      let extra := (directImports env m).toList.filter fun i => projectModule i && !providers.contains i
      unless extra.isEmpty do
        out := out.push s!"{pre}: its minimal client's module `{m}` imports more of the project than the providers' modules: {extra}"
      if let some co := sp.combined then
        if env.contains co then
          let mc := declModule env co
          -- The combined test elaborates in a module of its own, which imports the client's.
          if mc == m then
            out := out.push s!"{pre}: its test under the combined imports is in the minimal client's own module `{m}`; it needs a module that imports it"
          else unless (importClosure env mc).contains m do
            out := out.push s!"{pre}: its test under the combined imports, in `{mc}`, doesn't import the minimal client's module `{m}`"
  match ← differingFields cls sp.general sp.special with
  | some [] => pure ()
  | r =>
    let what := match r with
      | some fs => s!"the data fields {fs} differ at the special head"
      | none => "the general instance doesn't apply at the special head, so its operations can't be compared"
    match sp.agreement with
    | none => out := out.push s!"{pre}: {what}; name the explicit choice at the use or the preservation theorem (`agreement`)"
    | some a =>
      match env.find? a with
      | none => out := out.push s!"{pre}: its agreement `{a}` is not declared"
      | some ci =>
        -- An explicit choice is a definition whose value is the intended provider; a preservation
        -- theorem states something about both providers. Anything else is no evidence.
        let tyUses := ci.type.getUsedConstants
        let valUses := (Cleap.Meta.valueOrProof? ci).map (·.getUsedConstants) |>.getD #[]
        let choice := !(ci matches .thmInfo _) && valUses.contains sp.special
        let preservation := (ci matches .thmInfo _) && tyUses.contains sp.general && tyUses.contains sp.special
        unless choice || preservation do
          out := out.push s!"{pre}: its agreement `{a}` is neither an explicit choice (a definition whose value uses `{sp.special}`) nor a preservation theorem (whose statement names both `{sp.general}` and `{sp.special}`)"
  return out.toList

/-- The classes of the instance arguments of a declaration's type. -/
def instHyps (n : Name) : MetaM (List Name) := do
  let ci ← getConstInfo n
  forallTelescope ci.type fun xs _ => do
    let mut out : Array Name := #[]
    for x in xs do
      if (← x.fvarId!.getBinderInfo).isInstImplicit then
        if let some h := (← inferType x).getAppFn.constName? then out := out.push h
    return out.toList

/-- The owner's instances on `lift`: the owner scan's findings for it that are not flagged and not
local, and not from the owner's bridge part (step G6.3: proof-side classes, outside the contract). -/
def ownerInstances (lift : Name) : MetaM (List InstFact) := do
  let mut out : Array InstFact := #[]
  for f in ← Cleap.Meta.ownerScan do
    if f.lift == lift && !f.flagged && !f.bridgePart && !(f.scope matches .local) then
      out := out.push { inst := f.inst, cls := f.cls, hyps := ← instHyps f.inst }
  return out.toList

/-- Whether `op` is a field projection of the structure `cls`. -/
def isFieldIn (env : Environment) (cls op : Name) : Bool :=
  op.getPrefix == cls && match op with
    | .str _ s => (getStructureFieldsFlattened env cls (includeSubobjectFields := false)).contains (.mkSimple s)
    | _ => false

/-- The violations of contract `c` in this environment, the instances named in `drop` left out (as in
a copy of the owner without them, T5). -/
def violationsOf (c : LiftContract) (drop : List Name := []) : MetaM (List String × List InstFact) := do
  let env ← getEnv
  let insts := (← ownerInstances c.lift).filter (!drop.contains ·.inst)
  let mut evidence : List String := []
  for r in c.rows do
    for sp in r.specialisations do
      if let some i := insts.find? (·.inst == sp.special) then
        evidence := evidence ++ (← specialisationEvidence c.lift r.capability i.cls sp)
  let mut foreign : NameMap (List Name) := {}
  for i in insts do foreign := foreign.insert i.inst (← foreignParams i.inst)
  return (contractViolations c insts (isFieldIn env) env.contains (← overlapOf insts)
    (fun n => (foreign.find? n).getD []) ++ evidence, insts)

/-- The report of a passing contract: one line per row with its instances. -/
def report (c : LiftContract) (insts : List InstFact) : String := Id.run do
  let mut lines : Array String :=
    #[s!"contract of {c.lift} (owner {c.owner}): {c.rows.length} rows, {insts.length} instances, each in its row; no violation"]
  for r in c.rows do
    let mine := (insts.filter (r.classes.contains ·.cls)).map (·.inst)
    let facts := if r.facts.isEmpty then "" else s!"; facts {r.facts.length}"
    lines := lines.push s!"  {r.capability}: {r.classes.length} classes, {mine.length} instances, {r.operations.length} operations{facts}"
  return "\n".intercalate lines.toList

/-- The owner's modules this environment lacks, for the lift `c.lift`. -/
def missingOwnerModules (c : LiftContract) : CoreM (List Name) := do
  let env ← getEnv
  let some o := Cleap.Meta.liftOwners.find? (fun o => Cleap.Meta.liftedTypeName o.type == c.lift)
    | throwError "contract: `{c.lift}` is the lift of no owner of `Cleap.Meta.liftOwners`"
  return o.modules.filter fun m => (env.getModuleIdx? m).isNone && env.mainModule != m

/-- `#owner_contract`: every owned lift against its contract (`Cleap.Std.Contract.all`). Fails on a
violation, or on an owner module this environment doesn't import. Every owned lift must have a
contract. -/
elab "#owner_contract" : command => liftTermElabM do
  for o in Cleap.Meta.liftOwners do
    let L := Cleap.Meta.liftedTypeName o.type
    unless Cleap.Std.Contract.all.any (·.lift == L) do
      throwError "contract: the owned lift `{L}` has no contract in `Cleap.Std.Contract.all` (Q5 of doc/TASK-E6.md)"
  let mut msgs : Array String := #[]
  for c in Cleap.Std.Contract.all do
    let missing ← missingOwnerModules c
    unless missing.isEmpty do
      throwError "contract: the owner modules {missing} of `{c.lift}` are not imported, so their instances can't be checked"
    let (vs, insts) ← violationsOf c
    unless vs.isEmpty do
      throwError ("\n".intercalate (s!"contract of {c.lift}: {vs.length} violations (Q5 of doc/TASK-E6.md)" :: vs))
    msgs := msgs.push (report c insts)
  logInfo ("\n".intercalate msgs.toList)

/-- The instances of library classes on a lift `L` (every instance whose class arguments include an
application of `L`), wherever declared. -/
def instancesOn (L : Name) : MetaM (List InstFact) := do
  let env ← getEnv
  let lib := Cleap.Meta.Inventory.librarySetOf env
  let mut out : Array InstFact := #[]
  for (n, _, _) in Cleap.Meta.instancesWithScope env do
    let some ci := env.find? n | continue
    let (cls?, heads) ← forallTelescopeReducing ci.type fun _ b => do
      let b ← whnfR b
      let args ← b.getAppArgs.mapM fun a => return (← whnfR a).getAppFn.constName?
      return (b.getAppFn.constName?, args.filterMap id)
    let some cls := cls? | continue
    unless isClass env cls && (Cleap.Meta.moduleOf? env cls).any lib.contains do continue
    if heads.contains L then out := out.push { inst := n, cls, hyps := ← instHyps n }
  return out.toList

/-- **The reference comparison** (Q5): which rows of `c` a lift `L` of comparable shape supplies
fully, partly or not at all, and which of its classes have no row. A report only. -/
def referenceReport (c : LiftContract) (L : Name) (insts : List InstFact) : String := Id.run do
  let has (cls : Name) := insts.any (·.cls == cls)
  let mut full : Array String := #[]
  let mut part : Array String := #[]
  let mut none : Array String := #[]
  for r in c.rows do
    if r.classes.isEmpty then continue
    let n := (r.classes.filter has).length
    if n == r.classes.length then full := full.push r.capability
    else if n == 0 then none := none.push r.capability
    else part := part.push s!"{r.capability} ({(r.classes.filter (!has ·))} missing)"
  let extra := (insts.map (·.cls)).eraseDups.filter fun cls => !c.rows.any (·.classes.contains cls)
  return s!"reference {L} against the contract of {c.lift}: {insts.length} instances\n  rows supplied: {full.toList}\n  rows in part: {part.toList}\n  rows not supplied: {none.toList}\n  classes with no row: {extra}"

/-- `#owner_contract_reference C L`: the reference comparison of the lift `L` with contract `C`
(a term of type `LiftContract` given by its constant name). -/
elab "#owner_contract_reference " c:ident L:ident : command => liftTermElabM do
  let cn ← realizeGlobalConstNoOverloadWithInfo c
  let some (_, c) := Cleap.Std.Contract.named.find? (·.1 == cn)
    | throwError "contract: `{cn}` is not a contract of `Cleap.Std.Contract.all`"
  let l ← realizeGlobalConstNoOverloadWithInfo L
  logInfo (referenceReport c l (← instancesOn l))

end Audit.Contract
