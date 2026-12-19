import Cleap.Meta.Capability
import Cleap.Std.Contract

/-!
# Audit.Contract: an owned lift against its capability contract (step E6.3)

doc/TASK-E6.md Q5–Q7; doc/DESIGN.md D42. The contracts are data in `Cleap/Std/Contract.lean`. For an
owned lift, the instances checked are the owner's: every instance of a runtime class on the lift that
the owner scan (`Cleap.Meta.ownerScan`, step E5.2) finds and doesn't flag, global or scoped. The check,
`contractViolations`, is a pure function of the contract and those instances:

* **C1** a class of a row with no instance on the lift (a capability in the table with no instance);
* **C2** an instance whose class is in no row (an instance with no row);
* **C3** an instance taking, as an instance argument, a class its row doesn't list as a hypothesis on
  the fields;
* **C4** an operation of a row that is no field of the row's classes;
* **C5** a fact of a row that is not declared;
* **C6** a class in two rows (each instance has one row).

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

/-- **The check** (C1–C6). `isField cls op`: `op` is a field projection of the class `cls`;
`declared n`: `n` is a declaration. -/
def contractViolations (c : LiftContract) (insts : List InstFact) (isField : Name → Name → Bool)
    (declared : Name → Bool) : List String := Id.run do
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
  for i in insts do
    match rowOf i.cls with
    | none => out := out.push s!"C2 {c.lift}: the instance `{i.inst}` of `{i.cls}` has no row"
    | some r =>
      for h in i.hyps.eraseDups do
        unless r.fieldHyps.contains h do
          out := out.push s!"C3 {c.lift}, row `{r.capability}`: the instance `{i.inst}` takes `{h}` of a field, not a hypothesis of the row"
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
local. -/
def ownerInstances (lift : Name) : MetaM (List InstFact) := do
  let mut out : Array InstFact := #[]
  for f in ← Cleap.Meta.ownerScan do
    if f.lift == lift && !f.flagged && !(f.scope matches .local) then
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
  return (contractViolations c insts (isFieldIn env) env.contains, insts)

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

/-- The instances of runtime classes on a lift `L` (every instance whose class arguments include an
application of `L`), wherever declared. -/
def instancesOn (L : Name) : MetaM (List InstFact) := do
  let env ← getEnv
  let lib := Cleap.Meta.Inventory.librarySet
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
