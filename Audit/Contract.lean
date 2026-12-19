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
* **C6** a class in two rows (each instance has one row);
* **C7** two providers (step E7.3, doc/TASK-E7.md M3): two instances of one class of a row whose
  normalised heads unify (`headsOverlap`), not declared as a specialisation in the row. Hypotheses
  are taken to overlap always: an instance's instance arguments are positive requirements, and Lean
  has no way to state that two of them exclude each other, so a context can supply both;
* **C8** a declared specialisation that is stale: one of its instances is not the owner's, they are
  of different classes or not of the row, or their heads don't overlap.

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

/-- **The check** (C1–C8). `isField cls op`: `op` is a field projection of the class `cls`;
`declared n`: `n` is a declaration; `overlap i j`: the heads of the instances `i` and `j` unify
(`headsOverlap`). -/
def contractViolations (c : LiftContract) (insts : List InstFact) (isField : Name → Name → Bool)
    (declared : Name → Bool) (overlap : Name → Name → Bool := fun _ _ => false) : List String := Id.run do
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
#guard contractViolations (twoProv [⟨`a, `b, "b is faster on T"⟩]) [⟨`a, `C, []⟩, ⟨`b, `C, []⟩]
    (fun _ _ => true) (fun _ => true) ov = []
#guard contractViolations (twoProv []) [⟨`a, `C, []⟩, ⟨`c, `C, []⟩] (fun _ _ => true) (fun _ => true) ov = []
#guard contractViolations (twoProv [⟨`a, `z, "gone"⟩]) [⟨`a, `C, []⟩] (fun _ _ => true) (fun _ => true) ov =
  ["C8 T.L, row `terms`: the specialisation `z` of `a` names an instance that is not the owner's in this row"]
#guard contractViolations (twoProv [⟨`a, `c, "no overlap"⟩]) [⟨`a, `C, []⟩, ⟨`c, `C, []⟩]
    (fun _ _ => true) (fun _ => true) ov =
  ["C8 T.L, row `terms`: the specialisation `c` of `a` is stale: their heads don't overlap or their classes differ"]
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

/-- The overlap relation on a list of instances, computed once per pair of the same class. -/
def overlapOf (insts : List InstFact) : MetaM (Name → Name → Bool) := do
  let mut pairs : Array (Name × Name) := #[]
  for (i, k) in insts.zipIdx do
    for j in insts.drop (k + 1) do
      if i.cls == j.cls && (← headsOverlap i.inst j.inst) then pairs := pairs.push (i.inst, j.inst)
  return fun a b => pairs.contains (a, b) || pairs.contains (b, a)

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
  return (contractViolations c insts (isFieldIn env) env.contains (← overlapOf insts), insts)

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
