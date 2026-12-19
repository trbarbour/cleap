import Audit.Registration
import Cleap.Meta.Audit

/-!
# Audit.Types: the audit of generated inductive types (step E6.2)

doc/TASK-E6.md Q3; doc/DESIGN.md D29; REPORT-E5 F4. A generator that emits an inductive type records
it in `generatedTypeExt` (`Cleap.Meta.recordGeneratedTypes`). Until step E6 the lifted types were
accounted for by a clause of the registration rule (`Audit/Registration.lean`, types), and audited only
where a recorded declaration's dependency walk reached them. `#audit_types` checks each recorded type
directly. For the mutual group of each recorded type (`InductiveVal.all`):

1. **the group is recorded**: every member is in `generatedTypeExt`, and each recorded name is an
   inductive type;
2. **constructors and recursors**: every constructor of every member, and the member's recursor
   `T.rec`, are present;
3. **Lean's auxiliaries**, by the written rule of step E5 (`Audit.Registration.auxKind?`): every
   constant whose clause chain ends at a member or a constructor of the group (`casesOn`, `recOn`,
   `below`, `brecOn` and their parts, `noConfusion`, `noConfusionType`, `injEq`, `ctorIdx`, …);
4. **safety**: nothing in the group, its constructors, recursors or auxiliaries is `unsafe`, partial,
   `@[implemented_by]` or `@[extern]`;
5. **axioms** (check 3 of the audit, D29): the types, constructors, recursors and auxiliary definitions
   use no axiom (profile `none`); an auxiliary theorem at most `propext` and `Quot.sound`.

On success `#audit_types` records each recorded type as checked (`auditRunExt`, kind `type`), for the
coverage check (step E6.1). The registration check keeps its own types' clause and compares it with
these records (`Audit/Registration.lean`), so the fixtures stay independent of the records (the review
of E5).
-/

open Lean Elab Command Meta Cleap.Meta Audit.Registration

namespace Audit.Types

/-- What the audit of one group found. -/
structure GroupFacts where
  members : Array Name := #[]
  ctors : Array Name := #[]
  recursors : Array Name := #[]
  /-- Auxiliaries, with the clause that admits each. -/
  auxiliaries : Array (Name × AuxKind) := #[]
  /-- Whether the group's members are inductive predicates (their type ends in `Prop`). -/
  predicate : Bool := false
  deriving Inhabited

/-- The member or constructor of the group that `c`'s clause chain ends at, if any (at most `fuel`
steps: a chain is short, `brecOn.go → brecOn → T`). -/
partial def chainRoot (group : NameSet) (c : Name) (fuel : Nat := 8) : CoreM (Option Name) := do
  if fuel == 0 then return none
  let some (_, parent) ← auxKind? c | return none
  if group.contains parent then return some parent
  chainRoot group parent (fuel - 1)

/-- Whether a strict prefix of `n` is in `roots`. -/
def hasRootPrefix (roots : NameSet) : Name → Bool
  | .anonymous => false
  | .str p _ | .num p _ => roots.contains p || hasRootPrefix roots p

/-- The members, constructors and recursors of the group of `t`. -/
def groupOf (t : Name) : CoreM (Except String GroupFacts) := do
  let env ← getEnv
  let some (.inductInfo v) := env.find? t | return .error s!"T1 {t}: recorded as a generated type but not an inductive type"
  let isPred ← (Meta.isPropFormerType v.type).run'
  let mut g : GroupFacts := { predicate := isPred }
  for m in v.all do
    let some (.inductInfo mv) := env.find? m | return .error s!"T1 {m}: in the group of {t} but not an inductive type"
    g := { g with members := g.members.push m, ctors := g.ctors ++ mv.ctors.toArray }
    let r := mkRecName m
    if env.contains r then g := { g with recursors := g.recursors.push r }
    else return .error s!"T2 {m}: no recursor {r}"
  return .ok g

/-- The safety violations of one constant (G1 for a type's constants). -/
def safety (env : Environment) (n : Name) : Array String := Id.run do
  let some ci := env.find? n | return #[s!"T4 {n}: not declared"]
  let mut out : Array String := #[]
  if ci.isUnsafe then out := out.push s!"T4 {n}: unsafe"
  if ci.isPartial then out := out.push s!"T4 {n}: partial"
  if (Compiler.getImplementedBy? env n).isSome then out := out.push s!"T4 {n}: implemented_by"
  if isExtern env n then out := out.push s!"T4 {n}: extern"
  return out

/-- The audit of the given types: violations, the groups' facts, and the profile tally. -/
def auditTypes (types : Array Name) : CoreM (Array String × Array GroupFacts × Array (Profile × Nat)) := do
  let env ← getEnv
  let recorded : NameSet := (generatedTypeExt.getState env).foldl (·.insert ·) {}
  let mut out : Array String := #[]
  let mut done : NameSet := {}
  let mut groups : Array GroupFacts := #[]
  -- The groups first, then one pass over the environment for every group's auxiliaries.
  for t in types do
    if done.contains t then continue
    match ← groupOf t with
    | .error e => out := out.push e; done := done.insert t
    | .ok g =>
      for m in g.members do
        done := done.insert m
        unless recorded.contains m do
          out := out.push s!"T1 {m}: in the mutual group of the generated type {t} but not recorded in generatedTypeExt"
      groups := groups.push g
  -- Auxiliaries: every constant whose clause chain ends at a member or constructor of a group.
  let mut groupOfName : NameMap Nat := {}
  for h : i in [:groups.size] do
    for n in groups[i].members ++ groups[i].ctors do groupOfName := groupOfName.insert n i
  let allRoots : NameSet := groupOfName.foldl (fun s n _ => s.insert n) {}
  let mut auxs : Array (Array (Name × AuxKind)) := groups.map fun _ => #[]
  for (c, _) in env.constants.toList do
    -- Cheap filter first: some prefix of `c` (read through a private name) is a member or constructor.
    unless hasRootPrefix allRoots (userName c) do continue
    if allRoots.contains c then continue
    if (env.find? c) matches some (.recInfo _) && allRoots.contains c.getPrefix then continue
    let some (k, _) ← auxKind? c | continue
    let some root ← chainRoot allRoots c | continue
    let some i := groupOfName.find? root | continue
    auxs := auxs.modify i (·.push (c, k))
  groups := (groups.zip auxs).map fun (g, a) =>
    { g with auxiliaries := a.qsort (fun x y => x.1.lt y.1) }
  -- Safety and axioms.
  let mut tally : Array (Profile × Nat) := #[(.none, 0), (.proof, 0), (.classical, 0), (.beyond, 0)]
  let mut memo : AxiomMemo := {}
  for g in groups do
    let core := g.members ++ g.ctors ++ g.recursors
    for n in core ++ g.auxiliaries.map (·.1) do
      out := out ++ safety env n
      let (rep, memo') := (axiomReport env n).run memo
      memo := memo'
      let prof := Profile.ofAxioms (rep.map (·.1))
      tally := tally.map fun (q, k) => if q == prof then (q, k + 1) else (q, k)
      -- A theorem, or anything in the group of an inductive predicate, may use the proof axioms:
      -- a predicate's indices mention proofs and instances (REPORT-E6, F-types).
      let isThm := (env.find? n) matches some (.thmInfo _)
      let ceiling : Profile := if isThm || g.predicate then .proof else .none
      unless prof.le ceiling do
        for (ax, p) in rep do
          unless (isThm || g.predicate) && proofAxioms.contains ax do
            out := out.push s!"T5 {n}: uses {ax}, outside profile {ceiling.name}: {renderPath p}"
  return (out, groups, tally)

/-- The summary line of a passing type audit. -/
def summary (types : Array Name) (groups : Array GroupFacts) (tally : Array (Profile × Nat)) : String :=
  let ctors := groups.foldl (· + ·.ctors.size) 0
  let recs := groups.foldl (· + ·.recursors.size) 0
  let auxs := groups.foldl (· + ·.auxiliaries.size) 0
  s!"type audit: {types.size} generated types in {groups.size} groups; {ctors} constructors, \
    {recs} recursors, {auxs} auxiliaries; every constant safe and total; profiles: {renderTally tally}"

/-- `#audit_types`: the type audit of every recorded generated type; an error fails the build. It
fails when nothing was recorded, so a broken record cannot pass vacuously. On success it records
the types as checked (kind `type`) for the coverage check. -/
elab "#audit_types" : command => do
  let types := generatedTypeExt.getState (← getEnv)
  if types.isEmpty then throwError "type audit: no generated types recorded"
  let (bad, groups, tally) ← liftCoreM (auditTypes types)
  for e in bad do logError e
  if bad.isEmpty then
    recordChecked .type types
    logInfo (summary types groups tally)

/-- `#audit_type_decls T …`: the type audit of named types, as if recorded (for fixtures); records
nothing. -/
elab "#audit_type_decls " ids:ident* : command => do
  let names ← ids.mapM fun id => liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let (bad, groups, tally) ← liftCoreM (auditTypes names)
  for e in bad do logError e
  if bad.isEmpty then logInfo (summary names groups tally)

end Audit.Types
