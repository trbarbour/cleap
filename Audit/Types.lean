import Audit.RegistrationCheck
import Cleap.Meta.AuditChecks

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
   `@[implemented_by]` or `@[extern]`, but for the one pair that Lean itself makes (`isTagReader`): the
   constructor index `T.ctorIdx` and the unsafe reader of the tag that the compiler runs for it;
5. **axioms** (check 3 of the audit, D29): the types, constructors, recursors and auxiliary definitions
   use no axiom (profile `none`); an auxiliary theorem at most `propext` and `Quot.sound`. In the group
   of an inductive predicate (one classification per group, step E7.4), a constant may have the proof
   profile; those that can compute data (neither a proof nor a predicate family, `proofLike`) are listed
   with their profiles in a second line, which the job pins (doc/TASK-E7.md M5).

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

/-- **One classification per group** (step E7.4, doc/TASK-E7.md M4): every member of a mutual group
has the classification (inductive predicate or not) of the first; the group's classification, or the
first member that differs. -/
def uniformClass : List (Name × Bool) → Except String Bool
  | [] => .error "T6: an empty mutual group"
  | (m₀, c₀) :: rest =>
    match rest.find? (·.2 != c₀) with
    | none => .ok c₀
    | some (m, c) =>
      let k (b : Bool) := if b then "an inductive predicate" else "a type"
      .error s!"T6 {m}: {k c}, in a mutual group whose first member {m₀} is {k c₀}; a group has one classification"

-- T4 of doc/TASK-E7.md on the check itself: a group with one member in `Prop` and one in `Type`
-- fails, naming the second; uniform groups pass with their classification.
#guard (match uniformClass [(`P, true), (`Q, false)] with | .error e => e | .ok _ => "") ==
  "T6 Q: a type, in a mutual group whose first member P is an inductive predicate; a group has one classification"
#guard (uniformClass [(`P, true), (`P', true)]).toOption == some true
#guard (uniformClass [(`T, false)]).toOption == some false

/- Why the check never fires on a group Lean accepted: the kernel requires every type of one mutual
declaration to live in the same universe, so the members' types all end in `Prop` or none does (the
lifter's emissions in `Cleap/Meta/Types.lean` and `Cleap/Meta/Connect.lean` rely on nothing more).
T4's fixture, a group with one member in `Prop` and one in `Type`, is refused before any audit: -/
/-- error: (kernel) mutually inductive types must live in the same universe -/
#guard_msgs in
run_cmd liftCoreM do
  let p : InductiveType :=
    { name := `Audit.Types.E7P, type := mkSort Level.zero,
      ctors := [{ name := `Audit.Types.E7P.mk, type := mkConst `Audit.Types.E7P }] }
  let q : InductiveType :=
    { name := `Audit.Types.E7Q, type := mkSort Level.one,
      ctors := [{ name := `Audit.Types.E7Q.mk, type := mkConst `Audit.Types.E7Q }] }
  -- The environment is restored: on a kernel error Lean may keep the names as axioms, for recovery.
  let env ← getEnv
  try addDecl (.inductDecl [] 0 [p, q] false)
  finally setEnv env

/-- The members, constructors and recursors of the group of `t`; every member classified as the
first (M4). -/
def groupOf (t : Name) : CoreM (Except String GroupFacts) := do
  let env ← getEnv
  let some (.inductInfo v) := env.find? t | return .error s!"T1 {t}: recorded as a generated type but not an inductive type"
  let mut classes : Array (Name × Bool) := #[]
  for m in v.all do
    let some (.inductInfo mv) := env.find? m | return .error s!"T1 {m}: in the group of {t} but not an inductive type"
    classes := classes.push (m, ← (Meta.isPropFormerType mv.type).run')
  let isPred ← match uniformClass classes.toList with
    | .ok b => pure b
    | .error e => return .error e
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
  if isTagReader env n then return #[]
  if Compiler.getImplementedBy? env n == some (n.str "_impl") && isTagReader env (n.str "_impl") then return #[]
  let mut out : Array String := #[]
  if ci.isUnsafe then out := out.push s!"T4 {n}: unsafe"
  if ci.isPartial then out := out.push s!"T4 {n}: partial"
  if (Compiler.getImplementedBy? env n).isSome then out := out.push s!"T4 {n}: implemented_by"
  if isExtern env n then out := out.push s!"T4 {n}: extern"
  return out

/-- **Whether a constant is a proof or a predicate family** (step E7.4, doc/TASK-E7.md M5): its type
is a proposition (a theorem, a constructor of a predicate, a recursor or `casesOn` into `Prop`), or its
applications are propositions (a predicate, `below`). Such a constant may have the proof profile in
the group of an inductive predicate; anything else there can compute data (a recursor with large
elimination, say) and has its profile pinned in the audit's output. -/
def proofLike (ty : Expr) : CoreM Bool :=
  (do return (← Meta.isProp ty) || (← Meta.isPropFormerType ty)).run'

/-- The audit of the given types: violations, the groups' facts, the profile tally, and the constants
of predicate groups that can compute data, with their profiles (M5, pinned by the caller). -/
def auditTypes (types : Array Name) :
    CoreM (Array String × Array GroupFacts × Array (Profile × Nat) × Array (Name × Profile) ×
      Array (Name × Profile)) := do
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
  let mut memo : GroundsMemo := {}
  let mut dataInPred : Array (Name × Profile) := #[]
  -- Each constant's profile under its group's first member, for the per-module pins (step I2).
  let mut byGroup : Array (Name × Profile) := #[]
  for g in groups do
    let core := g.members ++ g.ctors ++ g.recursors
    for n in core ++ g.auxiliaries.map (·.1) do
      out := out ++ safety env n
      let (grounds, memo') := (groundsOf env n).run memo
      memo := memo'
      out := out ++ grounds.undeclaredFaults "T5" n
      let prof := grounds.profile
      tally := tally.map fun (q, k) => if q == prof then (q, k + 1) else (q, k)
      byGroup := byGroup.push (g.members[0]!, prof)
      -- A theorem may use the proof axioms. So may, in the group of an inductive predicate, a proof
      -- or a predicate family: a predicate's indices mention proofs and instances (REPORT-E6 F4,
      -- M5). In a group of types in `Type`, nothing else may.
      let isThm := (env.find? n) matches some (.thmInfo _)
      let proofish ← if g.predicate then proofLike ((env.find? n).map (·.type) |>.getD default) else pure false
      -- A constant of a predicate group that can compute data: its profile is pinned (M5).
      if g.predicate && !isThm && !proofish then dataInPred := dataInPred.push (n, prof)
      let ceiling : Profile := if isThm || g.predicate then .proof else .none
      -- A path only for an axiom that is reported (step I23, Y2), so the memo of the paths starts empty.
      let allowed := if isThm || g.predicate then proofAxioms else []
      for (ax, p) in ((grounds.outside env n allowed).run {}).1 do
        out := out.push s!"T5 {n}: uses {ax}, outside profile {ceiling.name}: {renderPath p}"
  return (out, groups, tally, dataInPred.qsort (fun a b => a.1.lt b.1), byGroup)

/-- The summary line of a passing type audit. -/
def summary (env : Environment) (types : Array Name) (groups : Array GroupFacts) (tally : Array (Profile × Nat)) :
    String :=
  let ctors := groups.foldl (· + ·.ctors.size) 0
  let recs := groups.foldl (· + ·.recursors.size) 0
  let auxs := groups.foldl (· + ·.auxiliaries.size) 0
  let tags := groups.foldl (fun k g => k + (g.auxiliaries.filter fun a => isTagReader env a.1).size) 0
  let but := if tags == 0 then "" else s!" ({tags} constructor indices run by Lean's own tag reader)"
  s!"type audit: {types.size} generated types in {groups.size} groups; {ctors} constructors, \
    {recs} recursors, {auxs} auxiliaries; every constant safe and total{but}; profiles: {renderTally tally}"

/-- The pinned line of M5: the constants of predicate groups that can compute data, with their
profiles. The ones at profile `none` are counted; the others are named, so that a change of profile
moves the pin. -/
def pinnedData (groups : Array GroupFacts) (ds : Array (Name × Profile)) : String :=
  let other := ds.filter (·.2 != .none)
  let named := other.toList.map fun (n, p) => s!"{n} ({p.name})"
  s!"type audit: {(groups.filter (·.predicate)).size} groups of inductive predicates; {ds.size} of their constants can compute data, {ds.size - other.size} at profile none; others: {named}"

/-- `#audit_types`: the type audit of every recorded generated type; an error fails the build. It
fails when nothing was recorded, so a broken record cannot pass vacuously. On success it records
the types as checked (kind `type`) for the coverage check. -/
elab "#audit_types" : command => do
  let types := generatedTypeExt.getState (← getEnv)
  if types.isEmpty then throwError "type audit: no generated types recorded"
  let (bad, groups, tally, dataInPred, byGroup) ← liftCoreM (auditTypes types)
  for e in bad do logError e
  if bad.isEmpty then
    recordChecked .type types
    recordProfiles .type (byGroup.map fun (n, p) => (n, p.name))
    if cleap.audit.totals.get (← getOptions) then
      logInfo (summary (← getEnv) types groups tally)
      logInfo (pinnedData groups dataInPred)
    else
      -- Integration rule I1: verdicts only. The pinned "others: []" becomes an error.
      let other := dataInPred.filter (·.2 != .none)
      unless other.isEmpty do
        throwError "type audit: constants of inductive predicate groups that can compute data, not at profile none: {other.toList.map fun (n, p) => s!"{n} ({p.name})"}"
      logInfo m!"type audit: every generated type's constants safe and total, profiles within policy; \
        every constant of an inductive predicate group that can compute data is at profile none"

/-- `#audit_type_decls T …`: the type audit of named types, as if recorded (for fixtures); records
nothing. -/
elab "#audit_type_decls " ids:ident* : command => do
  let names ← ids.mapM fun id => liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let (bad, groups, tally, dataInPred, _) ← liftCoreM (auditTypes names)
  for e in bad do logError e
  if bad.isEmpty then
    logInfo (summary (← getEnv) names groups tally)
    logInfo (pinnedData groups dataInPred)

-- Step I17 on fixtures: Lean's own tag reader is accepted. An unsafe constant with the same name but another
-- body, or another type, is not; nor is the reader beside a constructor index that isn't the constructor's position,
-- where the program would compute something else than the logic says. The type is declared without Lean's index, so
-- that the names are free.
set_option genCtorIdx false in
/-- A type whose constructor index is forged below. -/
inductive I17Forged where
  | a
  | b (n : Nat)

run_cmd do
  let env ← getEnv
  let T := mkConst ``I17Forged
  let nat := mkConst ``Nat
  let idx := ``I17Forged ++ `ctorIdx
  let impl := idx ++ `_impl
  let define (n : Name) (ty body : Expr) (safety : DefinitionSafety) : CommandElabM Unit := liftCoreM <|
    addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := body, hints := .opaque, safety })
  let type := Expr.forallE `x T nat .default
  let onT (b : Expr) := Expr.lam `x T b .default
  let lit (n : Nat) := Expr.lit (.natVal n)
  let cases (a b : Expr) := onT <| mkAppN (mkConst ``I17Forged.casesOn [1]) #[onT nat, .bvar 0, a, .lam `n nat b .default]
  let index := cases (lit 0) (lit 1)
  let tag := mkApp2 (mkConst ``getObjTagNat [1]) T (.bvar 0)
  let answers (index ty body : Expr) : CommandElabM Bool := do
    define idx type index .safe
    define impl ty body .unsafe
    let r := isTagReader (← getEnv) impl
    let refused := !(safety (← getEnv) impl).isEmpty
    setEnv env
    if r == refused then throwError "`isTagReader` and `safety` disagree"
    return r
  unless ← answers index type (onT tag) do throwError "Lean's tag reader isn't recognised"
  if ← answers index type (onT (lit 0)) then throwError "a constant with another body is taken for the tag reader"
  if ← answers index (.forallE `x T (.forallE `y nat nat .default) .default)
      (onT (.lam `y nat (mkApp2 (mkConst ``getObjTagNat [1]) T (.bvar 1)) .default)) then
    throwError "a constant of another type is taken for the tag reader"
  for (what, forged) in [("a constant", onT (lit 0)), ("the positions exchanged", cases (lit 1) (lit 0)),
      ("one position twice", cases (lit 0) (lit 0)), ("a field", cases (lit 0) (.bvar 0))] do
    if ← answers forged type (onT tag) then throwError "the tag reader is accepted beside an index that is {what}"

-- M5 on a fixture: a predicate with large elimination (one constructor, no fields) has a recursor
-- `casesOn` and `recOn` into any sort, which can compute data; the audit counts them (and would name
-- any of them not at profile `none`).
/-- A proposition whose recursor eliminates into every sort. -/
inductive E7Large : Prop where
  | mk

/--
info: type audit: 1 generated types in 1 groups; 1 constructors, 1 recursors, 2 auxiliaries; every constant safe and total; profiles: 5 none
---
info: type audit: 1 groups of inductive predicates; 3 of their constants can compute data, 3 at profile none; others: []
-/
#guard_msgs in
run_cmd do
  -- Recorded only for the audit's run; the environment is restored, so this module records nothing.
  let env ← getEnv
  recordGeneratedTypes #[`Audit.Types.E7Large]
  elabCommand (← `(#audit_type_decls Audit.Types.E7Large))
  setEnv env

end Audit.Types

namespace Audit.Types

/-! ## Constants of public statements (step E10.5, A8 of doc/TASK-E10.md)

A generated theorem states something a user reads; the constants its statement reaches must be
library, never a test's. **`#audit_public_consts`** walks the statement of every generated theorem
(`generatedProofExt`), through the types of the constants it meets and the values of definitions
(so an alias, an `abbrev` or a `def` that unfolds to a test constant, is followed), never through a
proof, and fails on a constant in a **test namespace** (`Cleap.Tests`, `KicsLean.Tests`) when

* the constant is declared in a library module (a library constant under a test's name), or
* the statement is declared in a library module (a library statement borrowing a test constant).

A test query that calls another test module's function states something about tests, not about the
library, and is not flagged (Fable's ruling on A8; the first version flagged 58 such constants).
Toolchain constants are not walked. The walk is memoised per constant.

**No allowance** (step E11.3, doc/TASK-E11.md D5): step E10 kept a named allowance for `num` and
`add`, library constants still under test names; step E11 moved both into the library and removed the
allowance with them, so nothing can hide a finding. The exception list of rule R9 stays empty too. -/

/-- A test namespace: `Cleap.Tests.…` or `KicsLean.Tests.…`. -/
def inTestNamespace (n : Name) : Bool :=
  (`Cleap.Tests).isPrefixOf n || (`KicsLean.Tests).isPrefixOf n

/-- Whether the walk unfolds `n`: declared in this project (or in this module). -/
def projectConst (env : Environment) (n : Name) : Bool :=
  match Cleap.Meta.moduleOf? env n with
  | some m => m.getRoot == `Cleap || m.getRoot == `KicsLean || m.getRoot == `Audit
  | none => true

/-- The test-namespace constants `c` reaches (memoised in `memo`): itself if it is one, and those
reached through its type and, for a definition, its value. -/
partial def testReach (memo : IO.Ref (NameMap NameSet)) (c : Name) : CoreM NameSet := do
  if let some s := (← memo.get).find? c then return s
  -- Cut cycles (a definition's value naming itself through its auxiliaries).
  memo.modify (·.insert c {})
  let env ← getEnv
  let mut out : NameSet := if inTestNamespace c then ({} : NameSet).insert c else {}
  if projectConst env c then
    if let some ci := env.find? c then
      let used := match ci with
        | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
        | ci => ci.type.getUsedConstants
      for d in used do
        if d != c then
          for t in (← testReach memo d).toList do out := out.insert t
  memo.modify (·.insert c out)
  return out

/-- Every flagged pair: `(theorem, constant, the constant's module)`, sorted. -/
def publicConstFindings (asLibrary : List Name := []) : CoreM (Array (Name × Name × Name)) := do
  let env ← getEnv
  let memo ← IO.mkRef ({} : NameMap NameSet)
  let lib := asLibrary.foldl (·.insert ·) (Cleap.Meta.Inventory.librarySetOf env)
  let mut out : Array (Name × Name × Name) := #[]
  for t in generatedProofExt.getState env do
    let some (.thmInfo ci) := env.find? t | continue
    let home := (Cleap.Meta.moduleOf? env t).getD env.mainModule
    let mut reach : NameSet := {}
    for d in ci.type.getUsedConstants do
      for x in (← testReach memo d).toList do reach := reach.insert x
    for x in reach.toList do
      let m := (Cleap.Meta.moduleOf? env x).getD env.mainModule
      if lib.contains m || lib.contains home then out := out.push (t, x, m)
  return out.qsort fun a b => a.1.lt b.1 || (a.1 == b.1 && a.2.1.lt b.2.1)

/-- `#audit_public_consts`: fails, naming each, on a generated statement that reaches a flagged
constant (A8; no allowance since step E11.3). `#audit_public_consts as library M …` also treats the
modules `M` as library: for a negative fixture (tests T6 of E10, T4 of E11), whose own module is not
library. -/
syntax (name := auditPublicConsts) "#audit_public_consts" (&" as" &" library" (ppSpace ident)+)? : command

@[command_elab auditPublicConsts] def elabAuditPublicConsts : CommandElab := fun stx => do
  let asLib := if stx[1].isNone then [] else (stx[1][2].getArgs.map (·.getId)).toList
  let n := (generatedProofExt.getState (← getEnv)).size
  let bad ← liftCoreM (publicConstFindings asLib)
  unless bad.isEmpty do
    let consts := (bad.map (·.2.1)).toList.eraseDups
    throwError m!"public constants: {bad.size} generated statement(s) reach {consts.length} constant(s) in a test namespace (A8 of doc/TASK-E10.md): {consts}\n{"\n".intercalate (bad.toList.take 20 |>.map fun (t, x, m) => s!"  {t}: {x} (from {m})")}"
  -- Integration rule I1: a job over the whole tree pins the verdict, not the totals.
  if cleap.audit.totals.get (← getOptions) then
    logInfo m!"public constants: {n} generated statements walked; none reaches a constant in a test namespace"
  else
    logInfo m!"public constants: every generated statement walked; none reaches a constant in a test namespace"

end Audit.Types
