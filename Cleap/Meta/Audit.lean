import Cleap.Meta.Ext
library_module generator

/-!
# Cleap.Meta.Audit: what generators call of the audit (D29, TASK-A1; split in step I9)

**Two modules since step I9** (doc/TASK-I9.md L6). This one holds what a generator calls at
elaboration: the profiles, check 3's axiom walk and its memo, check 2's computational walk
(`compAxioms`, which `Cleap.Meta.Lift` calls on a precondition's `Decidable` instance, and `runComp`,
which `Cleap.Meta.Capability` calls to print a profile; L6 leaves a check a generator calls where it
is), and the audit's state. The structural checks, the rest of check 2, their memos and scope keys,
the commands, sampling and the equality checks are in `Cleap.Meta.AuditChecks`, which only the audit's
jobs and tests import, so a change to a check rebuilds no generator client. No module re-exports both
(L8).

Metaprogram module (exempt from the text check by name, see `scripts/check-forbidden.sh`).

The audit of every declaration a generator recorded (`generatedExt`: lifted definitions;
`generatedProofExt`: generated theorems and *bundles*, definitions that pack a generated theorem)
has three checks, which replace the single walk of steps 3y and 3i (TASK-A1, V1):

1. **Structural** (G2 of TASK-3x): no generated declaration reachable from it uses
   `WellFounded.fix`, `WellFounded.fixF` or `Lean.Order.fix`, so its recursion is structural
   (L3, D3). The walk has no boundary, but it follows generated code only: declarations a
   generator recorded, Lean's auxiliaries of them, and the library modules of the inventory
   (`inGeneratedScope`, step E4).
   So the recursion form of a function called rigidly, such as `Nat.gcd` or a user's own
   well-founded function, is not the generated code's (TASK-A1, F2).
2. **Computation** (L13, first sentence; G3 of TASK-3x): a generated *definition* depends on
   no axiom at all, in any position, up to the callees of its tier 2 calls. Each axiom found
   is classified (TASK-A1, F4): *computational* if the compiled code needs it (proofs and types
   are erased, so it fails the executable requirement), *logical* if only proofs and types do.
   For a bundle, which packs theorems, only computational axioms are violations; its logical
   ones are judged by check 3. This is the only walk with a boundary: it does not enter `f`
   where `f` is the function argument of a tier 2 combinator (`KicsLean.rigid1/2/3`,
   `rigidDec`, `rigidDec2`, or the plain value of `KicsLean.embed`) *in the term being walked*,
   and `f` is registered as a rigid callee. The boundary is read off the audited term itself,
   so no registration elsewhere and no import order can change a verdict (V2).
3. **Dependencies** (L13 target, L20): a transitive walk over every constant, with no
   boundary. Rigid callees, helpers, instances and proof bundles are all traversed. Each axiom
   found is reported with a dependency path. The *profile* of a declaration is computed from
   its axioms (V3): `none`, `proof` (at most `propext` and `Quot.sound`), `classical` (also
   `Classical.choice`), or `beyond` (anything else, such as `sorryAx`). A generated definition
   may have profile `proof` at most; a generated theorem or bundle may have `classical` at
   most here, and the exception list (`Audit/Exceptions.lean`, enforced by `lake exe audit`,
   rule R9) decides which declarations may need `Classical.choice`.

G1 still holds for every recorded declaration: not `unsafe`, not partial, not
`@[implemented_by]`, not `@[extern]`; a definition (or, for `generatedProofExt`, a theorem).

The functions here are shared with the `audit` executable (`Audit/Main.lean`), which runs check
3 over every theorem of the package against the exception list.
-/

open Lean Elab Command Meta

namespace Cleap.Meta

/-! ## Common definitions -/

/-- Whether `n` was declared by this package (a `Cleap` module or the current one). -/
def inPackage (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx => match env.header.moduleNames[idx.toNat]? with
    | some m => (`Cleap).isPrefixOf m
    | none => false

/-- Whether a generator registered `n` as a function it calls rigidly (tier 2, TASK-3i I7).
Registration alone never stops a walk: see `rigidCallee?`. -/
def isRigidCallee (env : Environment) (n : Name) : Bool := (findIn rigidCalleeExt env n).isSome

/-! ## Profiles (TASK-A1, V3) -/

/-- The axioms of L13's target profile for proofs. -/
def proofAxioms : List Name := [``propext, ``Quot.sound]

/-- The axioms any generated theorem or bundle may use, `Classical.choice` only on the
exception list (TASK-3i J7, TASK-A1 V3). -/
def permittedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- The permitted assumption profiles, from strictest to weakest (TASK-A1, V3), and `beyond`
for anything outside them. A profile is always computed from the axioms, never declared. -/
inductive Profile where
  /-- No axioms: generated computation. -/
  | none
  /-- At most `propext` and `Quot.sound`: L13's target for proofs. -/
  | proof
  /-- Also `Classical.choice`: allowed only for a declaration on the exception list. -/
  | classical
  /-- An axiom outside the three permitted ones. -/
  | beyond
  deriving BEq, Repr, Inhabited

/-- Strictness order: `p.le q` when every declaration of profile `p` is allowed at `q`. -/
def Profile.rank : Profile → Nat
  | .none => 0
  | .proof => 1
  | .classical => 2
  | .beyond => 3

def Profile.le (p q : Profile) : Bool := p.rank ≤ q.rank

def Profile.name : Profile → String
  | .none => "none"
  | .proof => "propext + Quot.sound"
  | .classical => "propext + Quot.sound + Classical.choice"
  | .beyond => "beyond the permitted axioms"

/-- The least profile that allows the axioms `axs`. -/
def Profile.ofAxioms (axs : Array Name) : Profile :=
  if axs.isEmpty then .none
  else if axs.all proofAxioms.contains then .proof
  else if axs.all permittedAxioms.contains then .classical
  else .beyond

theorem Profile.ofAxioms_empty : Profile.ofAxioms #[] = .none := rfl

/-! ## Check 3: the transitive dependency walk

`axiomsOf` is memoised over the whole environment, so that running it over thousands of
theorems shares the walk through Lean core. The dependency graph has cycles: an inductive type
and its constructors mention each other (the typing predicates of step N2d), and so do mutual
groups. A constant met again while it is still being walked contributes nothing to that walk,
which is sound only for the walk's own root: everything reachable from the root is walked
under it. So a result is cached only when the walk read no constant still in progress other
than itself (rule R8 of doc/TASK-B1.md); any other result is returned to its caller but
recomputed when met again. Before step B1 every result was cached, and a constructor walked
inside its type's walk could be cached with fewer axioms than a fresh walk finds
(`Cleap/Tests/AuditCycle.lean`). -/

/-- Memo of the axioms each constant depends on (sorted by name, without duplicates), and the
constants whose walk is in progress. -/
structure AxiomMemo where
  done : Std.HashMap Name (Array Name) := {}
  active : NameSet := {}
  deriving Inhabited

/-- WellTypedValuation union without duplicates. -/
def unionNames (a b : Array Name) : Array Name :=
  (b.foldl (fun acc n => if acc.contains n then acc else acc.push n) a).qsort Name.lt

/-- **The marked-constants walk**, shared by checks 1, 2 and 3: from `n`, the constants reached
through `step` that `step` marks, sorted by name, and the constants still in progress that the walk
read (the result is cached only when there are none, rule R8). `step c` gives the constants the walk
follows from `c` and whether `c` is marked, or `none` for a name that is not declared. Check 3 and
check 2 mark the axioms and follow every used constant (`axiomsWalkBy`); check 1 marks a direct use
of well-founded recursion and follows only constants in its scope (`structuralViolationsM`). Each
caller keeps its own `AxiomMemo`, whose `active` set is empty between roots. The result is a fact
about `n` and `step` alone, which is why one memo serves every root of a run. -/
partial def marksWalk {m : Type → Type} [Monad m] (step : Name → m (Option (Array Name × Bool)))
    (n : Name) : StateT AxiomMemo m (Array Name × NameSet) := do
  if let some axs := (← get).done[n]? then return (axs, {})
  -- Met again during its own walk: nothing here, and the caller's result is not final.
  if (← get).active.contains n then return (#[], NameSet.empty.insert n)
  let some (cs, marked) ← (step n : m _) | return (#[], {})
  modify fun s => { s with active := s.active.insert n }
  let mut axs : Array Name := if marked then #[n] else #[]
  let mut opens : NameSet := {}
  for c in cs do
    let (a, o) ← marksWalk step c
    axs := unionNames axs a
    opens := o.foldl (·.insert ·) opens
  opens := opens.erase n
  modify fun s => { s with active := s.active.erase n }
  if opens.isEmpty then modify fun s => { s with done := s.done.insert n axs }
  return (axs, opens)

/-- The walk of `axiomsOf`: the axioms found, and the constants still in progress that the walk
read (so the axioms may be fewer than a fresh walk's; the result is cached only when none). -/
def axiomsWalkBy (env : Environment) (used : ConstantInfo → NameSet) (n : Name) :
    StateM AxiomMemo (Array Name × NameSet) :=
  marksWalk (m := Id) (fun c => (env.find? c).map fun ci =>
    ((used ci).toList.toArray, ci matches .axiomInfo _)) n

/-- The walk of `axiomsOf`, through every constant a constant uses. -/
def axiomsWalk (env : Environment) (n : Name) : StateM AxiomMemo (Array Name × NameSet) :=
  axiomsWalkBy env (·.getUsedConstantsAsSet) n

/-- The axioms `n` depends on transitively, through every constant (check 3). Called with no
walk in progress, the result is final and equals a fresh walk's (Q1 of doc/TASK-B1.md). -/
def axiomsOf (env : Environment) (n : Name) : StateM AxiomMemo (Array Name) :=
  return (← axiomsWalk env n).1

/-- A depth-first search for a dependency path from `n` to `ax`, trying used constants in name
order and only those that depend on `ax`. `visited` holds every constant already tried, on any
branch, so each is entered at most once; a branch that cannot reach `ax` without a visited
constant is abandoned and the next one tried. -/
partial def pathSearch (env : Environment) (n ax : Name) :
    StateT NameSet (StateM AxiomMemo) (Option (List Name)) := do
  if n == ax then return some [ax]
  let some ci := env.find? n | return none
  modify (·.insert n)
  let used := ci.getUsedConstantsAsSet.toList.toArray.qsort Name.lt
  for c in used do
    if (← get).contains c then continue
    unless (← (axiomsOf env c : StateM AxiomMemo _)).contains ax do continue
    if let some p ← pathSearch env c ax then return some (n :: p)
  return none

/-- A dependency path from `n` to the axiom `ax`, both included: the first in the depth-first
order of `pathSearch`. An inductive type and its constructors mention each other (the typing
predicates of step N2d), so a branch may lead back into the path; the search backtracks there
(Codex on PR 98). `[n]` if no path is found, which `axiomsOf` rules out for its own axioms. -/
def pathTo (env : Environment) (n ax : Name) : StateM AxiomMemo (List Name) := do
  return (← (pathSearch env n ax).run' {}).getD [n]

/-- The axioms of `n`, each with a dependency path (check 3). -/
def axiomReport (env : Environment) (n : Name) :
    StateM AxiomMemo (Array (Name × List Name)) := do
  let axs ← axiomsOf env n
  axs.mapM fun ax => return (ax, ← pathTo env n ax)

/-- Renders a dependency path. -/
def renderPath (p : List Name) : String := " → ".intercalate (p.map toString)

/-- The roots through which `n` needs `Classical.choice`: each declaration `r` of the package
(`pkg r`), reached from `n` through declarations of the package, that directly uses a constant
`e` outside the package which needs `Classical.choice`; reported as `(r, e)`. Internal
auxiliaries (`foo._proof_1`) are reported as the declaration they belong to. -/
partial def classicalRoots (env : Environment) (pkg : Name → Bool) (n : Name) :
    StateM AxiomMemo (Array (Name × Name)) := do
  let mut seen : NameSet := {}
  let mut todo := [n]
  let mut out : Array (Name × Name) := #[]
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    let some ci := env.find? m | continue
    for c in ci.getUsedConstantsAsSet.toList.toArray.qsort Name.lt do
      unless (← axiomsOf env c).contains ``Classical.choice do continue
      if pkg c then
        unless seen.contains c do todo := c :: todo
      else
        let r := ownerOf m
        unless out.contains (r, c) do out := out.push (r, c)
  return out.qsort fun a b => a.1.lt b.1 || (a.1 == b.1 && a.2.lt b.2)
where
  /-- `foo._proof_1` ↦ `foo`: drop trailing internal components. -/
  ownerOf : Name → Name
    | n@(.str p s) => if s.startsWith "_" && !p.isAnonymous then ownerOf p else n
    | n@(.num p _) => if p.isAnonymous then n else ownerOf p
    | n => n

/-! ## Check 2: axioms in computational positions -/

/-- The tier 2 combinators, each with the explicit binder whose argument is the rigidly
called function (or, for `embed`, the plain value of a call with no value arguments). -/
def rigidCombinators : List (Name × Option Name) :=
  [(`KicsLean.rigid1, some `f), (`KicsLean.rigid2, some `f), (`KicsLean.rigid3, some `f),
   (`KicsLean.rigidDec, some `f), (`KicsLean.rigidDec2, some `f),
   (`KicsLean.rigidCond2a, some `f), (`KicsLean.rigidCond2b, some `f), (`KicsLean.Embed.embed, none)]

/-- The position of the binder named `binder` in the type of `fn`, or of its last binder when
`binder` is `none` (the value argument of `embed`, whose binder is anonymous). -/
def binderIndex (env : Environment) (fn : Name) (binder : Option Name) : Option Nat := do
  let ci ← env.find? fn
  let names := ci.type.getForallBinderNames
  match binder with
  | some b => names.idxOf? b
  | none => if names.isEmpty then none else some (names.length - 1)

/-- If `f args` is a tier 2 call whose callee is a registered rigid callee, the callee and the
argument position that holds it (check 2's only boundary, V2). For `embed`, its value
argument is the callee only when its head is a registered rigid callee. -/
def rigidCallee? (env : Environment) (f : Expr) (args : Array Expr) : Option (Name × Nat) := do
  let fn ← f.constName?
  let (_, binder) ← rigidCombinators.find? (·.1 == fn)
  let i ← binderIndex env fn binder
  let a ← args[i]?
  let c ← a.getAppFn.constName?
  if isRigidCallee env c then some (c, i) else none

/-- What check 2 found below a constant: axioms reached computationally, each with its path
from that constant, and the rigid callees at which the walk stopped. -/
structure CompResult where
  axioms : Array (Name × List Name) := #[]
  rigid : Array Name := #[]
  deriving Inhabited

/-- Memo of check 2 per constant. A constant's result depends only on its own value and on
the results of the constants it uses computationally, since the boundary is read off each
term (V2); so one memo serves every audited declaration. -/
abbrev CompMemo := Std.HashMap Name CompResult

/-- Whether `e` is erased by the compiler: a proof, a type, or a type former. -/
def isErased (e : Expr) : MetaM Bool := do
  try
    if ← isProof e then return true
    if ← isType e then return true
    let t ← whnfD (← inferType e)
    -- A type former such as `fun α => List α`.
    return (← forallTelescopeReducing t fun _ b => return b.isSort)
  catch _ => return false

mutual
/-- The constants `e` uses in computational positions, and the rigid callees it calls. -/
partial def compConsts (e : Expr) : StateRefT (NameSet × NameSet) MetaM Unit := do
  if ← isErased e then return
  match e with
  | .mdata _ b => compConsts b
  | .proj _ _ b => compConsts b
  | .lam .. => lambdaTelescope e fun _ b => compConsts b
  | .letE n t v b _ =>
    compConsts v
    withLetDecl n t v fun x => compConsts (b.instantiate1 x)
  | .const c _ => modify fun (cs, rs) => (cs.insert c, rs)
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let skip := rigidCallee? (← getEnv) f args
    if let some (c, _) := skip then modify fun (cs, rs) => (cs, rs.insert c)
    match f with
    | .const c _ => modify fun (cs, rs) => (cs.insert c, rs)
    | _ => compConsts f
    for h : i in [:args.size] do
      unless skip.any (·.2 == i) do compConsts args[i]
  | _ => return
end

/-- Check 2 below the constant `n`: walks the value of every definition reached through
computational positions. Theorems are never computational. -/
partial def compAxioms (n : Name) : StateRefT CompMemo MetaM CompResult := do
  if let some r := (← get)[n]? then return r
  modify (·.insert n {})
  let env ← getEnv
  let some ci := env.find? n | return {}
  let value? : Option Expr := match ci with
    | .defnInfo d => some d.value
    | .opaqueInfo d => some d.value
    | _ => none
  let mut res : CompResult := {}
  if ci matches .axiomInfo _ then res := { res with axioms := #[(n, [n])] }
  if let some v := value? then
    let ((), (cs, rs)) ← (compConsts v).run ({}, {})
    res := { res with rigid := rs.toList.toArray.qsort Name.lt }
    for c in cs.toList.toArray.qsort Name.lt do
      if c == n then continue
      let r ← compAxioms c
      for (ax, p) in r.axioms do
        unless res.axioms.any (·.1 == ax) do res := { res with axioms := res.axioms.push (ax, n :: p) }
  modify (·.insert n res)
  return res

/-! ## The three checks on one declaration -/

/-- Per constant: its used constants (in `getUsedConstantsAsSet` order) and whether one of them is
in `nonStructural`; `none` for a name that is not declared. -/
abbrev StructMemo := Std.HashMap Name (Option (Array Name × Bool))

/-- The state shared by the audit of many declarations. -/
structure AuditState where
  axioms : AxiomMemo := {}
  /-- Check 2's memo (`check2Set`): the same walk as check 3's, through `check2Used`. -/
  check2 : AxiomMemo := {}
  comp : CompMemo := {}
  /-- Check 1's memo: per constant, the constants it uses and whether one of them is in
  `nonStructural`. Both are facts about the constant alone, not about the scope, so one memo
  serves every root and every scope (`structuralViolationsM`). -/
  structural : StructMemo := {}

abbrev AuditM := StateRefT AuditState MetaM

def runAxioms {α : Type} (x : StateM AxiomMemo α) : AuditM α := do
  let (a, m) := x.run (← get).axioms
  modify fun s => { s with axioms := m }
  return a

def runComp (n : Name) : AuditM CompResult := do
  let (r, m) ← (compAxioms n).run (← get).comp
  modify fun s => { s with comp := m }
  return r

def runAudit {α : Type} (x : AuditM α) : CommandElabM α :=
  liftTermElabM (x.run' {})

end Cleap.Meta
