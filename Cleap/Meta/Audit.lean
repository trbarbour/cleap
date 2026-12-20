import Cleap.Meta.Ext
import Cleap.Meta.Inventory

/-!
# Cleap.Meta.Audit: the audit in three parts (D29, TASK-A1)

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

/-- Whether `#audit_generated` and `#audit_types` print their totals (integration rule I1,
doc/CHECKS.md "Integration rules"). A job over the whole tree (`Cleap/Bridge/AuditAll.lean`) sets it
to `false`: a total over every module is a fact no branch owns, so pinning it made every merge of
`main` re-pin by hand. The verdicts are unchanged (a violation is an error either way), and
`lake exe coverage` prints the totals. A job over a fixed set of modules keeps its pinned totals. -/
register_option cleap.audit.totals : Bool := {
  defValue := true
  descr := "print the totals of #audit_generated and #audit_types (false: verdict only)"
}

/-! ## Common definitions -/

/-- Constants that mark non-structural recursion. -/
def nonStructural : List Name := [``WellFounded.fix, ``WellFounded.fixF, `Lean.Order.fix]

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

/-- The constants `e` uses, except the callee of each tier 2 call in it (check 2's boundary,
read off the term, V2). Shared subterms are visited once. -/
partial def usedOutsideRigid (env : Environment) (e : Expr) : NameSet :=
  (go e).run ({}, {}) |>.2.1
where
  go (e : Expr) : StateM (NameSet × Std.HashSet Expr) Unit := do
    if (← get).2.contains e then return
    modify fun (cs, seen) => (cs, seen.insert e)
    match e with
    | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      let skip := rigidCallee? env f args
      go f
      for h : i in [:args.size] do
        unless skip.any (·.2 == i) do go args[i]
    | .const c _ => modify fun (cs, seen) => (cs.insert c, seen)
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return

/-- The constants check 2 follows from `ci`: all it uses, except where a tier 2 call's callee is
skipped. Only terms that mention a tier 2 combinator need the traversal. -/
def check2Used (env : Environment) (ci : ConstantInfo) : NameSet :=
  let all := ci.getUsedConstantsAsSet
  if rigidCombinators.any (all.contains ·.1) then
    let fromType := usedOutsideRigid env ci.type
    match ci.value? (allowOpaque := true) with
    | some v => (usedOutsideRigid env v).toList.foldl (·.insert ·) fromType
    | none => fromType
  else all

/-- Check 2's walk from `n`: every axiom reached through any position, up to the tier 2
callees of the terms walked, each with a path. -/
def check2Axioms (env : Environment) (n : Name) : Array (Name × List Name) := Id.run do
  let mut parent : NameMap Name := {}
  let mut seen : NameSet := ({} : NameSet).insert n
  let mut queue : Array Name := #[n]
  let mut next := 0
  let mut found : Array Name := #[]
  while h : next < queue.size do
    let m := queue[next]
    next := next + 1
    let some mi := env.find? m | continue
    if mi matches .axiomInfo _ then found := found.push m
    for c in (check2Used env mi).toList.toArray.qsort Name.lt do
      unless seen.contains c do
        seen := seen.insert c
        parent := parent.insert c m
        queue := queue.push c
  let path (a : Name) : List Name := Id.run do
    let mut p := [a]
    let mut cur := a
    for _ in [:parent.size + 1] do
      match parent.find? cur with
      | some q => p := q :: p; cur := q
      | none => break
    return p
  return (found.qsort Name.lt).map fun a => (a, path a)

/-- Check 2's axioms of `n`, sorted by name: those of `check2Axioms`, without paths, through a
memo shared by every declaration audited, by the cycle rule of check 3's walk (R8):
`check2Used` reads only the constant, never the root, so a constant's set is a fact about the
constant alone. Before 20 December `check2Axioms` walked each definition's whole closure afresh,
about a third of `Cleap.Bridge.AuditAll`'s budget; the paths are now computed only for a message
(`#audit_check2_equal` compares the two). -/
def check2Set (env : Environment) (n : Name) : StateM AxiomMemo (Array Name) :=
  return (← axiomsWalkBy env (check2Used env) n).1

/-- Whether check 1 follows `c`: generated code and the library, never user code. That is a
declaration a generator recorded (or one being audited), one of Lean's auxiliaries of such a
declaration (named below it: `f.L.match_1`, `f.L._sunfold`, `T.L.brecOn`), or a declaration of a
**library module of the inventory** (`Cleap.Meta.Inventory.librarySet`: runtime, source, generator,
reusable bridge). Step E4 (H9, H10) replaced the rule "a module under `Cleap` outside `Cleap.Tests`",
which followed the bridge's examples and stopped at the runtime: an example's hand lemma is user code,
and the runtime is verified code that generated code runs on (REPORT-E4 gives the two differences).
The scope comes from the generator's record of its own output and the inventory, so registering a
rigid call anywhere, or importing a module, cannot change it (V2). -/
def inGeneratedScope (env : Environment) (generated : NameSet) (c : Name) (lib : NameSet := Cleap.Meta.Inventory.librarySet) : Bool :=
  owned c || libraryModule
where
  owned : Name → Bool
    | .anonymous => false
    | n@(.str p _) => generated.contains n || owned p
    | n@(.num p _) => generated.contains n || owned p
  libraryModule : Bool :=
    match env.getModuleIdxFor? c with
    | none => false
    | some idx => match env.header.moduleNames[idx.toNat]? with
      | some m => lib.contains m
      | none => false

/-- Check 1: the generated declarations reachable from `n` that use well-founded recursion
(V1). The walk follows generated code only (`inGeneratedScope`), so a user function called
rigidly, such as one by well-founded recursion, is not part of it; check 3 still reports that
function's axioms. -/
def structuralViolations (env : Environment) (generated : NameSet) (n : Name) : Array Name := Id.run do
  let lib := Cleap.Meta.Inventory.librarySet
  let mut seen : NameSet := {}
  let mut todo := [n]
  let mut bad : Array Name := #[]
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    let some mi := env.find? m | continue
    for c in mi.getUsedConstantsAsSet.toList do
      if nonStructural.contains c && !bad.contains m then bad := bad.push m
      if inGeneratedScope env generated c lib && !seen.contains c then todo := c :: todo
  return bad.qsort Name.lt

/-- The used constants of `m` and whether one of them is in `nonStructural`, from the memo. -/
def structUsed (env : Environment) (m : Name) : StateM StructMemo (Option (Array Name × Bool)) := do
  if let some r := (← get)[m]? then return r
  let r := (env.find? m).map fun mi =>
    let cs := mi.getUsedConstantsAsSet.toList.toArray
    (cs, cs.any nonStructural.contains)
  modify (·.insert m r)
  return r

/-- A hash of a set of names, independent of insertion order (the names sorted first). -/
def namesHash (s : NameSet) : UInt64 :=
  (s.toList.toArray.qsort Name.lt).foldl (fun h n => mixHash h (hash n)) 7

/-- **The key of a scope** (step E6, doc/TASK-E6.md Q4): the hash of the generated names and of the
library modules of the inventory that check 1's scope test reads. A result relative to a scope is
stored under this key and is not read under another key. The key is a 64-bit hash, so two different
scopes could share one; it guards against reuse by mistake, and doesn't by itself keep scopes apart
(step E7.6, doc/TASK-E7.md M7). What does is that every run allocates a fresh `ScopeMemo` for its one
scope (`auditNames`, `structMismatches`). -/
def scopeKey (generated lib : NameSet) : UInt64 :=
  mixHash (namesHash generated) (namesHash lib)

/-- Check 1's scope test, memoised for one scope: `inGeneratedScope env generated c lib` per constant
`c`, under the scope's key (Q4). A fact about a constant alone (`StructMemo`, its used constants) is
cached across roots and scopes. A result relative to a scope is valid for one environment, one
generated set and one library inventory (step E7.6, doc/TASK-E7.md M7): each audit run allocates a
fresh memo for its fixed scope and drops it at the end, and that, not the key, is why results are not
shared between scopes. Nothing is shared across runs. The key (a hash) only resets a memo handed a
different scope by mistake; a hash collision would defeat that reset, so it is not relied on. -/
structure ScopeMemo where
  /-- The key of the scope the results belong to (`scopeKey`). -/
  key : UInt64 := 0
  /-- Constant ↦ whether it is in that scope. -/
  results : Std.HashMap Name Bool := {}
  /-- Check 1's walk memo (`structuralViolationsM`): constant ↦ the violations reachable from it
  through constants in that scope. Its own memo, never check 2's or check 3's: it follows other
  constants and marks other ones. -/
  violations : AxiomMemo := {}
  deriving Inhabited

/-- The memo for the scope `key`: the same memo when its key is `key`, otherwise an empty one. -/
def ScopeMemo.forScope (m : ScopeMemo) (key : UInt64) : ScopeMemo :=
  if m.key == key then m else { key }

/-- A stored result, read only under the key it was stored with. -/
def ScopeMemo.find? (m : ScopeMemo) (key : UInt64) (c : Name) : Option Bool :=
  if m.key == key then m.results[c]? else none

/-- Stores a result under `key`, dropping every result of another scope first. -/
def ScopeMemo.insert (m : ScopeMemo) (key : UInt64) (c : Name) (b : Bool) : ScopeMemo :=
  let m := m.forScope key
  { m with results := m.results.insert c b }

-- T4 of doc/TASK-E6.md, on the memo itself: a result stored under one scope is not read under
-- another, and storing under a new scope drops the old results.
#guard (({} : ScopeMemo).insert 1 `c true).find? 1 `c == some true
#guard (({} : ScopeMemo).insert 1 `c true).find? 2 `c == none
#guard ((({} : ScopeMemo).insert 1 `c true).insert 2 `d false).find? 1 `c == none
#guard ((({} : ScopeMemo).insert 1 `c true).forScope 2).results.isEmpty
#guard scopeKey ((({} : NameSet).insert `a).insert `b) {} == scopeKey ((({} : NameSet).insert `b).insert `a) {}
#guard scopeKey (({} : NameSet).insert `a) {} != scopeKey (({} : NameSet).insert `b) {}

/-- `structuralViolations` with each constant's used constants read once per audit run, and the
scope test computed once per constant for the run's fixed scope, not once per root that reaches
it. The walk and its result are those of `structuralViolations` (the reference, kept for
`#audit_struct_equal`). Without these memos check 1 took about 97% of `Cleap.Bridge.AuditAll`'s
time (989 s in CI): every generated proof walks into library lemmas, and each visit re-read a
large proof term and tested the scope of every constant it uses. Until 20 December each root still
walked its whole closure in scope afresh, 83% of the audit's heartbeats (879,384k of about
1,061,000k); now the violations reachable from each constant are memoised too, through the walk of
check 3 (`marksWalk`, rule R8), for the run's one scope (`ScopeMemo.violations`). `key` must be
`scopeKey generated lib`, and the caller's scope memo must be fresh for this scope (M7 of
doc/TASK-E7.md); the memo is also reset when its key differs (Q4). -/
def structuralViolationsM (env : Environment) (generated : NameSet) (n : Name)
    (lib : NameSet := Cleap.Meta.Inventory.librarySet) (key : UInt64 := scopeKey generated lib) :
    StateM (StructMemo × ScopeMemo) (Array Name) := do
  modify fun (sm, sc) => (sm, sc.forScope key)
  -- The walk follows `m`'s used constants in its scope and marks `m` if it uses well-founded
  -- recursion directly; the root itself is walked whatever its scope, as in the reference.
  let step (m : Name) : StateM (StructMemo × ScopeMemo) (Option (Array Name × Bool)) := do
    let (sm, sc) ← get
    let (some (cs, direct), sm) := (structUsed env m).run sm | set (sm, sc); return none
    set (sm, sc)
    let mut follow : Array Name := #[]
    for c in cs do
      let inScope ← match (← get).2.find? key c with
        | some b => pure b
        | none => do
          let b := inGeneratedScope env generated c lib
          modify fun (sm, sc) => (sm, sc.insert key c b)
          pure b
      if inScope then follow := follow.push c
    return some (follow, direct)
  let ((bad, _), memo) ← (marksWalk step n).run (← get).2.violations
  -- R8 leaves nothing in progress once the root's walk returns (Fable, 20 December).
  assert! memo.active.isEmpty
  modify fun (sm, sc) => (sm, { sc with violations := memo })
  return bad

/-- The violations of one recorded declaration, and its profile. `proof` selects the rules of
`generatedProofExt` (a theorem is allowed, and profile `classical` at most). -/
def auditDecl (n : Name) (proof : Bool := false) (generated : NameSet := {})
    (lib : NameSet := Cleap.Meta.Inventory.librarySet) (key : UInt64 := scopeKey generated lib) :
    StateT ScopeMemo AuditM (List String × Profile) := do
  let env ← getEnv
  let some ci := env.find? n | return ([s!"{n}: not declared"], .beyond)
  let mut out : Array String := #[]
  -- G1.
  if proof then
    unless ci matches .defnInfo _ | .thmInfo _ do out := out.push s!"G1 {n}: not a definition or theorem"
  else
    unless ci matches .defnInfo _ do out := out.push s!"G1 {n}: not a definition"
  if ci.isUnsafe then out := out.push s!"G1 {n}: unsafe"
  if ci.isPartial then out := out.push s!"G1 {n}: partial"
  if (Compiler.getImplementedBy? env n).isSome then out := out.push s!"G1 {n}: implemented_by"
  if isExtern env n then out := out.push s!"G1 {n}: extern"
  -- Check 1.
  -- Check 1. The scope memo is `auditNames`'s, for its fixed `generated`, which holds `n`; for a
  -- root outside it the scope differs, and the reference walk runs instead.
  let bad ← if generated.contains n then do
      let ((r, (sm, sc)) : Array Name × _) :=
        (structuralViolationsM env generated n lib key).run ((← getThe AuditState).structural, ← get)
      modifyThe AuditState fun st => { st with structural := sm }
      set sc
      pure r
    else pure (structuralViolations env (generated.insert n) n)
  unless bad.isEmpty do out := out.push s!"structural {n}: well-founded recursion in {bad.toList}"
  -- Check 2, for definitions (generated or bundles): no axiom at all, up to tier 2 callees.
  -- Each axiom found is classified: computational if the compiled code needs it (it fails the
  -- executable requirement), logical if only proofs and types do (TASK-A1, F4).
  -- A bundle (a definition in `generatedProofExt`) packs theorems, so only the executable
  -- requirement applies to it; its logical axioms are judged by check 3.
  if ci matches .defnInfo _ then
    let st ← getThe AuditState
    let (found, m) := (check2Set env n).run st.check2
    modifyThe AuditState fun st => { st with check2 := m }
    unless found.isEmpty do
      let comp ← runComp n
      -- The paths of logical uses, from the reference walk, only when one is reported.
      let logical := found.filter fun ax => !proof && !(comp.axioms.any (·.1 == ax))
      let paths := if logical.isEmpty then #[] else check2Axioms env n
      for ax in found do
        match comp.axioms.find? (·.1 == ax) with
        | some (_, cp) =>
          out := out.push s!"computation {n}: uses {ax} computationally (not executable): {renderPath cp}"
        | none =>
          unless proof do
            let p := ((paths.find? (·.1 == ax)).map (·.2)).getD [ax]
            out := out.push s!"computation {n}: uses {ax} in a proof or type (logical): {renderPath p}"
  -- Check 3.
  let rep ← runAxioms (axiomReport env n)
  let prof := Profile.ofAxioms (rep.map (·.1))
  let ceiling : Profile := if proof then .classical else .proof
  unless prof.le ceiling do
    for (ax, p) in rep do
      let allowed := if proof then permittedAxioms else proofAxioms
      unless allowed.contains ax do
        out := out.push s!"dependencies {n}: {ax} is outside profile {ceiling.name}: {renderPath p}"
  return (out.toList, prof)

/-- As `auditNames`, with each name's profile (for the per-module pins, integration step I2). -/
def auditNamesProfiles (names : Array Name) (proof : Bool := false) :
    AuditM (Nat × Array (Profile × Nat) × Array (Name × Profile)) := do
  let env ← getEnv
  let generated : NameSet := (generatedExt.getState env ++ generatedProofExt.getState env ++
    names).foldl (·.insert ·) {}
  let lib := Cleap.Meta.Inventory.librarySet
  let mut count := 0
  let mut profs : Array (Name × Profile) := #[]
  let mut tally : Array (Profile × Nat) := #[(.none, 0), (.proof, 0), (.classical, 0), (.beyond, 0)]
  -- One scope memo for this loop: `generated` and `lib` are fixed over it, so one key (Q4).
  let key := scopeKey generated lib
  let mut scope : ScopeMemo := { key }
  for n in names do
    let ((vs, p), sc) ← (auditDecl n proof generated lib key).run scope
    scope := sc
    tally := tally.map fun (q, k) => if q == p then (q, k + 1) else (q, k)
    profs := profs.push (n, p)
    for v in vs do
      logError v
      count := count + 1
  return (count, tally, profs)

/-- Audits `names`; logs one line per violation; returns the violation count and the number
of declarations at each profile. -/
def auditNames (names : Array Name) (proof : Bool := false) :
    AuditM (Nat × Array (Profile × Nat)) := do
  let (count, tally, _) ← auditNamesProfiles names proof
  return (count, tally)

def renderTally (t : Array (Profile × Nat)) : String :=
  ", ".intercalate (t.toList.filter (·.2 != 0) |>.map fun (p, k) => s!"{k} {p.name}")

def runAudit {α : Type} (x : AuditM α) : CommandElabM α :=
  liftTermElabM (x.run' {})

/-- `#audit_generated`: the three checks on every recorded generated declaration; an error
fails the build. It also fails when nothing was recorded, so a broken record cannot pass
vacuously. The summary gives the counts per profile. -/
elab "#audit_generated" : command => do
  let names := generatedExt.getState (← getEnv)
  if names.isEmpty then throwError "audit: no generated declarations recorded"
  let proofs := generatedProofExt.getState (← getEnv)
  let ((bad, t, ps), (badP, tP, psP)) ← runAudit do
    return (← auditNamesProfiles names, ← auditNamesProfiles proofs (proof := true))
  if bad + badP == 0 then
    -- What this run checked, for the coverage check (step E6.1): only after every check passed.
    recordChecked .decl names
    recordChecked .proof proofs
    -- Each name's profile, for the per-module pins (integration step I2).
    recordProfiles .decl (ps.map fun (n, p) => (n, p.name))
    recordProfiles .proof (psP.map fun (n, p) => (n, p.name))
    if cleap.audit.totals.get (← getOptions) then
      logInfo m!"audit: {names.size} generated declarations, structural, axiom-free up to tier 2 \
        callees, profiles: {renderTally t}; {proofs.size} generated proofs, structural, \
        executable, profiles: {renderTally tP}"
    else
      logInfo m!"audit: every generated declaration structural, axiom-free up to tier 2 callees; \
        every generated proof structural, executable; every profile within policy"

/-- `#audit_decls f g …`: the three checks on named declarations, as generated definitions
(for the self-test). -/
elab "#audit_decls " ids:ident* : command => do
  let names ← ids.mapM fun id => liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let _ ← runAudit (auditNames names)

/-- `#audit_proofs f g …`: the same, as generated theorems or bundles (for the self-test). -/
elab "#audit_proofs " ids:ident* : command => do
  let names ← ids.mapM fun id => liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let _ ← runAudit (auditNames names (proof := true))

/-- The roots whose check 1 through one shared memo differs from the reference
`structuralViolations`, the roots walked in the given order and then reversed. -/
def structMismatches (env : Environment) (generated : NameSet) (names : Array Name) : Array Name :=
  Id.run do
  let lib := Cleap.Meta.Inventory.librarySet
  -- As in `auditNames`: the roots are in `generated`, so one scope serves them all.
  let shared (ns : Array Name) : Array (Array Name) :=
    let key := scopeKey generated lib
    ((ns.mapM fun n => structuralViolationsM env generated n lib key).run ({}, {})).1
  let fwd := shared names
  let bwd := (shared names.reverse).reverse
  let mut bad : Array Name := #[]
  for i in [0:names.size] do
    let ref := structuralViolations env (generated.insert names[i]!) names[i]!
    if fwd[i]! != ref || bwd[i]! != ref then bad := bad.push names[i]!
  return bad

/-- Every `k`-th name of `ns` sorted by name, from the first (`k` = 0 is read as 1). -/
def everyKth (ns : Array Name) (k : Nat) : Array Name := Id.run do
  let sorted := ns.qsort Name.lt
  let k := max k 1
  let mut out : Array Name := #[]
  for h : i in [0:sorted.size] do
    if i % k == 0 then out := out.push sorted[i]
  return out

#guard everyKth #[`d, `a, `c, `b, `e] 2 == #[`a, `c, `e]
#guard everyKth #[`b, `a] 0 == #[`a, `b]

/-- Check 1's equality on the roots `ns` (scope: the generated names plus `ns`), logged. -/
def structEqual (env : Environment) (ns : Array Name) (which : String := "") : CommandElabM Unit := do
  let generated : NameSet := (generatedExt.getState env ++ generatedProofExt.getState env ++ ns).foldl
    (·.insert ·) {}
  let bad := structMismatches env generated ns
  let which := if which.isEmpty then s!"{ns.size} roots" else which
  if bad.isEmpty then logInfo s!"audit check 1: the shared memo equals the reference on {which} in both orders"
  else logError s!"audit check 1: the shared memo differs from the reference for {bad.toList}"

/-- `#audit_struct_equal f g …`: check 1 through the shared memo equals the reference on the
named roots, in both orders (the scope is the generated names plus the named roots, as in
`#audit_decls`). With no names: on every recorded generated declaration and proof. -/
elab "#audit_struct_equal" ids:(ppSpace ident)* : command => do
  let env ← getEnv
  let mut ns : Array Name := #[]
  for id in ids do ns := ns.push (← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id)
  if ns.isEmpty then ns := generatedExt.getState env ++ generatedProofExt.getState env
  structEqual env ns

/-- `#audit_struct_equal_every k`: as `#audit_struct_equal` with no names, on every `k`-th recorded
generated declaration and proof, sorted by name, from the first. The message names no count, so a
whole-tree job can pin it (integration rule I1). The reference walk over all roots
is too slow for every PR's CI (31 minutes locally on 20 December), so CI runs this deterministic
sample and the full run is recorded in the trace (Fable, 20 December, doc/trace/AUDIT3.md). -/
elab "#audit_struct_equal_every " k:num : command => do
  let env ← getEnv
  structEqual env (everyKth (generatedExt.getState env ++ generatedProofExt.getState env) k.getNat)
    s!"one recorded root in {k.getNat}"

/-- The roots whose check 2 axioms through one shared memo (`check2Set`) differ from those of
the reference walk `check2Axioms`, the roots walked in the given order and then reversed. -/
def check2Mismatches (env : Environment) (names : Array Name) : Array Name := Id.run do
  let shared (ns : Array Name) : Array (Array Name) :=
    ((ns.mapM fun n => check2Set env n).run {}).1
  let fwd := shared names
  let bwd := (shared names.reverse).reverse
  let mut bad : Array Name := #[]
  for i in [0:names.size] do
    let ref := (check2Axioms env names[i]!).map (·.1)
    if fwd[i]! != ref || bwd[i]! != ref then bad := bad.push names[i]!
  return bad

/-- Check 2's equality on the roots `ns`, logged. -/
def check2Equal (env : Environment) (ns : Array Name) (which : String := "") : CommandElabM Unit := do
  let bad := check2Mismatches env ns
  let which := if which.isEmpty then s!"{ns.size} roots" else which
  if bad.isEmpty then logInfo s!"audit check 2: the shared memo equals the reference on {which} in both orders"
  else logError s!"audit check 2: the shared memo differs from the reference for {bad.toList}"

/-- `#audit_check2_equal f g …`: check 2's axioms through the shared memo equal the reference
walk's on the named roots, in both orders. With no names: on every recorded generated
declaration and proof. -/
elab "#audit_check2_equal" ids:(ppSpace ident)* : command => do
  let env ← getEnv
  let mut ns : Array Name := #[]
  for id in ids do ns := ns.push (← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id)
  if ns.isEmpty then ns := generatedExt.getState env ++ generatedProofExt.getState env
  check2Equal env ns

/-- `#audit_check2_equal_every k`: the same sample for check 2. -/
elab "#audit_check2_equal_every " k:num : command => do
  let env ← getEnv
  check2Equal env (everyKth (generatedExt.getState env ++ generatedProofExt.getState env) k.getNat)
    s!"one recorded root in {k.getNat}"

/-- Whether a module belongs to the verified runtime or the generator's output: `KicsLean`,
`Cleap`, or the current module. -/
def inRuntimeOrPackage (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx => match env.header.moduleNames[idx.toNat]? with
    | some m => (`Cleap).isPrefixOf m || (`KicsLean).isPrefixOf m
    | none => false

/-- `#audit_report f`: check 3's report for one declaration: its profile, each axiom with a
dependency path, the roots through which it needs `Classical.choice`, and the rigid callees
at which check 2 stops (L20). -/
elab "#audit_report " id:ident : command => do
  let n ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let msg ← runAudit do
    let rep ← runAxioms (axiomReport env n)
    let roots ← runAxioms (classicalRoots env (inRuntimeOrPackage env) n)
    let rigid ← if (env.find? n).any (· matches .defnInfo _) then
      pure (← runComp n).rigid else pure #[]
    let lines := rep.toList.map fun (ax, p) => s!"\n  {ax}: {renderPath p}"
    let rootLines := roots.toList.map fun (r, e) => s!"\n  choice root {r} via {e}"
    let rigidLine := if rigid.isEmpty then "" else s!"\n  rigid callees {rigid.toList}"
    return s!"{n}: profile {(Profile.ofAxioms (rep.map (·.1))).name}" ++
      String.join lines ++ String.join rootLines ++ rigidLine
  logInfo msg

/-- `#axiom_profile f g …`: one line per declaration with its computed profile and its
`Classical.choice` roots, for pinning headline theorems (TASK-A1, A1.2). -/
elab "#axiom_profile " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let n ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
    let msg ← runAudit do
      let axs ← runAxioms (axiomsOf env n)
      let roots ← runAxioms (classicalRoots env (inRuntimeOrPackage env) n)
      let rs := roots.toList.map (·.1) |>.eraseDups
      let tail := if rs.isEmpty then "" else s!"; choice roots {rs}"
      return s!"{n}: {(Profile.ofAxioms axs).name}{tail}"
    logInfo msg

/-! ## Q1: the shared memo across cycles (doc/TASK-B1.md, B1.1) -/

/-- The inductive groups of `names`: for each name, and for its prefix (the generator records
`T.L.TY.toRef`, not the predicate `T.L.TY` itself), an inductive type or constructor found there
gives its whole mutual group with all constructors. -/
def inductiveGroups (env : Environment) (names : Array Name) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for n in names.flatMap (fun n => #[n, n.getPrefix]) do
    let ind? := match env.find? n with
      | some (.inductInfo _) => some n
      | some (.ctorInfo c) => some c.induct
      | _ => none
    if let some i := ind? then
      if let some (.inductInfo ii) := env.find? i then
        for m in ii.all do
          unless out.contains m do out := out.push m
          if let some (.inductInfo mi) := env.find? m then
            for c in mi.ctors do unless out.contains c do out := out.push c
  return out

/-- The constants of `names` whose axioms, walked in order with one shared memo, differ from a
fresh walk's; checked in the given order and reversed (Q1). -/
def cycleMismatches (env : Environment) (names : Array Name) : Array Name := Id.run do
  let fresh := names.map fun n => ((axiomsOf env n).run {}).1
  let shared (ns : Array Name) : Array (Array Name) := ((ns.mapM (axiomsOf env)).run {}).1
  let fwd := shared names
  let bwd := (shared names.reverse).reverse
  let mut bad : Array Name := #[]
  for i in [0:names.size] do
    if fwd[i]! != fresh[i]! || bwd[i]! != fresh[i]! then bad := bad.push names[i]!
  return bad

/-- `#audit_cycles`: Q1 over the inductive groups of the generated declarations. -/
elab "#audit_cycles" : command => do
  let env ← getEnv
  let gen := generatedExt.getState env ++ generatedProofExt.getState env
  let groups := inductiveGroups env gen
  let bad := cycleMismatches env groups
  if bad.isEmpty then
    logInfo s!"audit cycles: {groups.size} constants in generated inductive groups; the shared memo equals fresh walks in both orders"
  else logError s!"audit cycles: the shared memo differs from a fresh walk for {bad.toList}"

/-- `#audit_cycles_on A B …`: Q1 on the inductive groups of the named constants (test A1). -/
elab "#audit_cycles_on " ids:ident* : command => do
  let env ← getEnv
  let mut ns : Array Name := #[]
  for id in ids do ns := ns.push (← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id)
  let groups := inductiveGroups env ns
  let bad := cycleMismatches env groups
  if bad.isEmpty then
    logInfo s!"audit cycles: {groups.toList}; the shared memo equals fresh walks in both orders"
  else logError s!"audit cycles: the shared memo differs from a fresh walk for {bad.toList}"

end Cleap.Meta
