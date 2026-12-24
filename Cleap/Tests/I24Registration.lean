import Cleap.Tests.REP2Follows
import Cleap.Bridge.G12Undef

/-!
# Cleap.Tests.I24Registration: the registration of a generated proof, timed, and a second order of its checks (step I24)

doc/TASK-LEAN-AFTER-451.md, I24, item 2; results in doc/reports/REPORT-I24.md. `addGenTheorem`
(`Cleap/Meta/PairTarget.lean`) checks a generated proof twice: with `Meta.check` and `Meta.isDefEq`, then with
the kernel, when it is added. **Nothing here is used by a generator**, and the production function is unchanged.

* `Order.metaFirst` is a copy of it with a clock on each phase.
* `Order.kernelFirst` is the prototype. The kernel decides, and `Meta` is asked only for the message, after the
  kernel has refused. The kernel compares a shared value once; `Meta` compares it again at each use.

The tests run production, the copy and the prototype on the same requests, and compare what is left: the message,
the theorem, its records, its axioms, and any other constant that was added. Every request is undone afterwards, so no
declaration of this module was added by the prototype.
-/

open Lean Meta Elab Command
open Cleap.Meta (generatedProofExt recordGeneratedProofs)
open Cleap.Meta.Atomic (attempt atomically restoringEnv recordable checkpoint)
open Cleap.Meta.PairGen (refuse addGenTheorem checkNoOrphanMatcher)

namespace Cleap.Tests.I24Registration

/-! ## The two orders -/

/-- Who checks a proof first. -/
inductive Order where
  /-- `Meta`, then the kernel: production. -/
  | metaFirst
  /-- The kernel, and `Meta` only to explain a refusal: the prototype. -/
  | kernelFirst
  deriving DecidableEq, Repr

/-- Nanoseconds in each phase of one registration. The phases don't overlap. -/
structure Times where
  /-- Metavariables instantiated, and the test for an orphan matcher. -/
  prepare : Nat := 0
  /-- `Meta.check` of the proof. -/
  metaCheck : Nat := 0
  /-- The proof's type inferred and compared with the statement, by `Meta`. -/
  metaStatement : Nat := 0
  /-- `addDecl`: the kernel's check and Lean's own bookkeeping. -/
  add : Nat := 0
  /-- The record for the audit. -/
  record : Nat := 0
  deriving Repr, Inhabited

/-- Runs `x`, with the nanoseconds it took. -/
def timed {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (x : m α) : m (α × Nat) := do
  let start ← IO.monoNanosNow
  let a ← x
  return (a, (← IO.monoNanosNow) - start)

/-- `Meta`'s two questions about a proof, each with its time. The messages are production's. -/
def metaChecks (n : Name) (ty val : Expr) : MetaM (Nat × Nat) := do
  let ((), check) ← timed (Meta.check val)
  let ((), statement) ← timed do
    unless ← isDefEq (← inferType val) ty do
      refuse m!"internal: `{n}`'s proof does not have its statement"
  return (check, statement)

/-- **The kernel decides.** Lean leaves the name of a refused declaration in the environment, as an axiom, so the
addition is one `attempt`, which takes that away. A refusal is explained by `Meta` if it can, else in the kernel's words. -/
def addKernelFirst (n : Name) (ty val : Expr) (d : Declaration) : MetaM Unit := do
  if let .error why ← (attempt .anonymous (addDecl d) : CoreM _) then
    discard <| metaChecks n ty val
    throwError why

/-- Registers a generated proof, in either order, with the time of each phase. -/
def register (order : Order) (n : Name) (ty val : Expr) : MetaM Times := do
  let ((ty, val), prepare) ← timed do
    let ty ← instantiateMVars ty
    let val ← instantiateMVars val
    if ty.hasMVar || val.hasMVar then refuse m!"internal: `{n}` is not fully determined"
    checkNoOrphanMatcher n ty val
    return (ty, val)
  let d : Declaration := .thmDecl { name := n, levelParams := [], type := ty, value := val }
  let ((metaCheck, metaStatement), add) ← match order with
    | .metaFirst => do
      let checks ← metaChecks n ty val
      let ((), add) ← timed (addDecl d)
      pure (checks, add)
    | .kernelFirst => do
      let ((), add) ← timed (addKernelFirst n ty val d)
      pure ((0, 0), add)
  let ((), record) ← timed do
    if ← recordable n then recordGeneratedProofs #[n]
  checkpoint "decl"
  return { prepare, metaCheck, metaStatement, add, record }

/-! ## What a registration leaves -/

/-- Production, or one of the two orders above. -/
inductive Route where
  | production
  | timedCopy (order : Order)
  deriving DecidableEq, Repr

def Route.run (r : Route) (n : Name) (ty val : Expr) : MetaM Unit :=
  match r with
  | .production => addGenTheorem n ty val
  | .timedCopy order => discard <| register order n ty val

/-- What can be seen after a request. -/
structure Outcome where
  /-- The message, if it was refused. -/
  refused : Option String
  /-- The statement and the proof under the requested name, if it names a theorem. -/
  theorem? : Option (Expr × Expr)
  /-- What kind of constant has the name. -/
  constant : Option String
  /-- How often the name is in the records of generated proofs. -/
  recorded : Nat
  /-- What it rests on. -/
  axioms : List Name
  /-- Every other constant that the request added. -/
  others : List Name
  deriving BEq

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | _ => "other"

/-- A request: a name, and how its statement and proof are made (they may hold metavariables or locals). The
continuation runs where those are in scope. A pair, and no structure: the theorems that Lean adds to a structure would
reach `Classical.choice` through `MetaM`, and the audit refuses them. -/
def Request := Name × ((Expr → Expr → MetaM Unit) → MetaM Unit)

def Request.name (q : Request) : Name := q.1
def Request.make (q : Request) : (Expr → Expr → MetaM Unit) → MetaM Unit := q.2

/-- A message without the numbers of its locals (`_fvar.14025`), which are new in each run. -/
def unnumbered (s : String) : String :=
  match s.splitOn "_fvar." with
  | [] => s
  | first :: rest => rest.foldl (fun acc part => acc ++ "_fvar" ++ (part.dropWhile Char.isDigit).toString) first

/-- Runs one request by one route, reads what it left, and undoes it. `wrapped` as every generator does it: inside
`atomically`. -/
def observe (route : Route) (q : Request) (wrapped : Bool := true) : CommandElabM Outcome := restoringEnv do
  let x : CommandElabM Unit := liftTermElabM (q.make fun ty val => route.run q.name ty val)
  let before ← getEnv
  let refused ← try (if wrapped then atomically x else x); pure none
    catch e => some <$> unnumbered <$> e.toMessageData.toString
  let env ← getEnv
  let c? := env.find? q.name
  let others := env.constants.map₂.foldl (init := []) fun acc n _ =>
    if n == q.name || before.contains n then acc else n :: acc
  let axioms ← if c?.isSome then liftCoreM (collectAxioms q.name) else pure #[]
  return {
    refused
    theorem? := match c? with | some (.thmInfo t) => some (t.type, t.value) | _ => none
    constant := c?.map kindOf
    recorded := (generatedProofExt.getState env).foldl (fun k n => if n == q.name then k + 1 else k) 0
    axioms := (axioms.qsort Name.lt).toList
    others }

/-- Runs a request by all three routes, fails unless they leave the same, and returns that. -/
def agree (q : Request) : CommandElabM Outcome := do
  let p ← observe .production q
  for order in [Order.metaFirst, .kernelFirst] do
    let o ← observe (.timedCopy order) q
    unless o == p do
      throwError "{q.name}: {repr order} leaves another state than production: \
        {o.refused} and {p.refused}, {o.constant} and {p.constant}"
  return p

/-- One line of an outcome. -/
def Outcome.show (o : Outcome) : String :=
  match o.refused with
  | some why => s!"refused, {o.constant.getD "nothing"} left, {o.recorded} recorded: {why}"
  | none => s!"added a {o.constant.getD "?"}, {o.recorded} recorded, axioms {o.axioms}"

/-- A request whose statement and proof are terms. -/
def ofTerms (n : Name) (ty val : TermElabM Expr) : Request := (n, fun k => do
    let (ty, val) ← (do return (← ty, ← val) : TermElabM (Expr × Expr)).run'
    k ty val)

/-- Elaborates a closed term, against a type if one is given. -/
def closed (t : TermElabM Term) (ty? : Option Expr := none) : TermElabM Expr := do
  let e ← Term.elabTermEnsuringType (← t) ty?
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

def reflTy : TermElabM Expr := closed `(∀ n : Nat, n + 0 = n)
def reflPf : TermElabM Expr := closed `(fun n : Nat => (rfl : n = n))

/-! ## Accepted proofs: the same theorem, records and axioms -/

/-- info: added a theorem, 1 recorded, axioms [] -/
#guard_msgs in
run_cmd logInfo (← agree (ofTerms `I24.good reflTy reflPf)).show

/-- **A hidden dependency on an axiom**, which the statement doesn't mention. The request declares it, so it is undone
with the rest. Every route accepts the proof, and the axiom is in its profile, where the audit finds it. -/
def onAxiom : Request := (`I24.onAxiom, fun k => do
    let ty ← mkEq (mkNatLit 0) (mkNatLit 0)
    addDecl (.axiomDecl { name := `I24.hidden, levelParams := [], type := ty, isUnsafe := false })
    k ty (mkConst `I24.hidden))

/--
info: added a theorem, 1 recorded, axioms [I24.hidden]
-/
#guard_msgs in
run_cmd logInfo (← agree onAxiom).show

/-! ## Refused proofs: the same message, and nothing left -/

/-- **A wrong theorem type.** -/
def wrongType : Request := ofTerms `I24.wrong (closed `(∀ n : Nat, n + 1 = n)) reflPf

/--
info: refused, nothing left, 0 recorded: #logic_pairing: internal: `I24.wrong`'s proof does not have its statement
-/
#guard_msgs in
run_cmd logInfo (← agree wrongType).show

/-- **A proof that is itself ill-typed**: `succ` of a truth value, under the right statement. -/
def illTyped : Request := ofTerms `I24.ill (closed `(∃ n : Nat, n = n)) do
  let bad := mkApp (mkConst ``Nat.succ) (mkConst ``Bool.true)
  return mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Nat) (← closed `(fun n : Nat => n = n)) bad
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) bad)

/--
info: refused, nothing left, 0 recorded: Application type mismatch: The argument
  true
has type
  Bool
but is expected to have type
  Nat
in the application
  Nat.succ true
-/
#guard_msgs in
run_cmd logInfo (← agree illTyped).show

/-- **A free local** in the proof and the statement. -/
def freeLocal : Request := (`I24.free, fun k =>
  withLocalDeclD `n (mkConst ``Nat) fun n => do k (← mkEq n n) (← mkEqRefl n))

/--
info: refused, nothing left, 0 recorded: (kernel) declaration has free variables 'I24.free', expression: 
  _fvar = _fvar
-/
#guard_msgs in
run_cmd logInfo (← agree freeLocal).show

/-- **A metavariable** in the proof. -/
def openProof : Request := (`I24.open, fun k => do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    k (← mkEq (mkNatLit 0) (mkNatLit 0)) (← mkEqRefl m))

/--
info: refused, nothing left, 0 recorded: #logic_pairing: internal: `I24.open` is not fully determined
-/
#guard_msgs in
run_cmd logInfo (← agree openProof).show

/-- A metavariable for a universe level. -/
def openLevel : Request := (`I24.level, fun k => do
    k (mkConst ``True) (mkApp2 (mkConst ``id [← mkFreshLevelMVar]) (mkConst ``True) (mkConst ``True.intro)))

/--
info: refused, nothing left, 0 recorded: #logic_pairing: internal: `I24.level` is not fully determined
-/
#guard_msgs in
run_cmd logInfo (← agree openLevel).show

/-- **A hidden dependency on a name that isn't declared.** -/
def undeclared : Request := ofTerms `I24.ghost reflTy (return mkConst `I24.nowhere)

/--
info: refused, nothing left, 0 recorded: Unknown constant `I24.nowhere`
-/
#guard_msgs in
run_cmd logInfo (← agree undeclared).show

/-- **A hidden dependency on a matcher that no record holds** (W7 of doc/TASK-E9.md). The test for it comes before
both checks, in every route. The matcher's own name varies, so only the start of the message is shown. -/
def orphan : Request := ofTerms `I24.orphan (closed `(∀ p : Nat × Nat, p = p))
  (closed `((fun p => match p with | (_, _) => rfl : ∀ p : Nat × Nat, p = p)))

/--
info: refused, nothing left, 0 recorded: internal: the generated term of `I24.orphan`
-/
#guard_msgs in
run_cmd do
  let o ← agree orphan
  logInfo { o with refused := o.refused.map fun (s : String) => ((s.splitOn " uses the matcher(s) ").headD s) }.show

/-- **A name that is taken.** The theorem that has it stays. -/
def duplicate : Request := ofTerms ``Nat.add_comm reflTy reflPf

/--
info: refused, theorem left, 0 recorded: (kernel) constant has already been declared 'Nat.add_comm'
-/
#guard_msgs in
run_cmd logInfo (← agree duplicate).show

/-! ## An injected failure, the rollback, and the retry -/

/-- The failure comes after the declaration and its record, so both must go, in every route. -/
def injectedThenRetry (route : Route) : CommandElabM (String × String) := restoringEnv do
  let q := ofTerms `I24.good reflTy reflPf
  let x : CommandElabM Unit := liftTermElabM (q.make fun ty val => route.run q.name ty val)
  let first ← try
      withScope (fun sc => { sc with opts := Cleap.Meta.Atomic.cleap.test.injectAt.set sc.opts "decl" }) (atomically x)
      pure "no failure"
    catch _ =>
      let env ← getEnv
      let left := env.contains q.name || env.contains Cleap.Meta.Atomic.injectedName ||
        (generatedProofExt.getState env).contains q.name
      pure (if left then "failed, and left something" else "failed, and left nothing")
  atomically x
  let env ← getEnv
  let again := (env.find? q.name).any (· matches .thmInfo _) && (generatedProofExt.getState env).contains q.name
  return (first, if again then "added and recorded by the retry" else "not added by the retry")

/--
info: (failed, and left nothing, added and recorded by the retry)
---
info: (failed, and left nothing, added and recorded by the retry)
---
info: (failed, and left nothing, added and recorded by the retry)
-/
#guard_msgs in
run_cmd for route in [Route.production, .timedCopy .metaFirst, .timedCopy .kernelFirst] do
  logInfo m!"{← injectedThenRetry route}"

/-- A refused request, then a good one under the same name: the refusal is no obstacle, even without the wrapper. -/
def refusedThenRetry (route : Route) : CommandElabM Bool := restoringEnv do
  let bad : Request := (`I24.again, wrongType.make)
  let good := ofTerms `I24.again reflTy reflPf
  let go (q : Request) : CommandElabM Unit := liftTermElabM (q.make fun ty val => route.run q.name ty val)
  try go bad; return false catch _ => pure ()
  go good
  return (← getEnv).find? `I24.again matches some (.thmInfo _)

/--
info: [true, true, true]
-/
#guard_msgs in
#eval show CommandElabM _ from [Route.production, .timedCopy .metaFirst, .timedCopy .kernelFirst].mapM refusedThenRetry

/-! ## Where the two orders differ

The prototype accepts what the kernel accepts. Production accepts what both accept. So the prototype can only accept
more, and what it accepts more is proved. The two known causes: -/

/-- A definition that `Meta` may not unfold. -/
@[irreducible] def seven : Nat := 7

/-- **1. Transparency.** `Meta` doesn't unfold `seven`; the kernel knows no such mark. -/
def opaqueToMeta : Request :=
  ofTerms `I24.seven (closed `(seven = 7)) (closed `((rfl : (7 : Nat) = 7)))

/--
info: refused, nothing left, 0 recorded: #logic_pairing: internal: `I24.seven`'s proof does not have its statement
---
info: added a theorem, 1 recorded, axioms []
-/
#guard_msgs in
run_cmd do
  logInfo (← observe .production opaqueToMeta).show
  logInfo (← observe (.timedCopy .kernelFirst) opaqueToMeta).show

/-- **2. Resources.** A proof that `#logic_graph` wrote, under a small limit (the default is 200,000). `Meta` reaches the
limit on it, and the kernel doesn't (1.5 s and 30 ms, doc/reports/REPORT-I24.md). -/
def costly : Request := (`I24.costly, fun k => do
    let some (.thmInfo t) := (← getEnv).find? ``Cleap.Bridge.G12Undef.branch.graph_iff | throwError "no theorem"
    k t.type t.value)

/--
info: refused, nothing left, 0 recorded: (deterministic) timeout
---
info: added a theorem, 1 recorded, axioms [propext, Quot.sound]
-/
#guard_msgs in
run_cmd withScope (fun sc => { sc with opts := maxHeartbeats.set sc.opts 3000 }) do
  let o ← observe .production costly
  logInfo { o with refused := o.refused.map fun (s : String) => (s.splitOn " at `").headD s }.show
  logInfo (← observe (.timedCopy .kernelFirst) costly).show

/-- What a request leaves **without** the wrapper that every generator has, where the kernel refuses what `Meta` let
through. Production leaves the name behind (Lean's recovery); the prototype leaves nothing. -/
def leftUnwrapped (route : Route) : CommandElabM (Option String) :=
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
    return (← observe route freeLocal (wrapped := false)).constant

/--
info: (some "theorem", none)
-/
#guard_msgs in
#eval show CommandElabM _ from do
  return (← leftUnwrapped .production, ← leftUnwrapped (.timedCopy .kernelFirst))

/-! ## Real proofs of two generators

Every generated proof of the listed commands that this module can see, registered again under another name by
both orders: the same statement, proof, record and axioms. -/

/-- The generated theorems of a command, with their statements and proofs. -/
def theoremsOf (cmd : Name) : CommandElabM (Array TheoremVal) := do
  let env ← getEnv
  return (generatedProofExt.getState env).filterMap fun n =>
    if Cleap.Meta.findIn Cleap.Meta.declOriginExt env n == some cmd then
      match env.find? n with | some (.thmInfo t) => some t | _ => none
    else none

/--
info: #[("#logic_follows", 12), ("#logic_graph", 55)]
-/
#guard_msgs in
#eval show CommandElabM _ from do
  let mut counts := #[]
  for cmd in ["#logic_follows", "#logic_graph"] do
    let ts ← theoremsOf (.mkSimple cmd)
    for t in ts do
      let q : Request := (`I24.replay ++ t.name, fun k => k t.type t.value)
      let o ← agree q
      unless o.refused.isNone && o.theorem? == some (t.type, t.value) && o.recorded == 1 do
        throwError "{t.name}: {o.show}"
      unless o.axioms == ((← liftCoreM (collectAxioms t.name)).qsort Name.lt).toList do
        throwError "{t.name}: another axiom profile"
    counts := counts.push (cmd, ts.size)
  return counts

end Cleap.Tests.I24Registration
