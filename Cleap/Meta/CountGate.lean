import Cleap.Meta.Capability
import KicsLean.CapsuleCount
import Cleap.Placeholders
library_module generator

/-!
# Cleap.Meta.CountGate: the count gate on the source (step C2c, C2c.2)

Metaprogram module. doc/TASK-C2c.md M3–M6; doc/DESIGN.md D24, D33, Q22; doc/REVIEW-55-61.md.

A counted capsule (`KicsLean.capsuleCounted`) needs a `KicsLean.CountGate P`, whose constructor
is private to `KicsLean/CapsuleCount.lean`. This module is the only other place that makes one.

* **The check (M3).** `checkSource q` walks the source of the logic definition `q`: its
  skeleton (D6), and transitively every tier 1 logic definition and skeleton auxiliary the
  skeleton refers to, whether or not it is ever evaluated. The query passes when no `free`
  (`Logic.free`) occurs in any of them. An unused `free` is refused: this is the literal reading
  of the accepted review; a source trace semantics (Q22) may relax it later.
* **The record (M4).** The outcome is recorded in `countGateExt`, keyed by the query. The check
  is a pure function of the skeletons, which never change once declared, so computing it at the
  first request gives the same record as computing it in the generator (`Cleap/Meta/Lift.lean`
  is outside this step's files).
* **`count_gate q := h`** declares `q.countGate : ∀ xs, KicsLean.CountGate (q.R xs)` when the
  record says the query passed, with `h : ∀ xs, KicsLean.HoleFreeRuns (q.R xs)`, the term-level
  condition (M6), checked by the kernel. A refused query gets an error naming each definition
  whose source contains `free`, and no declaration. `count_gate q for P := h` gates a bundle
  `P` assembled outside the generator, such as one for a query whose lift takes no supply, and
  only when `P.run` is definitionally the program of `q` (`Cleap.Meta.programOf`).
  The lifted type of the result must have the law for counts, `KicsLean.OpenSteps`, for the
  `Normalize` instance that resolution finds (step C6.1); without it the query is refused by a message
  that names the row of the owners' contract, and nothing but counts is refused.
* **`#count_gate q`** reports the gate as a capability row: *checked by the generator*, not
  proved (M4). `#logic_capabilities` (`Cleap/Meta/Capability.lean`) is outside this step's files.
* **`#count_gate_audit`** records the gates it checked (`auditRunExt`, step E6.1) and lists every declaration of the package whose value or type mentions
  `KicsLean.CountGate` or one of its constants and is neither in `KicsLean/CapsuleCount.lean`
  nor declared by `count_gate`. A private constructor does not stop the `constructor` tactic,
  and a gate of one program is a gate of every program definitionally equal to it (both
  tested), so this audit is what enforces M3 beyond the command. The tests pin its output. It
  also lists a legitimate generic lemma that takes a gate as a hypothesis: none exists outside
  `KicsLean/CapsuleCount.lean` today, and one should be added there.
* **Parameters.** `count_gate q := h` for a query with parameters declares one gate for every
  argument. That is sound because the parameters of `q.R` are plain Lean values (embedded
  source arguments), which add no logic variable.

The check trusts this metaprogram (M4). The preferred design (M5, L23) is a kernel-checked
provenance invariant: every choice ID of a run is a program choice site of the program's type code
context, none a data hole. Its trigger is step P1, which gives generated programs a typing context.
-/

open Lean Elab Command Meta Term

namespace Cleap.Meta

/-- The outcome of the source check of one query (M3, M4). -/
structure GateRecord where
  /-- Whether no `free` occurs in the query's source or its tier 1 callees. -/
  passed : Bool
  /-- The definitions (public names) whose source contains `free`. -/
  frees : Array Name
  /-- The definitions (public names) whose source was checked, the query first. -/
  checked : Array Name
  deriving Inhabited, Repr

/-- Count-gate records: query ↦ outcome of the source check. -/
initialize countGateExt : MapExt GateRecord ← registerMapExt `Cleap.Meta.countGateExt

/-- Gates declared by `count_gate`: query ↦ the declaration `q.countGate`. -/
initialize gateDeclExt : MapExt Name ← registerMapExt `Cleap.Meta.gateDeclExt

/-- The program of each declared gate: `q.countGate ↦ fun xs => P xs`, so that the audit can
check that a gate is used only at its own program (Codex on PR 66). -/
initialize gateProgExt : MapExt Expr ← registerMapExt `Cleap.Meta.gateProgExt

/-- Whether the walk enters `c`: a skeleton or one of its auxiliaries (under `LogicSkel`), or a
definition declared tier 1 (`logic_narrowing`). Tier 2 functions are plain Lean code called on
known arguments, with no logic variable of their own. -/
def entersWalk (env : Environment) (c : Name) : Bool :=
  skelRoot.isPrefixOf c || (findIn tierExt env c).any (· == .narrowing)

/-- The modules of Lean itself, which the walks skip. -/
def isLeanModule (m : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake].contains m.getRoot

/-- Whether `c` is declared by Lean itself. -/
def isLeanConst (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => isLeanModule env.header.moduleNames[i.toNat]!
  | none => false

/-- Whether a plain definition outside Lean itself reaches `Logic.free` through the
definitions it uses (Fable's review: a wrapper `def myFree := Logic.free`). `fuel` bounds the
walk by the number of constants visited. -/
def reachesFree (env : Environment) (start : Name) : Bool := Id.run do
  let mut todo : Array Name := #[start]
  let mut seen : NameSet := ({} : NameSet).insert start
  let mut fuel := 100000
  while todo.size > 0 do
    if fuel == 0 then return true
    fuel := fuel - 1
    let c := todo.back!
    todo := todo.pop
    if c == ``Logic.free then return true
    let some ci := env.find? c | continue
    let uses := (Cleap.Meta.valueOrProof? ci).map (·.getUsedConstants) |>.getD #[]
    for u in uses do
      if !seen.contains u && !isLeanConst env u then
        seen := seen.insert u
        todo := todo.push u
  return false

/-- **The source check (M3)**: walk the skeleton of `q` and everything tier 1 it refers to; a
plain definition it refers to must not reach `free` either. -/
def checkSource (env : Environment) (q : Name) : Except MessageData GateRecord := do
  let some skel := findIn skeletonExt env q
    | throw m!"count gate: `{q}` is not a logic definition (it has no skeleton)"
  let mut todo : Array Name := #[skel]
  let mut seen : NameSet := ({} : NameSet).insert skel
  let mut frees : Array Name := #[]
  let mut checked : Array Name := #[]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    let some ci := env.find? c | throw m!"count gate: `{c}` vanished from the environment"
    let shown := publicName env c
    let isAux := skelRoot.isPrefixOf c && (findIn skeletonExt env shown).isNone
    unless isAux || checked.contains shown do checked := checked.push shown
    let uses := ci.type.getUsedConstants ++ ((Cleap.Meta.valueOrProof? ci).map (·.getUsedConstants) |>.getD #[])
    if uses.contains ``Logic.free then
      -- An auxiliary (a matcher) is reported as the definition it belongs to.
      let owner := if isAux then publicName env (c.getPrefix) else shown
      unless frees.contains owner do frees := frees.push owner
    for u in uses do
      if seen.contains u then continue
      seen := seen.insert u
      if entersWalk env u then
        todo := todo.push u
      else if u != ``Logic.free && !isLeanConst env u && reachesFree env u then
        -- A plain definition that hides a `free` is reported by its own name.
        unless frees.contains u do frees := frees.push u
  return { passed := frees.isEmpty, frees, checked }

/-- The record of `q`, computed and recorded at the first request (M4). -/
def gateRecord (q : Name) : CoreM GateRecord := do
  if let some r := findIn countGateExt (← getEnv) q then return r
  match checkSource (← getEnv) q with
  | .ok r =>
    modifyEnv fun env => countGateExt.addEntry env (q, r)
    return r
  | .error msg => throwError msg

/-- The refusal message (R3–R5). -/
def refusal (q : Name) (r : GateRecord) : MessageData :=
  let where_ := r.frees.toList.map fun f =>
    if f == q then m!"`free` occurs in `{f}`" else m!"`free` occurs in `{f}`, a definition `{q}` calls"
  m!"count gate: `{q}` is refused: {MessageData.joinSep where_ "; "}. A counted capsule needs a \
    query whose source, and the source of every tier 1 definition it calls, has no `free`, \
    used or not (TASK-C2c M3)"

/-- Resolves the name of a logic definition. Its public name is not a constant (Surface), so the
lift `q.L` is resolved and `L` dropped. -/
def resolveQuery (id : Syntax) : CoreM Name := do
  let lid := mkIdentFrom id (id.getId ++ `L)
  let l ← realizeGlobalConstNoOverloadWithInfo lid
  unless l.isStr && l.getString! == "L" do
    throwErrorAt id "count gate: `{id.getId}` is not a logic definition"
  return l.getPrefix

/-- The private constructor of `KicsLean.CountGate`. -/
def gateCtor : MetaM Name := do
  let some (.inductInfo { ctors := [ctor], .. }) := (← getEnv).find? ``KicsLean.CountGate
    | throwError "count gate: `KicsLean.CountGate` is not a structure"
  return ctor

/-- The law for counts of a lifted type (step C6.1, doc/TASK-C6.md K1), at the `Normalize` instance
that resolution finds. Refused by a message that names the row `counting` of the owners' contract. -/
def requireOpenSteps (q : Name) (lift : Expr) : MetaM Unit := do
  if (← synthInstance? (← mkAppOptM ``KicsLean.OpenSteps #[lift, none])).isSome then return
  throwError m!"count gate: `{q}` is refused: its result type `{lift}` has no instance of \
    `KicsLean.OpenSteps`, the law of the row `counting` in the owners' contract \
    (Cleap/Std/Contract.lean). Without it a search may report one path twice. The owner of a type \
    `T` that is connected to a reference type provides it by \
    `instance : KicsLean.OpenSteps T.L := KicsLean.Transport.openSteps T.L.refMaps`"

/-- `count_gate q := h` declares `q.countGate` (see the module doc). -/
syntax (name := countGateCmd) "count_gate " ident (" for " term:max)? " := " term : command

@[command_elab countGateCmd]
def elabCountGate : CommandElab := fun stx => Atomic.atomically do
  let q ← liftCoreM <| resolveQuery stx[1]
  let r ← liftCoreM <| gateRecord q
  unless r.passed do throwErrorAt stx[1] (refusal q r)
  let declName := q ++ `countGate
  let pStx? : Option Syntax := if stx[2].isNone then none else some stx[2][1]
  let hStx := stx[4]
  liftTermElabM do
    -- The program `P`, over the parameters `xs` of the bundle's type.
    let (lparams, pType, mkP) ← match pStx? with
      | some pStx =>
        let P ← elabTerm pStx none
        synthesizeSyntheticMVarsNoPostponing
        let P ← instantiateMVars P
        if P.hasFVar || P.hasMVar then
          throwErrorAt pStx "count gate: the bundle must be a closed term"
        let some prog ← programOf q
          | throwErrorAt pStx "count gate: `{q}` has parameters; gate its generated bundle `{q}.R`"
        let run ← mkAppM ``KicsLean.Refining.run #[P]
        unless ← isDefEq run prog do
          throwErrorAt pStx "count gate: the bundle{indentExpr P}\nis not a bundle of `{q}`: its \
            run is not definitionally{indentExpr prog}"
        pure (([] : List Name), ← inferType P, fun (_ : Array Expr) => P)
      | none =>
        let rName := q ++ `R
        let some ci := (← getEnv).find? rName
          | throwErrorAt stx[1] "count gate: `{q}` has no generated bundle `{rName}`; use \
              `count_gate {q} for P := h` with a bundle whose run is `{q}`'s program"
        -- Only the generator's own bundle is trusted by name (Codex on PR 66): a user
        -- declaration that happens to be called `q.R` is not.
        unless (generatedProofExt.getState (← getEnv)).contains rName do
          throwErrorAt stx[1] "count gate: `{rName}` was not generated for `{q}`; use \
              `count_gate {q} for P := h`, which checks the bundle's run"
        let c := Lean.mkConst rName (ci.levelParams.map Level.param)
        pure (ci.levelParams, ci.type, fun xs => mkAppN c xs)
    let ctor ← gateCtor
    let (hType, gType, progFn) ← forallTelescope pType fun xs body => do
      let P := mkP xs
      let some lift := (← whnfR body).getAppArgs[0]?
        | throwErrorAt stx[1] "count gate: `{q}` has no lifted result type"
      requireOpenSteps q lift
      let hT ← mkAppM ``KicsLean.HoleFreeRuns #[P]
      let gT ← mkAppM ``KicsLean.CountGate #[P]
      return (← mkForallFVars xs hT, ← mkForallFVars xs gT, ← mkLambdaFVars xs P)
    let mkVal := fun (h : Expr) => forallTelescope hType fun ys _ => do
      -- `CountGate.mk`'s last field, the law for counts, is found by resolution.
      let mk ← mkAppOptM ctor #[none, none, none, none, mkP ys, mkAppN h ys]
      let .forallE _ law _ _ ← whnfR (← inferType mk)
        | throwError "count gate: `{ctor}` has no field for the law of counts"
      mkLambdaFVars ys (mkApp mk (← synthInstance law))
    let h ← elabTermEnsuringType hStx hType
    synthesizeSyntheticMVarsNoPostponing
    let h ← instantiateMVars h
    if h.hasMVar then throwErrorAt hStx "count gate: the proof has unsolved holes"
    let val ← instantiateMVars (← mkVal h)
    let gType ← instantiateMVars gType
    addDecl <| .thmDecl { name := declName, levelParams := lparams, type := gType, value := val }
    modifyEnv fun env => gateDeclExt.addEntry env (q, declName)
    modifyEnv fun env => gateProgExt.addEntry env (declName, progFn)

/-- `#count_gate q`: the count gate as a capability row (M4: checked by the generator). -/
syntax (name := countGateReport) "#count_gate " ident : command

@[command_elab countGateReport]
def elabCountGateReport : CommandElab := fun stx => do
  let q ← liftCoreM <| resolveQuery stx[1]
  let r ← liftCoreM <| gateRecord q
  let env ← getEnv
  let outcome := if r.passed then
      m!"checked by the generator (a trusted metaprogram reads the source; not kernel-proved)"
    else refusal q r
  let decl := match findIn gateDeclExt env q with
    | some d => m!"declared: `{d}`"
    | none =>
      if env.contains (q ++ `R) then m!"not declared"
      else m!"not declared; `{q}` has no generated bundle `{q ++ `R}`"
  logInfo m!"{q}\n  count gate: {outcome}\n  definitions checked: {r.checked.toList}\n  gate: {decl}"

/-- Whether `c` is `KicsLean.CountGate` or one of its constants (constructor, projection,
recursor), whatever their privacy. -/
def isGateConst (c : Name) : Bool :=
  (privateToUserName? c |>.getD c) |> fun u => u == ``KicsLean.CountGate || (``KicsLean.CountGate).isPrefixOf u

/-- The gate-taking constants of the library: for each constant of `KicsLean.CapsuleCount` with
a binder `g : CountGate P`, the positions of `P` and `g` among its arguments. -/
def gateConsumers : MetaM (Array (Name × Nat × Nat)) := do
  let env ← getEnv
  let some home := env.getModuleIdx? `KicsLean.CapsuleCount
    | throwError "count gate: `KicsLean.CapsuleCount` is not imported"
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless env.getModuleIdxFor? n == some home do continue
    if isGateConst n then continue
    let pos ← forallTelescope ci.type fun xs _ => do
      let mut r : Option (Nat × Nat) := none
      for i in [0:xs.size] do
        let t ← inferType xs[i]!
        if t.isAppOf ``KicsLean.CountGate then
          if let some j := xs.findIdx? (· == t.appArg!) then r := r <|> some (j, i)
      return r
    if let some (j, i) := pos then out := out.push (n, j, i)
  return out

/-- Whether the application `e` of a gate-taking constant (program at `j`, gate at `i`) uses a
gate declared by `count_gate` at that gate's own program. An application too short to have a
gate, or one whose gate is anything but a declared gate, fails. -/
def consumesOwnGate (env : Environment) (e : Expr) (j i : Nat) : Bool :=
  let args := e.getAppArgs
  if h : i < args.size then
    let g := args[i].consumeMData
    let P := args[j]!.consumeMData
    match g.getAppFn with
    | .const d _ => match findIn gateProgExt env d with
      | some prog => (prog.beta g.getAppArgs).headBeta == P.headBeta
      | none => false
    | _ => false
  else false

/-- Declarations outside the library that use a gate-taking constant with a gate that is not
its program's own (Codex on PR 66: `capsuleCounted unusedFree.R unused.countGate` type-checks by
definitional equality and mentions no `CountGate` constant). -/
def gateMisuses (consumers : Array (Name × Nat × Nat)) (ci : ConstantInfo) : MetaM Bool := do
  let env ← getEnv
  -- A walk over maximal applications (an application's function prefixes are not visited, so
  -- `capsuleCounted P` inside `capsuleCounted P g k` is not mistaken for a short application).
  let rec visit (fuel : Nat) (e : Expr) : StateM (Std.HashSet Expr) Bool := do
    match fuel with
    | 0 => return true
    | fuel + 1 =>
      if (← get).contains e then return false
      modify (·.insert e)
      match e with
      | .app .. =>
        let fn := e.getAppFn
        if let .const c _ := fn then
          if let some (_, j, i) := consumers.find? (·.1 == c) then
            if !consumesOwnGate env e j i then return true
        for a in e.getAppArgs do
          if ← visit fuel a then return true
        if fn.isConst then return false
        visit fuel fn
      | .lam _ t b _ | .forallE _ t b _ => return (← visit fuel t) || (← visit fuel b)
      | .letE _ t v b _ => return (← visit fuel t) || (← visit fuel v) || (← visit fuel b)
      | .mdata _ b => visit fuel b
      | .proj _ _ b => visit fuel b
      | .const c _ => return consumers.any (·.1 == c)
      | _ => return false
  let run (e : Expr) : Bool := (visit 10000 e |>.run' {}).run
  return run ci.type || ((Cleap.Meta.valueOrProof? ci).map run |>.getD false)

/-- **The gate audit** (Fable's review): every declaration outside `KicsLean.CapsuleCount` that
mentions the gate at all, in its type or value, and is not declared by `count_gate`. Mentions,
not only the constructor: a gate of `unused.R` is a gate of `unusedFree.R` by definitional
equality, and a transport or an ascription mentions the gate's type. A declaration that wraps
the name is itself listed, so aliasing doesn't hide one. -/
def gateBypasses : MetaM (Array Name) := do
  let env ← getEnv
  let consumers ← gateConsumers
  let declared := (gateDeclExt.getState env).toList.map (·.2)
  let home := `KicsLean.CapsuleCount
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    let mod? := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    if let some m := mod? then
      if isLeanModule m || m == home then continue
    if declared.contains n then continue
    let uses := ci.type.getUsedConstants ++ ((Cleap.Meta.valueOrProof? ci).map (·.getUsedConstants) |>.getD #[])
    if uses.any isGateConst then out := out.push n
    else if consumers.any (fun (c, _, _) => uses.contains c) then
      if ← gateMisuses consumers ci then out := out.push n
  return out.qsort (·.toString < ·.toString)

/-- `#count_gate_audit`: the gates declared by `count_gate`, and every bypass. -/
syntax (name := countGateAudit) "#count_gate_audit" : command

@[command_elab countGateAudit]
def elabCountGateAudit : CommandElab := fun _ => do
  let bypasses ← liftTermElabM gateBypasses
  let n := (gateDeclExt.getState (← getEnv)).size
  -- What this run checked, for the coverage check (step E6.1, doc/TASK-E6.md Q1): every declared
  -- gate in this environment, whose uses the walk above has read. Pass or fail is the caller's pin.
  recordChecked .gate ((gateDeclExt.getState (← getEnv)).toList.map (·.2)).toArray
  -- The bypasses this run reports, as a snapshot: one declared later is not covered by this run.
  recordCheckedBypasses bypasses
  logInfo m!"count gate audit: {n} gates declared by `count_gate`; made without it: [{", ".intercalate (bypasses.toList.map toString)}]"

end Cleap.Meta
