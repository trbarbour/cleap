import Cleap.Bridge.REP2Alike
import Cleap.Bridge.GraphGen
library_module bridge

/-!
# Cleap.Bridge.REP2Follows: a generated query against a term that the user supplies (step REP2)

doc/TASK-REP2.md; doc/DESIGN.md D29, D42, Q22. `#logic_follows q against e as name` proves

`q.name : ∀ n, Follows (Own.outputs a) (q.L n Supply.root) e n`

for the closed query `q`, as the generator wrote it, and the term `e : Tm [] a`. Traces, places and
counts then follow by the theorems of `Cleap/Bridge/TraceGenerated.lean`. The command reads the constant
`q.L`, and the theorem is about that constant, whoever wrote it.

**How.** `follows_of_eq` leaves one equation, that `q.L` at any level and the root supply is the
translation of `e`. It has to hold by computation, with the level a variable. The kernel checks that, as it
checks any proof; this module only looks for it. No proof is kept for reuse, so no part of one can be
taken for another supply, level or environment.

**Outcomes.**
* *Proved.* The report shows the term and the labels of its choices. **They are taken as given.** The
  same generated program follows the term with its labels exchanged (`Cleap/Tests/REP2Labels.lean`), so
  the theorem says nothing about who wrote the term.
* *Not supported.* A query with arguments, a result that isn't made of bits and pairs, a normalizer that
  isn't the owners', a term with a projection or an `if`, or a generated part that isn't a literal, a
  choice or a pair, such as the function that the generator writes for a `match`.
* *No proof found.* The two have different shapes. That alone refutes nothing: a pair of choices and a
  choice of pairs can ask the same.
* *Refuted.* There is also evidence: the kernel computes that the two ask for different things after some
  number of decisions, at level 2 (`not_follows`).

A failed request says where the walk through the two values stopped, with both sides there, and adds
nothing.
-/

namespace Cleap.Bridge.REP2Follows

open Lean Meta Elab
open Cleap.Bridge.GraphGen (refuseG addGenThm atomically)
open Cleap.Meta.Messages (Report)

/-- The command's name in messages. -/
def followsCmd : Name := .mkSimple "#logic_follows"

/-- The level at which a difference is looked for. -/
def refuteLevel : Nat := 2

/-- How many decisions deep a difference is looked for. -/
def refuteDepth : Nat := 6

/-- What is known of a query and a term before anything is compared. -/
structure Compared where
  /-- `q.L`. -/
  lift : Expr
  /-- The result type of `q.L`, as written there. -/
  type : Expr
  /-- The normalizer that the client gets for it. -/
  inst : Expr
  /-- The type of the term. -/
  ty : Expr
  /-- The term. -/
  term : Expr

namespace Compared

/-- `q.L` at the level `n` and the root supply. -/
def at_ (c : Compared) (n : Expr) : Expr := mkApp2 c.lift n (mkConst ``KicsLean.Supply.root)

/-- `Follows (Own.outputs a) (q.L n Supply.root) e n`, for the client's normalizer. -/
def claim (c : Compared) (n : Expr) : Expr :=
  mkAppN (mkConst ``Cleap.Trace.Follows)
    #[c.type, c.inst, c.ty, mkApp (mkConst ``Cleap.Trace.Own.outputs) c.ty, c.at_ n, c.term, n]

/-- The translation of the term into the owners' types, at the level `n` and the root supply. -/
def translation (c : Compared) (n : Expr) : Expr :=
  mkAppN (mkConst ``Cleap.Trace.program)
    #[c.ty, mkConst ``Cleap.Trace.owners, c.term, n, mkConst ``KicsLean.Supply.root]

/-- The proof of the claim at the level `n`, if the equation holds by computation there. **The kernel is asked**,
and not `Meta.isDefEq`: that one walks a shared value again at each use, so its time doubles with each step of
`let x2 := (x1 <|> x1); let x3 := (x2 <|> x2)`, where the kernel's grows by a constant. (`addGenThm`, which
every generator uses, asks the slower one once more; measured in doc/reports/REPORT-REP2.md.) -/
def byEq? (c : Compared) (n : Expr) : MetaM (Option Expr) := do
  let t := c.at_ n
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) t (c.translation n)) do return none
  let own := mkApp (mkConst ``Cleap.Trace.Own.L) c.ty
  return some (mkAppN (mkConst ``Cleap.Trace.follows_of_eq)
    #[c.ty, c.term, n, t, mkApp2 (mkConst ``Eq.refl [1]) own t])

/-- The proof for every level, the level being a variable. -/
def prove? (c : Compared) : MetaM (Option Expr) :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do (← c.byEq? n).mapM (mkLambdaFVars #[n] ·)

/-- After how many decisions the kernel computes a difference, if it finds one. -/
def differs? (c : Compared) : MetaM (Option Nat) := do
  let n := mkNatLit refuteLevel
  let reference := mkAppN (mkConst ``Cleap.Trace.target) #[c.ty, c.term, n]
  for d in List.range (refuteDepth + 1) do
    let test := mkAppN (mkConst ``Cleap.Trace.differAt)
      #[c.type, c.inst, c.ty, mkApp (mkConst ``Cleap.Trace.Own.outputs) c.ty, c.at_ n, reference, mkNatLit d]
    if (← ofExceptKernelException (Kernel.whnf (← getEnv) {} test)).isConstOf ``Bool.true then return some d
  return none

end Compared

/-! ## Where the two part -/

/-- The two sides at a place, or the generated part that the walk has no rule for. -/
inductive Stop where
  | unsupported (path : List String) (generated : Expr)
  | mismatch (path : List String) (generated translated : Expr)

/-- A place in a value, in words, from the outside in. -/
def showPath (path : List String) : String :=
  if path.isEmpty then "at the top" else "in " ++ ", then ".intercalate path.reverse

/-- Whether `c` is the function of a `match`: the generator calls them `q.M1.L`, `q.M2.L`, … -/
def isMatchLift : Name → Bool
  | .str (.str _ m) "L" => m.startsWith "M" && m.length > 1 && (m.drop 1).all Char.isDigit
  | _ => false

/-- Whether `e` begins with a constructor of the owners' two types. -/
def ownCtor? (e : Expr) : MetaM (Option Name) := do
  let some (.ctorInfo c) := (← getEnv).find? (e.getAppFn.constName?.getD .anonymous) | return none
  return if c.induct == ``_root_.Bool.L || c.induct == ``Prod.L then some c.name else none

/-- Unfolds one definition at a time until a constructor or the function of a `match` is there. What is
returned is the last form; fuel bounds the unfolding (E10's rule). -/
def exposeF : Nat → Expr → MetaM Expr
  | 0, e => return e
  | n + 1, e => do
    let e ← whnfCore e
    if (← ownCtor? e).isSome || (e.getAppFn.constName?.map isMatchLift).getD false then return e
    match ← unfoldDefinition? e with
    | some e' => exposeF n e'
    | none => return e

/-- Walks through the two values together, constructor by constructor, to the first place where they part or
where the generated one has a part without a rule. -/
def walkF : Nat → List String → Expr → Expr → MetaM (Option Stop)
  | 0, _, _, _ => return none
  | fuel + 1, path, t, u => do
    let t ← exposeF 1000 t
    let some ct ← ownCtor? t | return some (.unsupported path t)
    let u ← whnf u
    let some cu ← ownCtor? u | return some (.mismatch path t u)
    if ct != cu then return some (.mismatch path t u)
    let ts := t.getAppArgs
    let us := u.getAppArgs
    if ct == ``Prod.L.mk then
      let k := ts.size
      if let some s ← walkF fuel ("the first field" :: path) ts[k - 2]! us[k - 2]! then return some s
      walkF fuel ("the second field" :: path) ts[k - 1]! us[k - 1]!
    else if ct == ``_root_.Bool.L.choice || ct == ``Prod.L.choice then
      let k := ts.size
      unless (← isDefEq ts[k - 3]! us[k - 3]!) && (← isDefEq ts[k - 2]! us[k - 2]!) do
        return some (.mismatch path t u)
      for j in [0, 1] do
        let j' := mkNatLit j
        if let some s ← walkF fuel (s!"alternative {j}" :: path) (mkApp ts[k - 1]! j').headBeta
          (mkApp us[k - 1]! j').headBeta then return some s
      return none
    -- A literal, a failure or a cut is as its constructor says; a hole or a guard has no counterpart.
    else return if ts.isEmpty || ct == ``Prod.L.fail || ct == ``Prod.L.cut then none else some (.unsupported path t)

/-- What stands at a place, in words: a choice by its identity and the arities of its alternatives. -/
def describe (e : Expr) : MetaM MessageData := do
  let show_ (e : Expr) : MetaM String := return (← ppExpr (← reduce e)).pretty
  let args := e.getAppArgs
  match ← ownCtor? e with
  | some ``Prod.L.mk => return m!"a pair"
  | some ``_root_.Bool.L.choice | some ``Prod.L.choice =>
    return m!"the choice {← show_ args[args.size - 3]!} with arities {← show_ args[args.size - 2]!}"
  | some c => return m!"`{c}`"
  | none => return m!"{indentExpr e}"

/-- Where the search for a proof stopped, as text. -/
def Compared.stopped (c : Compared) : MetaM (Bool × MessageData) :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    match ← walkF 100 [] (c.at_ n) (c.translation n) with
    | some (.unsupported path t) =>
      let what := match t.getAppFn.constName? with
        | some f => if isMatchLift f then m!"`{f}`, which the generator wrote for a `match`" else m!"{indentExpr t}"
        | none => m!"{indentExpr t}"
      return (true, ← addMessageContext m!"{showPath path}, the generated program has {what}")
    | some (.mismatch path t u) =>
      return (false, ← addMessageContext m!"{showPath path}, the generated program has {← describe t}, and \
        the translation of the term has {← describe u}")
    | none => return (false, m!"no difference in shape was found, and the two aren't equal by computation")

/-- Reads the request: every way in which it can be unsupported before the two are compared. -/
def readRequest (q : Name) (e : Term) : TermElabM Compared := do
  let lift ← mkConstWithFreshMVarLevels (q ++ `L)
  let unsupported {α : Type} (why : MessageData) : TermElabM α := refuseG followsCmd m!"not supported: {why}"
  let .forallE _ n (.forallE _ s type _) _ ← instantiateMVars (← inferType lift)
    | unsupported m!"`{q}` isn't the lift of a closed query"
  unless n.isConstOf ``Nat && s.isConstOf ``KicsLean.Supply && !type.isForall && !type.hasLooseBVars do
    unsupported m!"`{q}` takes arguments; only a closed query is compared with a closed term"
  let term ← Term.withoutErrToSorry do
    let ty ← mkFreshExprMVar (mkConst ``Cleap.Trace.Ty)
    let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Trace.Bind)
    let t ← Term.elabTermEnsuringType e (mkApp2 (mkConst ``Cleap.Trace.Tm) nil ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let tmTy ← whnf (← instantiateMVars (← inferType term))
  let ty ← reduce tmTy.appArg!
  if term.hasMVar || ty.hasMVar then unsupported m!"the term isn't fully determined:{indentExpr term}"
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Trace.Bind)
  unless (← whnf (mkApp3 (mkConst ``Cleap.Trace.Tm.plain) nil ty term)).isConstOf ``Bool.true do
    unsupported m!"the term has a projection or an `if`:{indentExpr term}\nThese are left to step REP3"
  unless ← isDefEq type (mkApp (mkConst ``Cleap.Trace.Own.L) ty) do
    unsupported m!"`{q}` has results of type{indentExpr type}\nand the term is of type{indentExpr ty}"
  let some inst ← synthInstance? (mkApp (mkConst ``KicsLean.Normalize) type)
    | unsupported m!"no normalizer for{indentExpr type}"
  unless ← isDefEq inst (mkApp (mkConst ``Cleap.Trace.Own.instNormalize) ty) do
    unsupported m!"the normalizer in scope for{indentExpr type}\nisn't the owners':{indentExpr inst}"
  return { lift, type, inst, ty, term }

/-- **`#logic_follows q against e as name`.** -/
def runFollows (q : Name) (e : Term) (nm : Name) : TermElabM Report := do
  let name := q ++ nm
  if (← getEnv).contains name then
    refuseG followsCmd m!"`{name}` already exists; the generator does not overwrite or reuse it"
  let c ← readRequest q e
  if let some pf ← c.prove? then
    let stmt ← withLocalDeclD `n (mkConst ``Nat) fun n => mkForallFVars #[n] (c.claim n)
    addGenThm followsCmd name stmt pf
    let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Trace.Bind)
    let labels := (← ppExpr (← reduce (mkApp3 (mkConst ``Cleap.Trace.Tm.labels) nil c.ty c.term))).pretty
    let short := m!"{followsCmd} {q}: {name}: at every level, `{q}` follows the supplied term{indentExpr c.term}\n\
      Its choices are labelled {labels}. The term and its labels are taken as given: that they are those of the \
      written program is not checked"
    return { short, long := short ++ m!"\nproved by computation, from `{``Cleap.Trace.follows_of_eq}`\n\
      added: {[name]}" }
  let (unsupported, stop) ← c.stopped
  if let some d ← c.differs? then
    refuseG followsCmd m!"refuted: `{q}` doesn't follow the supplied term{indentExpr c.term}\nThe kernel computes, \
      at level {refuteLevel}, that after {d} decision(s) the two ask for different things or end with different \
      values (`{``Cleap.Trace.not_follows}`).\nThe walk through the two values stopped here: {stop}"
  let head := if unsupported then m!"not supported" else m!"no proof found"
  refuseG followsCmd m!"{head}: {stop}\nThis refutes nothing: at level {refuteLevel} no difference was found \
    within {refuteDepth} decisions"

/-- `#logic_follows q against e as name`: the generated query `q` follows the term `e`, for every level.
`against` isn't reserved: clients may use it as a name. -/
syntax (name := logicFollows) "#logic_follows " ident &" against " term " as " ident : command

@[command_elab logicFollows]
def elabLogicFollows : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (Cleap.Meta.PairGen.queryOf stx[1])
  atomically (runFollows q ⟨stx[3]⟩ stx[5].getId)

end Cleap.Bridge.REP2Follows
