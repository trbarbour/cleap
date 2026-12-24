import Cleap.Bridge.REP2Follows
import Cleap.Bridge.REP6Match
library_module bridge

/-!
# Cleap.Bridge.REP6Follows: a generated query with one `match` on a pair, against a supplied term (step REP6)

doc/TASK-LEAN-AFTER-451.md, REP6; doc/DESIGN.md D29, D42, Q22. Experimental, beside `#logic_follows` (step REP2),
which stays as it is. `#logic_follows_match q against e as name` proves

`q.name : ∀ n, Follows (Own.outputs a) (q.L n Supply.root) e n`

for a closed query `q` with at most one `match`, on a known pair of bits, whose only arm returns a bound field.

**How.** The generator writes a function `q.M1.L` for the `match`, and `q.L` applies it to a level, the arm and the
pair. The command reads this application, and sees which field the arm returns. Then it proves two theorems:
* `q.name.reads`, the helper: at every level the function with this arm satisfies the five equations of `Reads`. By
  computation at zero and at a successor.
* `q.name`, by `follows_of_match`: `q.L` is the translation of `e` in which this function stands for the projection.
  One equation, which the kernel computes with the level a variable.
A query without a `match` takes the path of `#logic_follows`, with no helper; projections are allowed there too.

**Outcomes.** *Proved*. *Refuted*: the kernel computes a difference at level 2. *Not supported*: arguments, another
result type or normalizer, an `if` in the term, more than one `match`, a `match` on something else, an arm that returns
anything but a bound field. *No proof found*: none of these; it says how far a difference was looked for. A failed
request adds nothing, the helper included.
-/

namespace Cleap.Bridge.REP6Follows

open Lean Meta Elab
open Cleap.Trace Cleap.Trace.Demand
open Cleap.Bridge.GraphGen (refuseG addGenThm addGenClaim atomically)
open Cleap.Bridge.REP2Follows (Compared refuteLevel refuteDepth describe)
open Cleap.Meta.Messages (Report)

/-- The command's name in messages. -/
def matchCmd : Name := .mkSimple "#logic_follows_match"

def unsupported {α : Type} (why : MessageData) : TermElabM α := refuseG matchCmd m!"not supported: {why}"

/-! ## The request -/

/-- Reads the request, as `REP2Follows.readRequest` does, but lets projections pass. -/
def readRequest (q : Name) (e : Term) : TermElabM Compared := do
  let lift ← mkConstWithFreshMVarLevels (q ++ `L)
  let .forallE _ n (.forallE _ s type _) _ ← instantiateMVars (← inferType lift)
    | unsupported m!"`{q}` isn't the lift of a closed query with a choice; without one a lift takes no supply"
  unless n.isConstOf ``Nat && s.isConstOf ``KicsLean.Supply && !type.isForall && !type.hasLooseBVars do
    unsupported m!"`{q}` takes arguments; only a closed query is compared with a closed term"
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Trace.Bind)
  let term ← Term.withoutErrToSorry do
    let ty ← mkFreshExprMVar (mkConst ``Ty)
    let t ← Term.elabTermEnsuringType e (mkApp2 (mkConst ``Tm) nil ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let tmTy ← whnf (← instantiateMVars (← inferType term))
  let ty ← reduce tmTy.appArg!
  if term.hasMVar || ty.hasMVar then unsupported m!"the term isn't fully determined:{indentExpr term}"
  unless (← whnf (mkApp3 (mkConst ``Tm.noIte) nil ty term)).isConstOf ``Bool.true do
    unsupported m!"the term has an `if`:{indentExpr term}"
  unless ← isDefEq type (mkApp (mkConst ``Own.L) ty) do
    unsupported m!"`{q}` has results of type{indentExpr type}\nand the term is of type{indentExpr ty}"
  let some inst ← synthInstance? (mkApp (mkConst ``KicsLean.Normalize) type)
    | unsupported m!"no normalizer for{indentExpr type}"
  unless ← isDefEq inst (mkApp (mkConst ``Own.instNormalize) ty) do
    unsupported m!"the normalizer in scope for{indentExpr type}\nisn't the owners':{indentExpr inst}"
  return { lift, type, inst, ty, term }

/-! ## The generated `match` -/

/-- Which field a `match` returns. -/
inductive Side where
  | first | second

def Side.text : Side → String
  | .first => "first"
  | .second => "second"

/-- A generated `match` as the query uses it: `n ↦ q.M1.L n arm`, and the field that it returns. -/
structure Found where
  /-- The function that the generator wrote. -/
  fn : Name
  /-- The function at each level, with the arm that the query passes. -/
  at_ : Expr
  side : Side

/-- Reads the one `match` of `q`, if it has any. What isn't in the supported form is refused with what is there. -/
def findMatch? (q : Name) (c : Compared) : TermElabM (Option Found) := do
  let env ← getEnv
  let fn := q ++ `M1.L
  unless env.contains fn do return none
  if env.contains (q ++ `M2.L) then
    unsupported m!"`{q}` has more than one `match`; one is taken here"
  let bit := mkConst ``_root_.Bool.L
  let pair := mkApp2 (mkConst ``Prod.L) bit bit
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let some value ← unfoldDefinition? (c.at_ n) | unsupported m!"`{q ++ `L}` has no definition to read"
    -- Outermost first, so this is the whole application.
    let some use := value.headBeta.find? fun e => e.isApp && e.getAppFn.isConstOf fn
      | unsupported m!"`{fn}` isn't applied in `{q ++ `L}`"
    let #[level, arm, _] := use.getAppArgs
      | unsupported m!"`{fn}` doesn't have one arm; only a `match` with a single arm is taken"
    unless level == n && !arm.hasLooseBVars do
      unsupported m!"the arm of `{fn}` uses names from outside the `match`"
    let head := mkApp2 use.getAppFn n arm
    let .forallE _ dom cod _ ← whnf (← inferType head) | unsupported m!"`{fn}` isn't a function of the matched value"
    unless (← isDefEq dom pair) && (← isDefEq cod bit) do
      unsupported m!"`{fn}` takes{indentExpr dom}\nto{indentExpr cod}\nOnly a `match` on a pair of bits that returns \
        one of them is taken"
    let at_ ← mkLambdaFVars #[n] head
    withLocalDeclD `x bit fun x => withLocalDeclD `y bit fun y => do
      let r ← whnf (mkApp (mkApp2 use.getAppFn (mkNatLit 0) arm) (mkApp4 (mkConst ``Prod.L.mk) bit bit x y))
      if r == x then return some { fn, at_, side := .first }
      if r == y then return some { fn, at_, side := .second }
      unsupported m!"the arm of `{fn}` doesn't return a bound field, but{indentExpr r}"

/-- The helper: the five equations of `Reads` for the function that the generator wrote, at every level. -/
def addReads (f : Found) (name : Name) : TermElabM Unit := do
  let m ← Term.exprToSyntax f.at_
  let stmt ← match f.side with
    | .first => `(∀ n, Reads (fun x _ => x) ($m n))
    | .second => `(∀ n, Reads (fun _ y => y) ($m n))
  addGenClaim matchCmd name stmt (← `(reads_levels
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩))

/-- The proof for every level, with the helper `reads`, if the equation of `follows_of_match` holds by computation.
The kernel is asked, as in `Compared.byEq?`. -/
def proveMatch? (c : Compared) (f : Found) (reads : Name) : MetaM (Option Expr) :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let of := match f.side with | .first => ``Matchers.ofFst | .second => ``Matchers.ofSnd
    let M := mkApp2 (mkConst of) f.at_ (mkConst reads)
    let t := c.at_ n
    let u := mkAppN (mkConst ``program)
      #[c.ty, mkApp (mkConst ``matched) M, c.term, n, mkConst ``KicsLean.Supply.root]
    unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) t u) do return none
    let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Own.L) c.ty) t
    return some (← mkLambdaFVars #[n] (mkAppN (mkConst ``follows_of_match) #[M, c.ty, c.term, n, t, refl]))

/-! ## The command -/

/-- Neither proof was found: evidence against the claim, or the account of a search that found none. -/
def refuse (c : Compared) (q : Name) (found : Option Found) : TermElabM Report := do
  let n := mkNatLit refuteLevel
  let reads := match found with
    | some f => m!"\n`{f.fn}` returns the {f.side.text} field."
    | none => m!""
  let sides := m!"At level {refuteLevel} the generated program begins with {← describe (← whnf (c.at_ n))}, and the \
    translation of the term with {← describe (← whnf (c.translation n))}.{reads}"
  if let some d ← c.differs? then
    refuseG matchCmd m!"refuted: `{q}` doesn't follow the supplied term{indentExpr c.term}\nThe kernel computes, at \
      level {refuteLevel}, that after {d} decision(s) the two ask for different things or end with different values \
      (`{``not_follows}`).\n{sides}"
  refuseG matchCmd m!"no proof found: the two aren't equal by computation. {sides}\nThis refutes nothing: at level \
    {refuteLevel} no difference was found within {refuteDepth} decisions"

/-- **`#logic_follows_match q against e as name`.** -/
def runMatch (q : Name) (e : Term) (nm : Name) : TermElabM Report := do
  let name := q ++ nm
  let reads := name ++ `reads
  for n in [name, reads] do
    if (← getEnv).contains n then
      refuseG matchCmd m!"`{n}` already exists; the generator does not overwrite or reuse it"
  let c ← readRequest q e
  let found ← findMatch? q c
  let pf? ← match found with
    | none => c.prove?
    | some f => do addReads f reads; proveMatch? c f reads
  let some pf := pf? | refuse c q found
  let stmt ← withLocalDeclD `n (mkConst ``Nat) fun n => mkForallFVars #[n] (c.claim n)
  addGenThm matchCmd name stmt pf
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Cleap.Trace.Bind)
  let labels := (← ppExpr (← reduce (mkApp3 (mkConst ``Tm.labels) nil c.ty c.term))).pretty
  let how := match found with
    | none => m!"It has no `match`, so there is no helper."
    | some f => m!"`{f.fn}` returns the {f.side.text} field at every level: `{reads}`."
  let short := m!"{matchCmd} {q}: {name}: at every level, `{q}` follows the supplied term{indentExpr c.term}\n{how}\n\
    Its choices are labelled {labels}. The term and its labels are taken as given: that they are those of the written \
    program is not checked"
  return { short, long := short ++ m!"\nadded: {if found.isSome then [reads, name] else [name]}" }

/-- `#logic_follows_match q against e as name`: the generated query `q`, with at most one `match` on a known pair of
bits, follows the term `e`, for every level. Experimental (step REP6). -/
syntax (name := logicFollowsMatch) "#logic_follows_match " ident &" against " term " as " ident : command

@[command_elab logicFollowsMatch]
def elabLogicFollowsMatch : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (Cleap.Meta.PairGen.queryOf stx[1])
  atomically (runMatch q ⟨stx[3]⟩ stx[5].getId)

end Cleap.Bridge.REP6Follows
