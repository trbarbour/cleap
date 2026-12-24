import Cleap.Bridge.V24Checker
import Cleap.Bridge.V30Runs

/-!
# Cleap.Bridge.V30Equations: the eight equations of a unit, on its own types (step V30.1)

doc/TASK-LEAN-AFTER-451.md, V30. For a unit of refusal G3's exception, each arm beside the call arm is read three
times: as the old checks read it (`V21Exact.armOf`), as the validator reads it (`PairGen.functionArms`), and as the
class writes it (`V29Write`). `compared` says how each of the three stands to the right side of the class's equation,
which is what the old checks compare with. Everything is over the unit's own level and fuel function, with the types
that they are declared with. Nothing here is used by production.
-/

namespace Cleap.Bridge.V30Equations

open Lean Meta Elab
open Cleap.Bridge.V24Decide (Subject)
open Cleap.Bridge.V30Runs
open Cleap.Meta.PairGen (G3Function asWritten functionArms)

/-! ## Expressions as text -/

/-- An expression as the model's text. What the walk doesn't look into keeps its parts, so that two texts are one
only if the expressions are. -/
def txt : Expr → Txt
  | .const n us => .const n (toString us)
  | .fvar x => .var x.name
  | .bvar i => .bvar i
  | .app f x => .app (txt f) (txt x)
  | .lam _ t b _ => .lam (txt t) (txt b)
  | .forallE _ t b _ => .pi (txt t) (txt b)
  | .letE _ t v b _ => .letE (txt t) (txt v) (txt b)
  | .mdata _ e => txt e
  | .proj s i e => .app (.atom s!"{s}.{i}") (txt e)
  | .sort u => .atom s!"Sort {u}"
  | .lit (.natVal n) => .atom s!"{n}"
  | .lit (.strVal s) => .atom s.quote
  | .mvar m => .atom s!"?{m.name}"

/-- The limit on nesting that the old check has. -/
def limit : Nat := 200

/-- The arguments in `e` that are instances of a class, as text. The number bounds the nesting. -/
def instances : Nat → Expr → MetaM (List Txt)
  | 0, _ => throwError "nested too deeply"
  | n + 1, e => do
    match e with
    | .app .. =>
      let inArgs ← e.getAppArgs.toList.mapM fun a => do
        let own := if (← isClass? (← inferType a)).isSome then [txt a] else []
        return own ++ (← instances n a)
      return (← instances n e.getAppFn) ++ inArgs.flatten
    | .lam x t b i => withLocalDecl x i t fun x => instances n (b.instantiate1 x)
    | .mdata _ e => instances n e
    | _ => return []

/-- **What `V21Exact.sameRuns` leaves to convertibility**, found on expressions: the pairs of `V30Runs.needs`, each as
text with Lean's answer. `under` are the binders that were opened on the way: Lean is asked with them in scope, and
in the text they are bound again. `none` where the walk refuses by itself. -/
def pairs (watch : Array Expr) : Nat → (under : Array Expr) → (a b : Expr) →
    MetaM (Option (List ((Txt × Txt) × Bool)))
  | 0, _, _, _ => return none
  | n + 1, under, a, b => do
    let (a, b) := (a.consumeMData, b.consumeMData)
    if a == b then return some []
    if !V21Exact.mentionsAny watch a && !V21Exact.mentionsAny watch b then
      return some [((txt (a.abstract under), txt (b.abstract under)), ← isDefEq a b)]
    match a, b with
    | .app .., .app .. =>
      let f := a.getAppFn
      unless (f.isConst || f.isFVar) && f == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do return none
      let mut all := []
      for x in a.getAppArgs, y in b.getAppArgs do
        if (← isClass? (← inferType x)).isSome then
          unless x == y do return none
        else
          let some l ← pairs watch n under x y | return none
          all := all ++ l
      return some all
    | .lam x t c _, .lam _ _ d _ =>
      withLocalDeclD x t fun x => pairs watch n (under.push x) (c.instantiate1 x) (d.instantiate1 x)
    | _, _ => return none

/-! ## The equations -/

/-- One equation of a unit, with the arm in it read three times. The expressions are over the equation's own
variables. -/
structure Row where
  /-- The function whose equation it is. -/
  function : Name
  /-- What its arm runs, as the equation says: a function of the unit, or a variable that it was given. -/
  target : Option String
  /-- The variable that the function matches on, and the constructor. -/
  on : Nat
  constructor : Name
  /-- What the old check compares as written. -/
  watch : Array Expr
  /-- The arm, as the old check reads it, as the validator does, and as it is written. -/
  old : Expr
  read : Expr
  written : Expr
  /-- The equation's right side. -/
  right : Expr

/-- The walk of `sameRuns` on two arms, as the model has it. -/
def Row.asks (r : Row) (a b : Expr) : MetaM Asks := do
  let watched := r.watch.map txt
  let insts := (← instances limit a) ++ (← instances limit b)
  return { watched := watched.contains, isInst := insts.contains }

/-- The rows of one function: `cls` is its class of equations, `skip` those left out. `written` is what was written
for it. The variables of the equations are fixed for `k`, equation by equation. -/
def rows {β : Type} (cls : Expr) (calls : Array Name) (written : G3Function) (skip : List Name)
    (k : Row → MetaM β) : MetaM (List β) := do
  let F := written.name
  let some eqDef ← getUnfoldEqnFor? F (nonRec := true) | throwError "`{F}` has no unfolding equation"
  let arity ← forallTelescope (← inferType (← mkConstWithLevelParams eqDef)) fun xs _ => return xs.size
  let (on, read) ← functionArms F fun xs c ys arm => return (c, ← mkLambdaFVars (xs ++ ys) arm)
  let .const S us := cls.getAppFn | throwError "no class"
  let some info := getStructureInfo? (← getEnv) S | throwError "no class"
  let ctor := getStructureCtor (← getEnv) S
  let type ← instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams us) cls.getAppArgs
  forallTelescope type fun xs _ => do
    let fields := xs.extract (xs.size - info.fieldNames.size) xs.size
    ((info.fieldNames.zip fields).filter (!skip.contains ·.1)).toList.mapM fun (field, x) => do
      forallTelescope (← inferType x) fun ys b => do
        let some (_, lhs, rhs) := b.eq? | throwError "`{field}` is not an equation"
        let lhs := lhs.headBeta
        let args := lhs.getAppArgs
        let some (c, cargs) ← constructorApp'? args[on]! | throwError "`{field}` is for no constructor"
        let fields := cargs.extract c.numParams cargs.size
        -- an arm that is a closed function of the equation's variables and the constructor's arguments
        let at_ (arm : Expr) : Expr :=
          asWritten <| (arm.beta (args.extract 0 arity ++ fields)).beta (args.extract arity args.size)
        let one (l : List (Name × Expr)) : MetaM Expr := do
          let [(_, e)] := l.filter (·.1 == c.name) | throwError "`{F}` hasn't one arm for `{c.name}`"
          return at_ e
        let old ← match ← V21Exact.armOf lhs with
          | .ok e => pure (asWritten e)
          | .error why => throwError why
        let funs ← ys.filterM fun y => return (← whnf (← inferType y)).isForall
        let right := asWritten rhs.headBeta
        let watch := calls.map (mkConst ·) ++ funs
        let target ← (right.find? watch.contains).mapM fun
          | .fvar x => return s!"its variable {← x.getUserName}"
          | e => return s!"{e.constName!}"
        k { function := F, target, on, constructor := c.name, watch
            old, read := ← one read.toList, written := ← one written.arms, right }

/-- The eight equations of a unit beside the one for the arm with calls: six of its level, and two of its fuel
function. -/
def unitRows {β : Type} (u : Subject) (k : Row → MetaM β) : MetaM (List β) := withoutModifyingEnv do
  let (G, L) := (u.G, u.unit ++ `L)
  let level ← (V29Write.levelArms G).run'
  let fuel ← (V29Write.fuelArms L G).run'
  let six ← withLocalDeclD `α (mkSort 1) fun α => do
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``KicsLean.NonDet) α) fun inst => do
      rows (← mkAppOptM ``V20Filter.IsFilterG #[α, inst, mkApp2 (mkConst G) α inst]) #[G] level [`cons] k
  let two ← forallBoundedTelescope (← inferType (mkConst L)) (some 2) fun lead _ => do
    rows (← mkAppM ``V20Filter.IsFilterL #[mkAppN (mkConst L) lead, mkAppN (mkConst G) lead]) #[L, G] fuel [] k
  return six ++ two

/-! ## How they stand to each other -/

/-- **How the written arm stands to the right side of the class's equation.** -/
inductive Relation where
  /-- One expression. -/
  | same
  /-- One but for the types of some binders, all in functions that mention nothing watched or that the old check
  walks: `asked` pairs are left to convertibility, and Lean converts each. -/
  | types (asked : Nat)
  /-- The old check accepts it otherwise, or refuses it. -/
  | other (accepted : Bool)
  deriving DecidableEq

def Relation.text : Relation → String
  | .same => "the same expression"
  | .types 0 => "the same but for types of binders that aren't compared"
  | .types n => s!"the same but for types of binders; {n} pair{if n == 1 then "" else "s"} to convert"
  | .other b => s!"another text, which the old check {if b then "accepts" else "refuses"}"

/-- **Whether the old check accepts arm `a` for `b`, and how many pairs it leaves to Lean.** It is asked itself, and so
is its model, on the same two. An error where they part: the model has to ask for the very pairs that the walk over
expressions finds, in their order, and with Lean's answers to these it has to accept exactly if `sameRuns` does. -/
def Row.oldCheck (r : Row) (a b : Expr) : MetaM (Bool × Option Nat) := do
  let real ← V21Exact.sameRuns r.watch limit a b
  let left ← pairs r.watch limit #[] a b
  let asks ← r.asks a b
  let model := needs asks limit (txt a) (txt b)
  unless left.map (·.map (·.1)) == model do throwError "the model asks for other pairs"
  let conv (x y : Txt) : Bool := (left.getD []).any fun (p, yes) => p == (x, y) && yes
  unless accepts asks conv limit (txt a) (txt b) == real do throwError "the model answers otherwise than the old check"
  return (real, left.map (·.length))

/-- The relation of a row. -/
def Row.relation (r : Row) : MetaM Relation := do
  let (real, asked) ← r.oldCheck r.written r.right
  if r.written == r.right then return .same
  if real && alike (A := ← r.asks r.written r.right) (txt r.written) (txt r.right) then return .types (asked.getD 0)
  return .other real

/-- **One line for a row** (V30.1), where the unit's arm is the written one: what is matched, on what, what is
called, and how the written arm stands to the equation. Where the arm isn't the written one it says that. -/
def Row.line (r : Row) : MetaM String := do
  let readers := if r.old == r.read then "" else "; THE TWO READINGS DIFFER"
  let arm := if r.read == r.written then "" else "; not the written arm"
  let accepted := if (← r.oldCheck r.old r.right).1 then "" else "; the old check refuses it"
  let target := (r.target.map fun t => s!", runs {t}").getD ""
  return s!"  {r.function}, on variable {r.on}, {r.constructor}{target}: {(← r.relation).text}{readers}{arm}{accepted}"

def table (u : Subject) : MetaM String := do
  return "\n".intercalate (s!"{u.unit}" :: (← unitRows u Row.line))

end Cleap.Bridge.V30Equations
