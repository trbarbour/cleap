import Cleap.Bridge.V30Equations
import Cleap.Bridge.V31Runs
import Cleap.Bridge.V31Write

/-!
# Cleap.Bridge.V31Texts: the templates as text, and the inclusion for all of them (step V31, item 4)

doc/TASK-LEAN-AFTER-476.md, V31. `equations` reads two texts for each arm that is written from names and types: the
arm, and the right side of the class's equation for it. With the templates' own functions it gives `rows`, which are
data here: the kernel evaluates `V31Runs.fits` on them (`rows_fit`), and `every_unit` is the inclusion of
`V31Runs.accepts_fill` for all seventeen. With a unit's functions, and the arms that it has, it gives the texts of
that unit; `Cleap.Bridge.V31Tests` compares those with the templates filled.

**What is proved is about these texts.** That they are the texts of the expressions is the work of `V30Equations.txt`
and of `equations`, which are programs.
-/

namespace Cleap.Bridge.V31Texts

open Lean Meta Elab Term
open Cleap.Bridge.V30Runs
open Cleap.Bridge.V31Runs
open Cleap.Bridge.V31Write (Role)
open Cleap.Meta.PairGen (asWritten)

/-- An arm and the right side of its equation, as text over names of their own. -/
structure Row where
  role : Role
  ctor : Name
  arm : Txt
  right : Txt
  /-- What the old comparison watches: the functions of the unit that it is told, and the functions among the
  equation's variables. -/
  watched : List Txt
  /-- The instances in the two. -/
  instances : List Txt
  deriving DecidableEq, Repr

/-- What the old comparison asks about a row. -/
def Row.asks (r : Row) : Asks := ⟨r.watched.contains, r.instances.contains⟩

/-! ## Reading -/

/-- The names of variables, in the order in which they are met: `v 0`, `v 1` and so on. -/
def variableName (l : Array FVarId) (x : Name) : Name :=
  match l.idxOf? ⟨x⟩ with
  | some i => .num `v i
  | none => x

/-- A text with other names for its variables, also in the types of what it binds. -/
def renamed (f : Name → Name) : Txt → Txt
  | .var n => .var (f n)
  | .app g x => .app (renamed f g) (renamed f x)
  | .lam t b => .lam (renamed f t) (renamed f b)
  | .pi t b => .pi (renamed f t) (renamed f b)
  | .letE t v b => .letE (renamed f t) (renamed f v) (renamed f b)
  | e => e

/-- **The rows of one function.** `cls` is its class of equations at the functions, up to its last parameters; `F` is
the function, and `on` the variable that it matches on; `calls` are what the old comparison is told to watch; `skip`
are the equations left out; `arms` are closed functions of the equation's variables and of the constructor's
arguments. `name` gives a function's name in the text. -/
def equations (role : Role) (cls F : Expr) (on : Nat) (calls : Array Expr) (skip : List Name)
    (arms : List (Name × Expr)) (name : Expr → Option Name) : MetaM (List Row) := do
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
        unless lhs.getAppFn == F do throwError "`{field}` is not an equation of `{F}`"
        let args := lhs.getAppArgs
        let some (c, cargs) ← constructorApp'? args[on]! | throwError "`{field}` is for no constructor"
        let [(_, arm)] := arms.filter (·.1 == c.name) | throwError "there isn't one arm for `{c.name}`"
        let arm := asWritten <| (arm.beta (args.extract 0 (on + 1) ++ cargs.extract c.numParams cargs.size)).beta
          (args.extract (on + 1) args.size)
        let right := asWritten rhs.headBeta
        let funs ← ys.filterM fun y => return (← whnf (← inferType y)).isForall
        -- the names: of the functions as they are given, and of the variables by their order
        let named (e : Expr) : Expr := e.replace fun x => (name x).map mkConst
        let vars := (collectFVars (collectFVars {} (named arm)) (named right)).fvarIds
        let text (e : Expr) : Txt := renamed (variableName vars) (V30Equations.txt (named e))
        let insts := (← V30Equations.instances V30Equations.limit arm) ++
          (← V30Equations.instances V30Equations.limit right)
        return {
          role, ctor := c.name, arm := text arm, right := text right
          watched := (calls ++ funs).toList.map text
          instances := (insts.map (renamed (variableName vars))).eraseDups }

/-- A unit's four functions as expressions. -/
structure Functions where
  L : Expr
  G : Expr
  M : Expr
  MG : Expr

def Functions.of (F : Functions) : Role → Expr
  | .L => F.L
  | .G => F.G
  | .M => F.M
  | .MG => F.MG

/-- **All rows of a unit**, given its functions and the arms of each. The class's equations are those that the old
checks have: `V20Filter.IsCaseBoolG` and `IsCaseBoolL` for the matcher, at a list for its result, and `IsFilterG` and
`IsFilterL` for the unit. The equation for the arm with calls is left out. -/
def unitRows (F : Functions) (name : Expr → Option Name) (arms : Role → MetaM (List (Name × Expr))) :
    MetaM (List Row) := do
  withLocalDeclD `α (mkSort 1) fun α => do
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``KicsLean.NonDet) α) fun inst => do
      let at_ (e : Expr) : Expr := mkApp2 e α inst
      -- the matcher's equations at lists, with KicsLean's instance for these and not one that Lean finds
      let (list, lists) := (mkApp (mkConst ``_root_.List.L) α, mkApp (mkConst ``_root_.List.L.instNonDet) α)
      let matcherG ← mkAppOptM ``V20Filter.IsCaseBoolG #[list, lists, at_ F.MG]
      let matcherL ← mkAppOptM ``V20Filter.IsCaseBoolL #[list, lists, at_ F.M, at_ F.MG]
      let levelG ← mkAppOptM ``V20Filter.IsFilterG #[α, inst, at_ F.G]
      let levelL ← mkAppM ``V20Filter.IsFilterL #[at_ F.L, at_ F.G]
      return (← equations .MG matcherG F.MG 6 #[F.MG] [] (← arms .MG) name) ++
        (← equations .M matcherL F.M 2 #[F.M, F.MG] [] (← arms .M) name) ++
        (← equations .G levelG F.G 6 #[F.G] [`cons] (← arms .G) name) ++
        (← equations .L levelL F.L 2 #[F.L, F.G] [] (← arms .L) name)

/-- The name of a unit's function in a template's text. -/
def placeholder : Role → Name
  | .L => `unit.L
  | .G => `unit.G
  | .M => `unit.M
  | .MG => `unit.MG

/-- The rows of the templates: over variables for the unit's functions. -/
def templateRows : MetaM (List Row) := do
  withLocalDeclD `L (mkConst ``V31Templates.Fuel) fun L => do
  withLocalDeclD `G (mkConst ``V31Templates.Level) fun G => do
  withLocalDeclD `M (mkConst ``V31Templates.Matcher) fun M => do
  withLocalDeclD `MG (mkConst ``V31Templates.MatcherLevel) fun MG => do
    let F : Functions := { L, G, M, MG }
    let name (e : Expr) : Option Name := ([.L, .G, .M, .MG].find? fun r => F.of r == e).map placeholder
    unitRows F name fun r => do
      let some f := V31Write.functions.find? (·.role == r) | throwError "nothing is written for a function"
      f.arms.mapM fun a => return (a.ctor, ← V33Statement.fill a.template (a.takes.toArray.map F.of))

/-! ## The rows as data -/

def quoteTxt : Txt → Expr
  | .const n u => mkApp2 (mkConst ``Txt.const) (toExpr n) (toExpr u)
  | .var n => mkApp (mkConst ``Txt.var) (toExpr n)
  | .bvar i => mkApp (mkConst ``Txt.bvar) (toExpr i)
  | .app f x => mkApp2 (mkConst ``Txt.app) (quoteTxt f) (quoteTxt x)
  | .lam t b => mkApp2 (mkConst ``Txt.lam) (quoteTxt t) (quoteTxt b)
  | .pi t b => mkApp2 (mkConst ``Txt.pi) (quoteTxt t) (quoteTxt b)
  | .letE t v b => mkApp3 (mkConst ``Txt.letE) (quoteTxt t) (quoteTxt v) (quoteTxt b)
  | .atom s => mkApp (mkConst ``Txt.atom) (toExpr s)

def quoteRole : Role → Expr
  | .L => mkConst ``Role.L
  | .G => mkConst ``Role.G
  | .M => mkConst ``Role.M
  | .MG => mkConst ``Role.MG

def quoteRow (r : Row) : MetaM Expr := do
  let list (l : List Txt) : MetaM Expr := mkListLit (mkConst ``Txt) (l.map quoteTxt)
  return mkAppN (mkConst ``Row.mk)
    #[quoteRole r.role, toExpr r.ctor, quoteTxt r.arm, quoteTxt r.right, ← list r.watched, ← list r.instances]

/-- `v31_rows%`: the templates' rows, read where this is elaborated, as a list. -/
elab "v31_rows%" : term => do mkListLit (mkConst ``Row) (← (← templateRows).mapM fun r => (quoteRow r : MetaM Expr))

/-- **The seventeen rows of the templates.** -/
def rows : List Row := v31_rows%

/-! ## The inclusion -/

/-- Every template fits its equation. The kernel evaluates it. -/
theorem rows_fit : ∀ r ∈ rows, fits r.asks r.arm r.right = true := by decide +kernel

/-- Fifteen of the templates are the equations' right sides, letter for letter. The other two are the fuel function's,
which bind what a unit may spell otherwise. -/
theorem rows_same : ((rows.filter fun r => decide (r.arm ≠ r.right)).map fun r => (r.role, r.ctor)) =
    [(.L, ``Nat.zero), (.L, ``Nat.succ)] := by decide +kernel

/-- What the old comparison leaves to convertibility for each template: one pair in all, at fuel 0. -/
theorem rows_ask : (rows.map fun r => (needs r.asks limit r.arm r.right).map (·.length)) =
    List.replicate 15 (some 0) ++ [some 1, some 0] := by decide +kernel

/-- **The inclusion for the class** (item 4): for each arm that is written from names and types, and for every unit,
the written text passes the old comparison with the class's equation. `f` holds the unit's names and `σ` its spelling
of the types; `B` and `conv` are what the comparison is told about the unit. -/
theorem every_unit {r : Row} (hr : r ∈ rows) {B : Asks} (f : Lean.Name → Lean.Name) (σ τ : Txt → Txt)
    (instances : ∀ x, B.isInst (x.fill f σ) = true → r.instances.contains x = true) (conv : Txt → Txt → Bool)
    (types : ∀ x y, Alike B x y → quiet B x y = true → conv x y = true) :
    accepts B conv limit (r.arm.fill f σ) (r.right.fill f τ) = true :=
  accepts_fill (A := r.asks) (rows_fit r hr) f σ τ instances conv types

end Cleap.Bridge.V31Texts
