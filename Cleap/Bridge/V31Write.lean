import Cleap.Bridge.V24Checker
import Cleap.Bridge.V31Templates

/-!
# Cleap.Bridge.V31Write: a unit written from the templates (step V31, item 2)

doc/TASK-LEAN-AFTER-476.md, V31. `write` gives what `V29Write.write` gives, and elaborates nothing: it takes the
values of the definitions of `Cleap.Bridge.V31Templates` and puts constants, types and numbers in the places of their
parameters. So nothing that is in scope where it runs can change what a form of the class means. Test-only:
production has the writer of step V29.

**What it is given.** The names of the unit's functions. The spelling of the types that the unit's two functions
declare for a supply, a predicate and a list (`Spelling`): these stand at binders of the fuel function's arms, and
nothing there runs. The term and the table of the arm with calls. `inputs` lists what a template's text holds beside
its parameters.
-/

namespace Cleap.Bridge.V31Write

open Lean Meta
open Cleap.Bridge.V23Term
open Cleap.Bridge.V24Decide (Subject)
open Cleap.Meta.PairGen (G3Function G3Written asWritten)

/-- The module whose definitions are the templates. -/
def home : Name := `Cleap.Bridge.V31Templates

/-- The templates' module by name; its namespace is the same. -/
def named (n : Name) : Name := home ++ n

/-- **The value of a template**: of a definition of that module and of no other, without universe parameters. -/
def template (n : Name) : MetaM Expr := do
  let env ← getEnv
  let some (.defnInfo ci) := env.find? n | throwError "there is no template `{n}`"
  unless (env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?) == some home do
    throwError "`{n}` is not a definition of `{home}`"
  unless ci.levelParams.isEmpty do throwError "the template `{n}` has universe parameters"
  return ci.value

/-- A template at its first parameters. There are at least so many. -/
def fill (n : Name) (args : Array Expr) : MetaM Expr := do
  let e ← template n
  unless args.size ≤ e.getNumHeadLambdas do throwError "`{n}` has fewer parameters than {args.size}"
  return e.beta args

/-! ## The spelling of types -/

/-- A type as a unit spells it: a closed function of the element type. -/
structure Spelling where
  supply : Expr
  pred : Expr
  list : Expr
  deriving BEq

/-- The spelling in a type that takes a supply, a predicate and a list. They may mention `α`, and nothing else that is
bound around them. -/
def spellingOf (α : Expr) (ty : Expr) : MetaM Spelling := do
  let one (what : String) (ty : Expr) : MetaM (Expr × Expr) := do
    let .forallE _ d b _ := ty.consumeMData.headBeta | throwError "the type `{ty}` takes no {what}"
    let f ← mkLambdaFVars #[α] d
    if f.hasFVar || f.hasLooseBVars then throwError "the type of the {what} depends on more than the element type"
    if b.hasLooseBVars then throwError "a type depends on the {what}"
    return (f, b)
  let (supply, ty) ← one "supply" ty
  let (pred, ty) ← one "predicate" ty
  return { supply, pred, list := (← one "list" ty).1 }

/-- As the fuel function `L` declares the types of its arguments. -/
def ownSpelling (L : Name) : MetaM Spelling := do
  forallBoundedTelescope (← getConstInfo L).type (some 3) fun xs ty => do
    let #[α, _, _] := xs | throwError "`{L}` doesn't take an element type, its class and a number"
    spellingOf α ty

/-- As the level `G` declares the types of the arguments of the level below. -/
def belowSpelling (G : Name) : MetaM Spelling := do
  forallBoundedTelescope (← getConstInfo G).type (some 3) fun xs _ => do
    let #[α, _, k] := xs | throwError "`{G}` doesn't take an element type, its class and the level below"
    spellingOf α (← inferType k)

/-- Puts spellings in the places of the templates' own names for the types. -/
def respell (own below : Spelling) (e : Expr) : Expr :=
  e.replace fun
    | .app (.const c _) a =>
      let to : Option Expr :=
        if c == ``V31Templates.OwnSupply then some own.supply else if c == ``V31Templates.OwnPred then some own.pred
        else if c == ``V31Templates.OwnList then some own.list
        else if c == ``V31Templates.BelowSupply then some below.supply
        else if c == ``V31Templates.BelowPred then some below.pred
        else if c == ``V31Templates.BelowList then some below.list else none
      to.map (·.beta #[a])
    | _ => none

/-! ## The functions of a unit -/

/-- The functions of a unit, by name. They are all that a template's first parameters can be. -/
structure Names where
  L : Name
  G : Name
  M : Name
  MG : Name

/-- The names of a unit's functions, as `V29Write.write` derives them. -/
def namesOf (u : Subject) : MetaM Names := do
  let .str m "L" := u.matcher | throwError "the matcher `{u.matcher}` is not a lifted one"
  return { L := u.unit ++ `L, G := u.G, M := u.matcher, MG := m ++ `G }

/-- A function of a unit in a template. -/
inductive Role where
  | L
  | G
  | M
  | MG
  deriving DecidableEq, Repr

def Role.name (N : Names) : Role → Name
  | .L => N.L
  | .G => N.G
  | .M => N.M
  | .MG => N.MG

/-- **One arm**: the constructor, its template, and the functions that the template takes first. -/
structure Arm where
  ctor : Name
  template : Name
  takes : List Role

/-- One function of a unit: which one, the variable that it matches on, and its arms. -/
structure Function where
  role : Role
  on : Nat
  arms : List Arm

/-- **The arms that are written from names and types**: the matcher's, and the unit's own beside the arm with calls. -/
def functions : List Function := [
  { role := .MG, on := 6, arms := [
    ⟨``Bool.L.false, ``V31Templates.matcherFalse, []⟩, ⟨``Bool.L.true, ``V31Templates.matcherTrue, []⟩,
    ⟨``Bool.L.choice, ``V31Templates.matcherChoice, [.MG]⟩, ⟨``Bool.L.fail, ``V31Templates.matcherFail, []⟩,
    ⟨``Bool.L.hole, ``V31Templates.matcherHole, []⟩, ⟨``Bool.L.guard, ``V31Templates.matcherGuard, [.MG]⟩,
    ⟨``Bool.L.cut, ``V31Templates.matcherCut, []⟩] },
  { role := .M, on := 2, arms := [
    ⟨``Nat.zero, ``V31Templates.matcherZero, [.MG]⟩, ⟨``Nat.succ, ``V31Templates.matcherSucc, [.M, .MG]⟩] },
  { role := .G, on := 6, arms := [
    ⟨``List.L.nil, ``V31Templates.levelNil, []⟩, ⟨``List.L.choice, ``V31Templates.levelChoice, [.G]⟩,
    ⟨``List.L.fail, ``V31Templates.levelFail, []⟩, ⟨``List.L.hole, ``V31Templates.levelHole, []⟩,
    ⟨``List.L.guard, ``V31Templates.levelGuard, [.G]⟩, ⟨``List.L.cut, ``V31Templates.levelCut, []⟩] },
  { role := .L, on := 2, arms := [
    ⟨``Nat.zero, ``V31Templates.fuelZero, [.G]⟩, ⟨``Nat.succ, ``V31Templates.fuelSucc, [.L, .G]⟩] }]

/-- The functions of a unit, written. -/
def writeFunctions (N : Names) (own below : Spelling) : MetaM (List G3Function) :=
  functions.mapM fun f => return {
    name := f.role.name N, on := f.on
    arms := ← f.arms.mapM fun a => return (a.ctor,
      respell own below (← fill a.template (a.takes.toArray.map fun r => mkConst (r.name N)))) }

/-! ## The arm with calls -/

/-- The parts of the arm, at a unit's functions and at the arm's variables. They are closed but for these. -/
structure Parts where
  /-- The variables that the arm is a function of: the level's seven, the head and the tail. -/
  xs : Array Expr
  ty : Ty → Expr
  call : Nat → Expr
  ask : Nat → Expr
  /-- `e₁`, `e₂` and the scrutinee. -/
  select : Expr
  run : Expr

/-- `partBind` or `partDelay` at two types, with the result `c` and what follows it, `e`, a term with one more bound
variable. The template says what is bound, and that `e` follows. -/
def binding (n : Name) (T U c e : Expr) : MetaM Expr := do
  let b ← fill n #[T, U, c]
  let .lam _ _ (.letE x ty v (.app (.bvar 1) (.bvar 0)) d) _ := b | throwError "`{n}` is no binding"
  -- `ty` and `v` stand under the binder of `e`, which they don't mention
  return .letE x (ty.lowerLooseBVars 1 1) (v.lowerLooseBVars 1 1) e d

/-- **The arm of a term**, part by part. `n` is the number of binders around it, and an environment gives the number
that each entry was bound at. The operations are the table's, as in `V23Arm.emit`. -/
def arm (P : Parts) (T : V23Arm.OpTab) : {Γ Δ : Cx} → {a : Ty} → Nat → Env (fun _ => Nat) Γ →
    Env (fun _ => Nat) Δ → Tm Γ Δ a → MetaM Expr
  | _, _, _, _, _, _, .call d => return P.call d
  | _, _, _, _, _, _, .ask d => return P.ask d
  | _, _, u, n, ρ, δ, .bind (a := a) c e => do
    let c ← arm P T n ρ δ c
    binding ``V31Templates.partBind (P.ty a) (P.ty u) c (← arm P T (n + 1) (.cons (b := a) n ρ) δ e)
  | _, _, u, n, ρ, δ, .delay (a := a) c e => do
    let c ← arm P T n ρ δ c
    binding ``V31Templates.partDelay (P.ty a) (P.ty u) c (← arm P T (n + 1) ρ (.cons (b := a) n δ) e)
  | _, _, _, n, ρ, _, .read i => return .bvar (n - 1 - ρ _ i)
  | _, _, a, n, _, δ, .run i => return P.run.beta #[P.ty a, .bvar (n - 1 - δ _ i)]
  | _, _, _, n, ρ, δ, .select c e₁ e₂ => do
    return P.select.beta #[← arm P T n ρ δ e₁, ← arm P T n ρ δ e₂, ← arm P T n ρ δ c]
  | _, _, _, _, _, _, .op0 f => ofExcept (V23Arm.pick T.ops0 f)
  | _, _, _, n, ρ, δ, .op1 f x => do ofExcept (V23Arm.fill (← ofExcept (V23Arm.pick T.ops1 f)) #[← arm P T n ρ δ x])
  | _, _, _, n, ρ, δ, .op2 f x y => do
    ofExcept (V23Arm.fill (← ofExcept (V23Arm.pick T.ops2 f)) #[← arm P T n ρ δ x, ← arm P T n ρ δ y])

/-- The parts at the names of a unit's functions, over variables of the types that the templates declare. -/
def withParts {β : Type} (N : Names) (k : Parts → MetaM β) : MetaM β := do
  forallBoundedTelescope (← whnf (← inferType (← fill ``V31Templates.partCall #[mkConst N.G]))) (some 8) fun ys _ => do
    let #[α, inst, below, n, s, p, h, t] := ys | throwError "`partCall` doesn't take eight variables"
    -- the level's own list, which no part mentions
    withLocalDeclD `x (← inferType t) fun x => do
      let list ← fill ``V31Templates.typeList #[α]
      let bool ← fill ``V31Templates.typeBool #[α]
      let call ← fill ``V31Templates.partCall (#[mkConst N.G] ++ ys)
      let ask ← fill ``V31Templates.partAsk ys
      k {
        xs := #[α, inst, below, n, s, p, x, h, t]
        ty := fun | .bool => bool | .list => list
        call := fun d => call.beta #[mkNatLit d]
        ask := fun d => ask.beta #[mkNatLit d]
        select := ← fill ``V31Templates.partSelect (#[mkConst N.M] ++ ys)
        run := ← template ``V31Templates.partRun }

/-- The arm with calls, for a term and a table, as a closed function of the level's seven variables, the head and the
tail. What it asks of the two is what `V27Write.write` asks: the term is one of the class, and every operation uses
each of its results once. -/
def writeArm (N : Names) (term table : Expr) : MetaM Expr := do
  let some e := V27Write.unquoteTm term | throwError "the term handed over is not one of the class"
  withParts N fun P => do
    let #[α, inst, k, lvl, s, p, _, h, t] := P.xs | throwError "internal: nine variables"
    let some T := V27Write.unquoteOps { G := N.G, M := N.M, α, inst, k, lvl, s, p, h, t } (table.beta #[α, inst, h]) |
      throwError "the table handed over is not one of the class"
    unless T.ops0.all (V27Write.usesOnce 0) && T.ops1.all (V27Write.usesOnce 1) &&
        T.ops2.all (V27Write.usesOnce 2) do
      throwError "the table handed over has an operation that doesn't use each of its results once"
    mkLambdaFVars P.xs (← arm P T 0 .nil .nil e)

/-- **The unit, written from the templates.** -/
def write (u : Subject) (term table : Expr) : MetaM G3Written := do
  let N ← namesOf u
  return { arm := ← writeArm N term table
           functions := ← writeFunctions N (← ownSpelling N.L) (← belowSpelling N.G) }

/-! ## What the templates hold -/

/-- The templates that aren't arms, with the functions that they take first. -/
def parts : List (Name × List Role) := [
  (``V31Templates.partCall, [.G]), (``V31Templates.partAsk, []), (``V31Templates.partSelect, [.M]),
  (``V31Templates.partBind, []), (``V31Templates.partDelay, []), (``V31Templates.partRun, []),
  (``V31Templates.typeBool, []), (``V31Templates.typeList, []), (``V31Templates.Statement, [.L, .G, .M])]

/-- Every template with the functions that it takes first. -/
def templates : List (Name × List Role) :=
  (functions.flatMap fun f => f.arms.map fun a => (a.template, a.takes)) ++ parts

/-- What a template's text holds beside its parameters, as text. -/
structure Inputs where
  /-- The arguments that are instances of a class. -/
  instances : Array String := #[]
  /-- The constants that have universe arguments, with these. -/
  universes : Array String := #[]
  /-- The other constants. -/
  constants : Array String := #[]

/-- What template `n` holds. -/
def inputs (n : Name) : MetaM Inputs := do
  let found ← IO.mkRef ({} : Inputs)
  let add (l : Array String) (x : String) : Array String := if l.contains x then l else l.push x
  forEachExpr (← template n) fun e => do
    match e with
    | .const c [] => found.modify fun i => { i with constants := add i.constants s!"{c}" }
    | .const c us => found.modify fun i => { i with universes := add i.universes s!"{c}.{us}" }
    | .app _ a =>
      if (← isClass? (← inferType a)).isSome then
        let text ← if a.isFVar then pure "the variable's own" else pure s!"{← ppExpr a}"
        found.modify fun i => { i with instances := add i.instances text }
    | _ => return
  found.get

end Cleap.Bridge.V31Write
