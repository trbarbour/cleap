import Cleap.Bridge.V23Rec
import Lean

/-!
# Cleap.Bridge.V23Arm: writing an arm from the term, and reading it back (step V23.3)

doc/TASK-V23.md W1, W7. Two pure functions on expressions, written apart from each other:

* `emit` writes the `cons` arm of a unit from its term and its table of operations: a `let` for `bind`,
  a `let` of a function of `()` for `delay`, the matcher's application for `select`, and the site of
  the step's supply for each number. It reduces nothing, shares nothing and drops nothing.
* `readArm` reads an arm back to a term and a table. It knows nothing of `emit`.

**What S5 compares.** `readArm (emit e) = e`: terms by decidable equality (`Tm`'s constructors, sites,
places and numbers of operations), and the tables by equality of expressions. Expressions are compared
before any reduction. Bindings keep their order; an unused binding stays, strict or delayed; metadata
and the names and annotations of binders are ignored; instances and universe levels are not. An
operation is numbered at its first and only place, in reading order.

**What the reader refuses.** It recognises the forms `emit` writes, and nothing by its value. A call
must be the level's at its own fuel, predicate and tail, at a literal site of the step's supply. An
operation mentions the element type, its instance, the head and its results, once each, and none under
a binder: so whatever else a body mentions is a refusal, and nothing is skipped. An operation gets
results already computed, by the types: no delayed computation reaches one.
-/

namespace Cleap.Bridge.V23Arm

open Lean
open Cleap.Bridge.V23Term

/-! ## What surrounds an arm -/

/-- The locals and constants an arm is written over. The locals are free variables. -/
structure Frame where
  G : Name
  M : Name
  α : Expr
  inst : Expr
  k : Expr
  lvl : Expr
  s : Expr
  p : Expr
  h : Expr
  t : Expr

/-- The pure operations of a term, by number: functions of the results, over the head. -/
structure OpTab where
  ops0 : Array Expr := #[]
  ops1 : Array Expr := #[]
  ops2 : Array Expr := #[]
  deriving BEq, Inhabited

/-- The type of a result. -/
def Frame.ty (F : Frame) : Ty → Expr
  | .bool => .const ``_root_.Bool.L []
  | .list => .app (.const ``_root_.List.L []) F.α

/-- `site d s`, with the literal as Lean elaborates it. -/
def Frame.site (F : Frame) (d : Nat) : Expr := mkApp2 (.const ``Cleap.Supply.site []) (mkNatLit d) F.s

/-- The recursion's call at site `d`, on the tail. -/
def Frame.call (F : Frame) (d : Nat) : Expr :=
  mkAppN (.const F.G []) #[F.α, F.inst, F.k, F.lvl, F.site d, F.p, F.t]

/-- The predicate's call at site `d`, on the head. -/
def Frame.ask (F : Frame) (d : Nat) : Expr := mkApp2 F.p (F.site d) F.h

/-! ## Showing -/

/-- The place of a name: how many were bound after it. -/
def place : {Γ : Cx} → {a : Ty} → Ix Γ a → Nat
  | _, _, .here => 0
  | _, _, .there i => place i + 1

/-- A term as one line, for messages. -/
def text : {Γ Δ : Cx} → {a : Ty} → Tm Γ Δ a → String
  | _, _, _, .call d => s!"call {d}"
  | _, _, _, .ask d => s!"ask {d}"
  | _, _, _, .bind c e => s!"bind ({text c}) ({text e})"
  | _, _, _, .delay c e => s!"delay ({text c}) ({text e})"
  | _, _, _, .read i => s!"read {place i}"
  | _, _, _, .run i => s!"run {place i}"
  | _, _, _, .select c e₁ e₂ => s!"select ({text c}) ({text e₁}) ({text e₂})"
  | _, _, _, .op0 f => s!"op0 {f}"
  | _, _, _, .op1 f x => s!"op1 {f} ({text x})"
  | _, _, _, .op2 f x y => s!"op2 {f} ({text x}) ({text y})"

/-! ## Writing -/

/-- Fills the results of an operation, given as `fun r₁ … rₙ => b`. -/
def fill (f : Expr) (args : Array Expr) : Except String Expr := go f args.size
where
  go : Expr → Nat → Except String Expr
    | b, 0 => .ok (b.instantiateRev args)
    | .lam _ _ b _, n + 1 => go b n
    | _, _ + 1 => .error "an operation of too few results"

/-- The operation of a number. -/
def pick (l : Array Expr) (f : Nat) : Except String Expr :=
  match l[f]? with
  | some x => .ok x
  | none => .error s!"no operation {f}"

/-- **The arm of a term.** `n` is the number of binders around it, and an environment gives the number
each entry was bound at. -/
def emit (F : Frame) (T : OpTab) : {Γ Δ : Cx} → {a : Ty} → Nat → Env (fun _ => Nat) Γ →
    Env (fun _ => Nat) Δ → Tm Γ Δ a → Except String Expr
  | _, _, _, _, _, _, .call d => .ok (F.call d)
  | _, _, _, _, _, _, .ask d => .ok (F.ask d)
  | _, _, _, n, ρ, δ, .bind (a := a) c e => do
    let c ← emit F T n ρ δ c
    let e ← emit F T (n + 1) (.cons (b := a) n ρ) δ e
    return .letE `r (F.ty a) c e false
  | _, _, _, n, ρ, δ, .delay (a := a) c e => do
    let c ← emit F T (n + 1) ρ δ c
    let e ← emit F T (n + 1) ρ (.cons (b := a) n δ) e
    return .letE `c (.forallE `u (.const ``Unit []) (F.ty a) .default)
      (.lam `u (.const ``Unit []) c .default) e false
  | _, _, _, n, ρ, _, .read i => .ok (.bvar (n - 1 - ρ _ i))
  | _, _, _, n, _, δ, .run i => .ok (.app (.bvar (n - 1 - δ _ i)) (.const ``Unit.unit []))
  | _, _, _, n, ρ, δ, .select c e₁ e₂ => do
    let c ← emit F T n ρ δ c
    let e₁ ← emit F T (n + 1) ρ δ e₁
    let e₂ ← emit F T (n + 1) ρ δ e₂
    let arm (e : Expr) : Expr := .lam `u (.const ``Unit []) e .default
    return mkAppN (.const F.M []) #[F.α, F.inst, F.lvl, arm e₁, arm e₂, c]
  | _, _, _, _, _, _, .op0 f => pick T.ops0 f
  | _, _, _, n, ρ, δ, .op1 f x => do fill (← pick T.ops1 f) #[← emit F T n ρ δ x]
  | _, _, _, n, ρ, δ, .op2 f x y => do fill (← pick T.ops2 f) #[← emit F T n ρ δ x, ← emit F T n ρ δ y]

/-- The arm of a closed term. -/
def Frame.emit (F : Frame) (T : OpTab) (e : Tm [] [] .list) : Except String Expr :=
  V23Arm.emit F T 0 .nil .nil e

/-! ## Reading -/

/-- What a bound variable is: a result, a delayed computation, or the argument `()` of a function. -/
inductive Entry (Γ Δ : Cx) where
  | result (a : Ty) (i : Ix Γ a)
  | delayed (a : Ty) (i : Ix Δ a)
  | unit

/-- The entry under one more bound result. -/
def Entry.weakenΓ {Γ Δ : Cx} (b : Ty) : Entry Γ Δ → Entry (b :: Γ) Δ
  | .result a i => .result a (.there i)
  | .delayed a i => .delayed a i
  | .unit => .unit

/-- The entry under one more bound delayed computation. -/
def Entry.weakenΔ {Γ Δ : Cx} (b : Ty) : Entry Γ Δ → Entry Γ (b :: Δ)
  | .result a i => .result a i
  | .delayed a i => .delayed a (.there i)
  | .unit => .unit

/-- Reading, with the operations read so far. -/
abbrev ReadM := StateT OpTab (Except MessageData)

def refuse {β : Type} (m : MessageData) : ReadM β := throw m

/-- The site of `site d s`, `d` a literal and `s` the step's supply. -/
def Frame.siteOf? (F : Frame) (e : Expr) : Option Nat :=
  match e with
  | .app (.app (.const ``Cleap.Supply.site _) d) s =>
    if s == F.s then
      match d with
      | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat _)) (.lit (.natVal n)))
          (.app (.const ``instOfNatNat _) (.lit (.natVal m))) => if n == m then some n else none
      | _ => none
    else none
  | _ => none

/-- The type of a result, from a binding's. -/
def Frame.tyOf? (F : Frame) (e : Expr) : Option Ty :=
  match e with
  | .const ``_root_.Bool.L _ => some .bool
  | .app (.const ``_root_.List.L _) a => if a == F.α then some .list else none
  | _ => none

/-- Whether a term is read as a form of its own: a binding, a variable, a call, the matcher. -/
def Frame.isForm (F : Frame) (e : Expr) : Bool :=
  match e with
  | .letE .. | .bvar _ => true
  | _ =>
    let f := e.getAppFn
    f.isBVar || f == F.p || f.isConstOf F.G || f.isConstOf F.M || f.isLambda || f.isLet

/-- Whether an operation may mention a term as it stands. -/
def Frame.inert (F : Frame) (e : Expr) : Bool :=
  !e.hasLooseBVars && !e.hasMVar && (e.find? fun x => x.isConstOf F.G || x.isConstOf F.M ||
    (x.isFVar && x != F.α && x != F.inst && x != F.h)).isNone

/-- The local that stands for the `i`-th result of an operation while it is read. -/
def hole (i : Nat) : Expr := .fvar ⟨.num `V23Arm.hole i⟩

/-- The nesting the reader follows: past it, it refuses. -/
def depthLimit : Nat := 400

/-- A delayed computation run. -/
def readRun {Γ Δ : Cx} (sc : List (Entry Γ Δ)) (a : Ty) (e : Expr) (i : Nat) (args : Array Expr) :
    ReadM (Tm Γ Δ a) :=
  match sc[i]? with
  | some (.delayed a' j) =>
    if args == #[.const ``Unit.unit []] then
      if h : a' = a then return .run (h ▸ j) else refuse m!"a delayed computation of another type"
    else refuse m!"a delayed computation run at something other than `()`: `{e}`"
  | _ => refuse m!"a bound result run as a computation: `{e}`"

mutual

/-- Reads a term of type `a`. `sc` holds the bound variables, innermost first.
A `match` on `a` stands in parentheses, so that it is a term's: it refines the result's type,
which the `match` of `do` doesn't. -/
def readTm (F : Frame) : Nat → {Γ Δ : Cx} → List (Entry Γ Δ) → (a : Ty) → Expr → ReadM (Tm Γ Δ a)
  | 0, _, _, _, _, _ => refuse m!"it nests deeper than {depthLimit} terms (an analysis limit)"
  | n + 1, _, _, sc, a, .letE _ ty v b _ => do
    match F.tyOf? ty with
    | some a' =>
      let c ← readTm F n sc a' v
      return .bind c (← readTm F n (.result a' .here :: sc.map (.weakenΓ a')) a b)
    | none =>
      let .forallE _ (.const ``Unit _) ty' _ := ty |
        refuse m!"a binding of type `{ty}`, neither a result's nor a delayed computation's"
      let some a' := F.tyOf? ty' | refuse m!"a binding of a function to `{ty'}`"
      let .lam _ (.const ``Unit _) v' _ := v |
        refuse m!"a delayed computation that isn't written as a function of `()`: `{v}`"
      let c ← readTm F n (.unit :: sc) a' v'
      return .delay c (← readTm F n (.delayed a' .here :: sc.map (.weakenΔ a')) a b)
  | _ + 1, _, _, sc, a, .bvar i =>
    match sc[i]? with
    | some (.result a' j) => if h : a' = a then return .read (h ▸ j)
        else refuse m!"a bound result of another type than its place"
    | some (.delayed ..) => refuse m!"a delayed computation read as a result"
    | _ => refuse m!"the argument `()` of a function, read as a result"
  | n + 1, _, _, sc, a, e => do
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .bvar i := f then readRun sc a e i args
    else if f == F.p then
      match args[0]?.bind F.siteOf? with
      | none => refuse m!"the predicate at a supply that isn't a literal site of the step's: `{e}`"
      | some d =>
        if e == F.ask d then
          (match a with
          | .bool => return .ask d
          | .list => refuse m!"the predicate's result in place of a list")
        else refuse m!"the predicate on something other than the head: `{e}`"
    else if f.isConstOf F.G then
      match args[4]?.bind F.siteOf? with
      | none => refuse m!"a recursive call at a supply that isn't a literal site of the step's: `{e}`"
      | some d =>
        if e == F.call d then
          (match a with
          | .list => return .call d
          | .bool => refuse m!"a recursive call in place of a Boolean")
        else
          refuse m!"a recursive call not the level's, or not at its fuel, predicate and tail: `{e}`"
    else if f.isConstOf F.M then
      (match args, a with
      | #[α, inst, lvl, c₁, c₂, d], .list => do
        unless α == F.α && inst == F.inst && lvl == F.lvl do
          refuse m!"the matcher at another type, instance or fuel: `{e}`"
        let .lam _ (.const ``Unit _) b₁ _ := c₁ |
          refuse m!"an arm that isn't written out: `{c₁}`"
        let .lam _ (.const ``Unit _) b₂ _ := c₂ |
          refuse m!"an arm that isn't written out: `{c₂}`"
        let d ← readTm F n sc .bool d
        let e₁ ← readTm F n (.unit :: sc) .list b₁
        return .select d e₁ (← readTm F n (.unit :: sc) .list b₂)
      | _, .list => refuse m!"the matcher without its six arguments: `{e}`"
      | _, .bool => refuse m!"the matcher in place of a Boolean")
    else if F.isForm e then refuse m!"a function applied where it is written: `{e}`"
    else (match a with
    | .bool => refuse m!"an operation in place of a Boolean: `{e}`"
    | .list => do
      let (e', found) ← holes F n sc e #[]
      let ty := F.ty .list
      let f := found.size.fold (fun _ _ b => .lam `r ty b .default)
        (e'.abstract ((Array.range found.size).map hole))
      match found with
      | #[] => modifyGet fun T => (.op0 T.ops0.size, { T with ops0 := T.ops0.push f })
      | #[x] => modifyGet fun T => (.op1 T.ops1.size x, { T with ops1 := T.ops1.push f })
      | #[x, y] => modifyGet fun T => (.op2 T.ops2.size x y, { T with ops2 := T.ops2.push f })
      | _ => refuse m!"an operation of {found.size} results (at most two are read): `{e}`")

/-- The operation around the results in `e`, each replaced by a local, left to right. -/
def holes (F : Frame) : Nat → {Γ Δ : Cx} → List (Entry Γ Δ) → Expr → Array (Tm Γ Δ .list) →
    ReadM (Expr × Array (Tm Γ Δ .list))
  | 0, _, _, _, _, _ => refuse m!"it nests deeper than {depthLimit} terms (an analysis limit)"
  | n + 1, _, _, sc, e, l => do
    if F.isForm e then return (hole l.size, l.push (← readTm F n sc .list e))
    if F.inert e then return (e, l)
    match e with
    | .app f a =>
      let (f, l) ← holes F n sc f l
      let (a, l) ← holes F n sc a l
      return (.app f a, l)
    | _ => refuse m!"an operation that mentions something other than the head and its results: `{e}`"

end

/-- A term without metadata, and otherwise as it stands. -/
def strip : Expr → Expr
  | .mdata _ e => strip e
  | .app f a => .app (strip f) (strip a)
  | .lam n t b i => .lam n (strip t) (strip b) i
  | .forallE n t b i => .forallE n (strip t) (strip b) i
  | .letE n t v b d => .letE n (strip t) (strip v) (strip b) d
  | .proj s i e => .proj s i (strip e)
  | e => e

/-- **The term and the operations of an arm.** -/
def Frame.read (F : Frame) (e : Expr) : Except MessageData (Tm [] [] .list × OpTab) :=
  (readTm F depthLimit [] .list (strip e)).run {}

/-! ## S5 -/

/-- What S5 finds of an arm that can be read. -/
inductive RoundTrip where
  | same
  /-- Another term is read: other occurrences. -/
  | otherTerm (read : Tm [] [] .list)
  /-- The same term, with other operations. -/
  | otherOps

/-- **S5**: whether an arm reads as a term with its table. -/
def Frame.roundTrip (F : Frame) (arm : Expr) (e : Tm [] [] .list) (T : OpTab) :
    Except MessageData RoundTrip :=
  (F.read arm).map fun (e', T') =>
    if e' = e then if T' == T then .same else .otherOps else .otherTerm e'

/-! ## The term and the operations as expressions -/

def quoteTy : Ty → Expr
  | .bool => .const ``Ty.bool []
  | .list => .const ``Ty.list []

def quoteCx : Cx → Expr
  | [] => .app (.const ``List.nil [0]) (.const ``Ty [])
  | a :: Γ => mkApp3 (.const ``List.cons [0]) (.const ``Ty []) (quoteTy a) (quoteCx Γ)

def quoteIx : {Γ : Cx} → {a : Ty} → Ix Γ a → Expr
  | _, _, .here (Γ := Γ) (a := a) => mkApp2 (.const ``Ix.here []) (quoteCx Γ) (quoteTy a)
  | _, _, .there (Γ := Γ) (a := a) (b := b) i =>
    mkApp4 (.const ``Ix.there []) (quoteCx Γ) (quoteTy a) (quoteTy b) (quoteIx i)

/-- A term as an expression. The kernel checks its type, and S4 its value. -/
def quoteTm : {Γ Δ : Cx} → {a : Ty} → Tm Γ Δ a → Expr
  | Γ, Δ, _, .call d => mkApp3 (.const ``Tm.call []) (quoteCx Γ) (quoteCx Δ) (mkNatLit d)
  | Γ, Δ, _, .ask d => mkApp3 (.const ``Tm.ask []) (quoteCx Γ) (quoteCx Δ) (mkNatLit d)
  | Γ, Δ, b, .bind (a := a) c e => mkApp6 (.const ``Tm.bind []) (quoteCx Γ) (quoteCx Δ) (quoteTy a)
      (quoteTy b) (quoteTm c) (quoteTm e)
  | Γ, Δ, b, .delay (a := a) c e => mkApp6 (.const ``Tm.delay []) (quoteCx Γ) (quoteCx Δ) (quoteTy a)
      (quoteTy b) (quoteTm c) (quoteTm e)
  | Γ, Δ, a, .read i => mkApp4 (.const ``Tm.read []) (quoteCx Γ) (quoteCx Δ) (quoteTy a) (quoteIx i)
  | Γ, Δ, a, .run i => mkApp4 (.const ``Tm.run []) (quoteCx Γ) (quoteCx Δ) (quoteTy a) (quoteIx i)
  | Γ, Δ, _, .select c e₁ e₂ => mkApp5 (.const ``Tm.select []) (quoteCx Γ) (quoteCx Δ) (quoteTm c)
      (quoteTm e₁) (quoteTm e₂)
  | Γ, Δ, _, .op0 f => mkApp3 (.const ``Tm.op0 []) (quoteCx Γ) (quoteCx Δ) (mkNatLit f)
  | Γ, Δ, _, .op1 f x => mkApp4 (.const ``Tm.op1 []) (quoteCx Γ) (quoteCx Δ) (mkNatLit f) (quoteTm x)
  | Γ, Δ, _, .op2 f x y => mkApp5 (.const ``Tm.op2 []) (quoteCx Γ) (quoteCx Δ) (mkNatLit f)
      (quoteTm x) (quoteTm y)

/-- The table as `Ops.ofLists`, over the frame's locals. -/
def Frame.quoteOps (F : Frame) (T : OpTab) : Expr :=
  let β := F.ty .list
  let to (a b : Expr) : Expr := .forallE `r a b .default
  let list (ty : Expr) (l : Array Expr) : Expr := l.foldr (fun x r =>
    mkApp3 (.const ``List.cons [0]) ty x r) (.app (.const ``List.nil [0]) ty)
  mkApp5 (.const ``V21Occ.Ops.ofLists []) β (.app (.const ``_root_.List.L.fail []) F.α)
    (list β T.ops0) (list (to β β) T.ops1) (list (to β (to β β)) T.ops2)

end Cleap.Bridge.V23Arm
