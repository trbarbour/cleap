import Cleap.Bridge.V23Arm
import Cleap.Meta.Ext

/-!
# Cleap.Bridge.V23Source: the term of a unit, from its source (step V23.4)

doc/TASK-V23.md W9. `sourceTerm` translates the `cons` step of a source definition to a term, as the
lifter would write it first. It reads the source's pre-definition, which the lifter starts from too,
and never the generated unit: comparing `emit` of its result with the unit's arm compares two
accounts, not one twice.

It gives sites in the lifter's order: arguments and bound values before what uses them, a match's
discriminant before its arms, and the arms in the order of the constructors.

* A `let`, and a source redex `(fun x => b) c`, is a `bind`. It is never reduced (D27).
* A match on an expression binds it once, then selects on the bound result. A match on a bound result
  selects on that.
* A recursive call on the tail, with the predicate unchanged, is a `call`; the predicate on the head an
  `ask`; `[]` and `::` over the head and results are an operation, taken as large as possible.

**The only reduction** is a matcher's on a constructor. Its alternatives are kept opaque while it
reduces, and then given exactly the arguments the matcher gives them. Anything else is refused, by
name. The class has no form in which the lifter writes a delayed computation, so no source gives a
`delay`.
-/

namespace Cleap.Bridge.V23Source

open Lean Meta
open Cleap.Bridge.V23Term
open Cleap.Bridge.V23Arm

/-- The locals of a source step, and how its recursion takes its two arguments. -/
structure Src where
  /-- The source definition, as recursive calls name it. -/
  name : Name
  levels : List Level
  α : Expr
  p : Expr
  h : Expr
  t : Expr
  /-- Whether the list comes before the predicate among its parameters. -/
  listFirst : Bool

/-- The recursive call of the source. -/
def Src.call (S : Src) : Expr :=
  mkAppN (.const S.name S.levels) (if S.listFirst then #[S.α, S.t, S.p] else #[S.α, S.p, S.t])

structure State where
  site : Nat := 0
  ops : OpTab := {}

abbrev SrcM := StateT State MetaM

def refuse {β : Type} (m : MessageData) : SrcM β := throwError m!"the source has {m}"

/-- The next site: the lifter counts them in the order it writes them. -/
def freshSite : SrcM Nat := modifyGet fun s => (s.site, { s with site := s.site + 1 })

/-- The type of a source result. -/
def Src.tyOf (S : Src) (e : Expr) : SrcM Ty := do
  match ← whnfR e with
  | .const ``_root_.Bool _ => return .bool
  | .app (.const ``_root_.List _) a => if a == S.α then return .list else refuse m!"a value of type `{e}`"
  | _ => refuse m!"a value of type `{e}`"

/-- The alternative of a match at the discriminants `ds`, applied to what the matcher gives it, and nothing
else reduced. `Cleap.Bridge.V24Decide` finds a unit's `cons` arm with it too. -/
def altAt (m : MatcherApp) (e : Expr) (ds : Array Expr) : MetaM Expr := do
  let tys ← m.alts.mapM inferType
  let decls := tys.mapIdx fun i ty => ((.num `alt i : Name), fun _ => pure ty)
  withLocalDeclsD decls fun alts => do
    let app := { m with discrs := ds, alts, remaining := #[] }.toExpr
    let .reduced r ← reduceMatcher? app | throwError "there is a match that does not reduce: `{e}`"
    let some i := alts.idxOf? r.getAppFn |
      throwError "there is a match that computes outside its alternatives: `{e}`"
    let mut b := m.alts[i]!
    for x in r.getAppArgs do
      let .lam _ _ c _ := b.consumeMData | throwError "there is an alternative not written out: `{b}`"
      b := c.instantiate1 x
    return b

/-- What the locals bound so far are. -/
abbrev Scope (Γ : Cx) := List (Expr × ((a : Ty) × Ix Γ a))

def Scope.push {Γ : Cx} (sc : Scope Γ) (x : Expr) (b : Ty) : Scope (b :: Γ) :=
  (x, ⟨b, .here⟩) :: sc.map fun (y, ⟨a, i⟩) => (y, ⟨a, .there i⟩)

mutual

/-- The term of a source expression of type `a`. -/
def term (S : Src) : Nat → {Γ : Cx} → Scope Γ → (a : Ty) → Expr → SrcM (Tm Γ [] a)
  | 0, _, _, _, _ => refuse m!"a term nested deeper than {depthLimit} (an analysis limit)"
  | n + 1, _, sc, a, .mdata _ e => term S n sc a e
  | n + 1, _, sc, a, .letE x ty v b _ => bound S n sc a x ty v b
  | n + 1, _, sc, a, e => do
    if let some (_, ⟨a', i⟩) := sc.find? (·.1 == e) then
      if h : a' = a then return .read (h ▸ i) else refuse m!"a bound value of another type"
    if let .lam x ty b _ := e.getAppFn then
      if let #[v] := e.getAppArgs then return ← bound S n sc a x ty v b
      refuse m!"a redex of several arguments: `{e}`"
    -- In parentheses, a term's match: it refines the result's type by `a`, which the `match` of `do` doesn't.
    (match a with
    | .bool => do
      if e == .app S.p S.h then return .ask (← freshSite)
      refuse m!"a Boolean that isn't the predicate on the head: `{e}`"
    | .list => do
      if e == S.call then return .call (← freshSite)
      if let some m ← matchMatcherApp? e then
        unless m.discrs.size == 1 && m.remaining.isEmpty do refuse m!"a match of several values: `{e}`"
        unless (← whnfR (← inferType m.discrs[0]!)).isConstOf ``_root_.Bool do
          refuse m!"a match on something other than a Boolean: `{e}`"
        let no ← altAt m e #[.const ``_root_.Bool.false []]
        let yes ← altAt m e #[.const ``_root_.Bool.true []]
        let d := m.discrs[0]!.consumeMData
        if d.isFVar then
          let c ← term S n sc .bool d
          let e₁ ← term S n sc .list no
          return .select c e₁ (← term S n sc .list yes)
        let c ← term S n sc .bool d
        let sc' := sc.map fun (y, ⟨a, i⟩) => (y, (⟨a, .there i⟩ : (a : Ty) × Ix _ a))
        let e₁ ← term S n sc' .list no
        return .bind c (.select (.read .here) e₁ (← term S n sc' .list yes))
      unless e.isAppOf ``_root_.List.nil || e.isAppOf ``_root_.List.cons do
        refuse m!"an expression of no known form: `{e}`"
      let (e', found) ← operation S n sc e #[]
      let ty := .app (.const ``_root_.List.L []) S.α
      let f := found.size.fold (fun _ _ b => .lam `r ty b .default)
        (e'.abstract ((Array.range found.size).map hole))
      match found with
      | #[] => modifyGet fun s => (.op0 s.ops.ops0.size, { s with ops.ops0 := s.ops.ops0.push f })
      | #[x] => modifyGet fun s => (.op1 s.ops.ops1.size x, { s with ops.ops1 := s.ops.ops1.push f })
      | #[x, y] =>
        modifyGet fun s => (.op2 s.ops.ops2.size x y, { s with ops.ops2 := s.ops.ops2.push f })
      | _ => refuse m!"an operation of {found.size} results (at most two are read): `{e}`")

/-- A binding: its value once, then its body. -/
def bound (S : Src) : Nat → {Γ : Cx} → Scope Γ → (a : Ty) → Name → Expr → Expr → Expr →
    SrcM (Tm Γ [] a)
  | 0, _, _, _, _, _, _, _ => refuse m!"a term nested deeper than {depthLimit} (an analysis limit)"
  | n + 1, _, sc, a, x, ty, v, b => do
    let a' ← S.tyOf ty
    let c ← term S n sc a' v
    withLocalDeclD x ty fun y => do
      return .bind c (← term S n (sc.push y a') a (b.instantiate1 y))

/-- The lifted operation of a list's constructors, over the head and the results found in it. -/
def operation (S : Src) : Nat → {Γ : Cx} → Scope Γ → Expr → Array (Tm Γ [] .list) →
    SrcM (Expr × Array (Tm Γ [] .list))
  | 0, _, _, _, _ => refuse m!"a term nested deeper than {depthLimit} (an analysis limit)"
  | n + 1, _, sc, e, l => do
    let e := e.consumeMData
    let some T := (Cleap.Meta.liftedTypeExt.getState (← getEnv)).find? ``_root_.List |
      refuse m!"a list, whose type isn't lifted"
    let ctor (c : Name) : SrcM Expr := do
      let some (_, c') := T.ctors.find? (·.1 == c) | refuse m!"the constructor `{c}`, not lifted"
      return .const c' []
    match e.getAppFn, e.getAppArgs with
    | .const ``_root_.List.nil _, #[α] =>
      unless α == S.α do refuse m!"a list of another type: `{e}`"
      return (.app (← ctor ``_root_.List.nil) α, l)
    | .const ``_root_.List.cons _, #[α, x, r] =>
      unless α == S.α && x.consumeMData == S.h do
        refuse m!"an element that isn't the head: `{e}`"
      let (r, l) ← operation S n sc r l
      return (mkApp3 (← ctor ``_root_.List.cons) α S.h r, l)
    | _, _ => return (hole l.size, l.push (← term S n sc .list e))

end

/-- **The term of the `cons` step of a source definition**, and its operations over the frame's
locals. The source's own type parameter, head, tail and predicate are replaced by the frame's; `p'` and
`t'` stand for its predicate and its tail, whose types are the source's. -/
def sourceTerm (src : Name) (α h : Expr) : MetaM (Tm [] [] .list × OpTab) := do
  let some info := Elab.Structural.eqnInfoExt.find? (← getEnv) src |
    throwError "the source `{src}` is not a structural recursion"
  let levels := info.levelParams.map fun _ => Level.zero
  let value := info.value.instantiateLevelParams info.levelParams levels
  let .lam _ _ body _ := value | throwError "the source `{src}` has no type parameter"
  let body := body.instantiate1 α
  let list : Expr := .app (.const ``_root_.List [.zero]) α
  let pred := .forallE `a α (.const ``_root_.Bool []) .default
  let .lam x ty b _ := body | throwError "the source `{src}` has no parameters"
  withLocalDeclD x ty fun x => do
    let .lam y ty b _ := b.instantiate1 x | throwError "the source `{src}` has one parameter"
    withLocalDeclD y ty fun y => do
      let b := b.instantiate1 y
      let (tx, ty) := (← inferType x, ← inferType y)
      let listFirst := tx == list
      unless (tx == list && ty == pred) || (tx == pred && ty == list) do
        throwError "the source `{src}` doesn't take a predicate and a list, in either order"
      let (p, l) := if listFirst then (y, x) else (x, y)
      let some m ← matchMatcherApp? b | throwError "the source `{src}` is not a match on its list"
      -- a pattern may also name the predicate: a second discriminant, which decides nothing
      unless m.discrs.count l == 1 && m.discrs.all (fun d => d == l || d == p) && m.remaining.isEmpty do
        throwError "the source `{src}` is not a match on its list, and nothing else"
      withLocalDeclD `t list fun t => do
        let cons := mkApp3 (.const ``_root_.List.cons [.zero]) α h t
        let step ← altAt m b (m.discrs.map fun d => if d == l then cons else d)
        let (e, st) ← (term ⟨src, levels, α, p, h, t, listFirst⟩ depthLimit [] .list step).run {}
        return (e, st.ops)

end Cleap.Bridge.V23Source
