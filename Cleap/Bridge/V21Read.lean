import Cleap.Bridge.V21Exact
import Cleap.Bridge.V21Occ
import Cleap.Meta.PairTarget

/-!
# Cleap.Bridge.V21Read: reading the occurrences of a body before inlining (steps V21.2, W4, W6)

`readBody G` reads the `cons` step of a level `G` of V20's class from its unfolding equation
`G.eq_def`, before the equation lemmas inline a binding, into the data of `Cleap.Bridge.V21Occ`. It
is trusted for one thing: that two occurrences in the equation are two in the data, and a binding is
a binding of the same kind. That the data means the body is checked by the kernel (`Erases`, by
`rfl`), and so are the contexts (`IsFilterG`, by `rfl`).

It refuses, naming what it met: a recursive call whose supply is not a literal site of the step's,
or that changes the level, the fuel, the predicate or the tail; a call or a bound result under a
binder handed to an unknown function (no evidence says how often it runs); a second read of the
predicate's result; an operation that mentions anything beside the element and results (W6: the
tail, the supply, the predicate, the fuel). The other arms must be the class's arms term for term
(`checkArms`), and so must the matcher's equations, so that it runs the continuation it selects once
(`checkMatcher`).

**Nothing is lost.** Terms are read as they stand: no reduction runs before a term is read, since it
could drop or copy a call. What the reader does inline (a supply, a value with no call or result in
it) is checked by counting: every occurrence of the level, the level below, the supply and the
predicate in the equation is accounted for by the data (`conserved`), and so is every read of a
binding (`bind`). An occurrence that a rule of the reader skips is therefore a refusal.

The recursive result's **context** in each continuation is read here too: the continuation with its
bindings inlined and its recursive calls abstracted. The number of places the abstracted result is
read is kept beside it (`uses`): `0` when the continuation discards it, more than `1` when it
duplicates it. Whether a duplicate is one binding or several calls is decided by the data's check
(`Body.linear`), never by the context.
-/

namespace Cleap.Bridge.V21Read

open Lean Meta
open Cleap.Bridge.V21Occ

/-- What the reader returns. The operations and contexts are closed over the element type, its
instance and the element. -/
structure Reading where
  body : Body
  /-- `fun α inst h => Ops.ofLists …` -/
  ops : Expr
  /-- `fun α inst h r => …`, of the first and the second continuation. -/
  ctxs : Array Expr
  /-- How often each context reads its result. -/
  uses : Array Nat
  /-- The matcher's level. -/
  matcher : Name

/-- A refusal of the reader. -/
def refuse {α : Type} (G : Name) (msg : MessageData) : MetaM α :=
  throwError m!"the occurrences of `{G}` cannot be read: {msg}"

/-- The step's fixed locals. -/
structure Step where
  G : Name
  α : Expr
  inst : Expr
  k : Expr
  lvl : Expr
  s : Expr
  p : Expr
  h : Expr
  t : Expr
  /-- The list type of the results. -/
  β : Expr

/-- What has been read so far. -/
structure State where
  ops0 : Array Expr := #[]
  ops1 : Array Expr := #[]
  ops2 : Array Expr := #[]
  ctxs : Array Expr := #[]
  uses : Array Nat := #[]
  matcher : Option Name := none

/-- The bindings in scope: results and closures (innermost first), with their values, and the
predicate's result, with its digit. -/
structure Scope where
  binds : List (FVarId × Expr) := []
  pred : Option (FVarId × Nat) := none

abbrev ReadM := ReaderT Step (StateT State MetaM)

def fail {α : Type} (msg : MessageData) : ReadM α := do refuse (← read).G msg

/-- Occurrences of a term, counted in the term as a tree. -/
def countIn (x : Expr) : Expr → Nat
  | .app f a => countIn x f + countIn x a
  | .lam _ t b _ | .forallE _ t b _ => countIn x t + countIn x b
  | .letE _ t v b _ => countIn x t + countIn x v + countIn x b
  | .mdata _ e | .proj _ _ e => countIn x e
  | e => if e == x then 1 else 0

/-- The calls written in a term. -/
def ctxCalls : Ctx → Nat
  | .call _ => 1
  | .ref _ | .op0 _ => 0
  | .letV v b | .letC v b | .op2 _ v b => ctxCalls v + ctxCalls b
  | .op1 _ x => ctxCalls x

/-- The calls of the recursion written in a step. -/
def bodyCalls : Body → Nat
  | .tail c => ctxCalls c
  | .letV v b | .letC v b => ctxCalls v + bodyCalls b
  | .mtch _ c c₁ => bodyCalls c + bodyCalls c₁

/-- The predicate's calls written in a step. -/
def bodyPreds : Body → Nat
  | .tail _ => 0
  | .letV _ b | .letC _ b => bodyPreds b
  | .mtch _ c c₁ => 1 + bodyPreds c + bodyPreds c₁

/-- The reads of the `i`-th enclosing binding written in a term. -/
def ctxRefs (i : Nat) : Ctx → Nat
  | .ref j => if i == j then 1 else 0
  | .call _ | .op0 _ => 0
  | .letV v b | .letC v b => ctxRefs i v + ctxRefs (i + 1) b
  | .op1 _ x => ctxRefs i x
  | .op2 _ x y => ctxRefs i x + ctxRefs i y

/-- The reads of the `i`-th enclosing binding written in a step. -/
def bodyRefs (i : Nat) : Body → Nat
  | .tail c => ctxRefs i c
  | .letV v b | .letC v b => ctxRefs i v + bodyRefs (i + 1) b
  | .mtch _ c c₁ => bodyRefs i c + bodyRefs i c₁

/-- The literal digit of a supply `site d s` of the step. -/
def digitOf? (e : Expr) : ReadM (Option Nat) := do
  unless e.isAppOfArity ``Cleap.Supply.site 2 && e.appArg! == (← read).s do return none
  return (← whnf e.appFn!.appArg!).rawNatLit?

/-- Whether a term mentions a recursive call or a binding in scope. -/
def mentions (sc : Scope) (e : Expr) : ReadM Bool := do
  let G := (← read).G
  return (e.find? fun x => x.isConstOf G || (x.isFVar && sc.binds.any (·.1 == x.fvarId!))).isSome

/-- The recursive call `G k lvl (site d s) p t`, by its digit. -/
def callDigit (e : Expr) : ReadM Nat := do
  let st ← read
  let args := e.getAppArgs
  unless args.size == 7 do fail m!"a recursive call missing arguments: `{e}`"
  unless args[0]! == st.α && args[1]! == st.inst && args[2]! == st.k && args[3]! == st.lvl
      && args[5]! == st.p && args[6]! == st.t do
    fail m!"a recursive call that is not the level's, at its fuel and predicate, on the tail: `{e}`"
  let some d ← digitOf? args[4]! |
    fail m!"a recursive call whose supply is not a literal site of the step's: `{e}`"
  return d

/-- The digit of the predicate's call `p (site a s) h`. -/
def predDigit? (e : Expr) : ReadM (Option Nat) := do
  let st ← read
  unless e.isApp && e.getAppFn == st.p do return none
  let args := e.getAppArgs
  unless args.size == 2 && args[1]! == st.h do
    fail m!"the predicate applied to something beside the element: `{e}`"
  let some d ← digitOf? args[0]! |
    fail m!"the predicate's call at a supply that is not a literal site of the step's: `{e}`"
  return some d

/-- A term as a binding: `let`, `have`, or a beta-redex. -/
def asLet? (e : Expr) : Option (Name × Expr × Expr × Expr) :=
  match e with
  | .letE n t v b _ => some (n, t, v, b)
  | .app .. =>
    match e.getAppFn with
    | .lam n t b _ => some (n, t, e.getAppArgs[0]!, mkAppN b (e.getAppArgs.extract 1 e.getAppNumArgs))
    | _ => none
  | _ => none

/-- How a binding is read. -/
inductive Kind where
  | result | closure (body : Expr) | pure | pred (a : Nat)

/-- The kind of the binding of `v : t`. -/
def kindOf (sc : Scope) (t v : Expr) : ReadM Kind := do
  if let some a ← predDigit? v then return .pred a
  let β := (← read).β
  unless ← mentions sc v do
    let st ← read
    if [st.p, st.s, st.k].any fun x => v.containsFVar x.fvarId! then
      fail m!"a bound value that uses the predicate, the supply or the level below: `{v}`"
    return .pure
  if ← isDefEq t β then return .result
  match v.consumeMData with
  | .lam _ d b _ =>
    if d.isConstOf ``Unit && !b.hasLooseBVars then return .closure b
    fail m!"a bound function containing a recursive call, not a delayed result: `{v}`"
  | _ => fail m!"a bound value containing a recursive call that is neither a result nor a \
      delayed result: `{v}`"

/-- Adds an operation, closed over the element, and returns its number. -/
def addOp (rs : Array Expr) (e : Expr) : ReadM Nat := do
  let st ← read
  let allowed := #[st.α, st.inst, st.h] ++ rs
  if let some x := (collectFVars {} e).fvarIds.find? fun x => !allowed.contains (.fvar x) then
    fail m!"an operation on results that mentions `{Expr.fvar x}`, beside the element: `{e}`"
  -- the abstracted results are locals of no context: closed here, at the results' type
  let f := rs.foldr (fun _ b => .lam `r st.β b .default) (e.abstract rs)
  let s ← get
  match rs.size with
  | 0 => set { s with ops0 := s.ops0.push f }; return s.ops0.size
  | 1 => set { s with ops1 := s.ops1.push f }; return s.ops1.size
  | _ => set { s with ops2 := s.ops2.push f }; return s.ops2.size

/-- Reads `b`, under a binding of `v`. Every read of the binding in `b` is one in the data
(`refs`, which counts the reads of the innermost binding). -/
def bind {γ : Type} (sc : Scope) (n : Name) (t v b : Expr) (refs : γ → Nat)
    (k : Scope → Expr → ReadM γ) : ReadM γ :=
  withLocalDeclD n t fun x => do
    let b := b.instantiate1 x
    let c ← k { sc with binds := (x.fvarId!, v) :: sc.binds } b
    unless refs c == countIn x b do
      fail m!"`{n}` is read {countIn x b} times, and {refs c} of the reads are understood: `{b}`"
    return c

/-- The nesting the reader follows. Past it the reader refuses: a limit of the analysis. -/
def depthLimit : Nat := 200

/-- The refusal at the limit. -/
def tooDeep {α : Type} : ReadM α := fail m!"it nests deeper than {depthLimit} terms (an analysis limit)"

mutual

/-- A term over results. -/
def readCtx (sc : Scope) (e : Expr) : Nat → ReadM Ctx
 | 0 => tooDeep
 | n + 1 => do
  let e := e.consumeMData
  if let some c ← leaf? sc e n then return c
  -- an operation: its results abstracted, left to right, each occurrence apart
  let (e', found) ← (holes sc e n).run #[]
  match found with
  | #[] => return .op0 (← addOp #[] e')
  | #[(x, c)] => return .op1 (← addOp #[x] e') c
  | #[(x, c), (y, c')] => return .op2 (← addOp #[x, y] e') c c'
  | _ => fail m!"an operation on {found.size} results (at most two are read): `{e}`"

/-- A term that is a call, a read, a run, or a binding. -/
def leaf? (sc : Scope) (e : Expr) : Nat → ReadM (Option Ctx)
 | 0 => tooDeep
 | n + 1 => do
  if e.getAppFn.isConstOf (← read).G then return some (.call (← callDigit e))
  let ref (x : FVarId) : Option Ctx := (sc.binds.findIdx? (·.1 == x)).map .ref
  if e.isFVar then
    if let some r := ref e.fvarId! then return some r
  if e.isApp && e.appFn!.isFVar && (← isDefEq (← inferType e) (← read).β) then
    if let some r := ref e.appFn!.fvarId! then
      unless e.appArg!.isConstOf ``Unit.unit do
        fail m!"a delayed result run at an argument other than `()`: `{e}`"
      return some r
  if let some (x, t, v, b) := asLet? e then
    match ← kindOf sc t v with
    | .pure => return some (← readCtx sc (b.instantiate1 v) n)
    | .pred _ => fail m!"the predicate's result bound inside a continuation: `{e}`"
    | .result =>
      let cv ← readCtx sc v n
      return some (.letV cv (← bind sc x t v b (ctxRefs 0) fun sc b => readCtx sc b n))
    | .closure body =>
      let cv ← readCtx sc body n
      return some (.letC cv (← bind sc x t v b (ctxRefs 0) fun sc b => readCtx sc b n))
  return none

/-- The operation around the results of `e`, each replaced by a new local. -/
def holes (sc : Scope) (e : Expr) : Nat → StateT (Array (Expr × Ctx)) ReadM Expr
 | 0 => tooDeep
 | n + 1 => do
  let e := e.consumeMData
  unless ← mentions sc e do return e
  if let some c ← leaf? sc e n then
    unless ← isDefEq (← inferType e) (← read).β do
      fail m!"a bound value of another type inside an operation: `{e}`"
    -- the local outlives this call: it is abstracted by `addOp`
    let x := mkFVar (← mkFreshFVarId)
    modify (·.push (x, c))
    return x
  match e with
  | .app f a => return .app (← holes sc f n) (← holes sc a n)
  | .proj s i x => return .proj s i (← holes sc x n)
  | _ => fail m!"a recursive call or a bound result under a binder, handed to a function whose \
      runs of it are not known: `{e}`"

end

/-- The matcher's application `M lvl c c₁ d` on a `Bool.L`, by its parts. -/
def matcher? (e : Expr) : ReadM (Option (Name × Expr × Expr × Expr)) := do
  let st ← read
  let .const M _ := e.getAppFn | return none
  let args := e.getAppArgs
  unless args.size == 6 && M != st.G && args[2]! == st.lvl do return none
  let ty ← whnfR (← inferType args[5]!)
  unless ty.isConstOf ``_root_.Bool.L do return none
  return some (M, args[3]!, args[4]!, args[5]!)

/-- Whether the matcher is applied in a term. -/
def hasMatcher (e : Expr) : ReadM Bool := do
  let st ← read
  return (e.find? fun x => match x.getAppFn with
    | .const M _ => M != st.G && x.getAppNumArgs == 6 && x.getArg! 2 == st.lvl
    | _ => false).isSome

/-- A continuation's context: its bindings inlined, its recursive calls replaced by one result. -/
def addCtx (sc : Scope) (e : Expr) : ReadM Unit := do
  let st ← read
  -- innermost binding first: a binding's value mentions the outer ones only
  let e := sc.binds.foldl (fun e (x, v) => e.replaceFVar (.fvar x) v) e
  -- every binding, a `have` too (`zetaReduce` keeps those)
  let e ← Core.betaReduce (← Core.transform e (pre := fun
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | _ => return .continue))
  let x := mkFVar (← mkFreshFVarId)
  let e' := e.replace fun y => if y.isAppOf st.G then some x else none
  let allowed := #[st.α, st.inst, st.h, x]
  if let some y := (collectFVars {} e').fvarIds.find? fun y => !allowed.contains (.fvar y) then
    fail m!"a continuation whose context mentions `{Expr.fvar y}`, beside the element and the \
      recursive result"
  let count := countIn x e'
  let c ← mkLambdaFVars #[st.α, st.inst, st.h] (.lam `r st.β (e'.abstract #[x]) .default)
  modify fun s => { s with ctxs := s.ctxs.push c, uses := s.uses.push count }

/-- The step: bindings, then the matcher with its two continuations, or a term. -/
def readStep (sc : Scope) (e : Expr) : Nat → ReadM Body
 | 0 => tooDeep
 | n + 1 => do
  let e := e.consumeMData
  unless ← hasMatcher e do return .tail (← readCtx sc e n)
  if let some (y, t, v, b) := asLet? e then
    match ← kindOf sc t v with
    | .pure => return ← readStep sc (b.instantiate1 v) n
    | .pred a =>
      if sc.pred.isSome then fail m!"two bound results of the predicate"
      return ← withLocalDeclD y t fun x => do
        let b := b.instantiate1 x
        let reads := countIn x b
        unless reads == 1 do fail m!"the predicate's bound result is read {reads} times, not once"
        readStep { sc with pred := some (x.fvarId!, a) } b n
    | .result =>
      let cv ← readCtx sc v n
      return .letV cv (← bind sc y t v b (bodyRefs 0) fun sc b => readStep sc b n)
    | .closure body =>
      let cv ← readCtx sc body n
      return .letC cv (← bind sc y t v b (bodyRefs 0) fun sc b => readStep sc b n)
  let some (M, c, c₁, d) ← matcher? e |
    fail m!"a matcher outside tail position, or not on the predicate's result: `{e}`"
  if let some M' := (← get).matcher then
    fail m!"two matchers, `{M'}` and `{M}`"
  modify ({ · with matcher := some M })
  let a ← match ← predDigit? d with
    | some a => pure a
    | none => match sc.pred with
      | some (x, a) => if d == .fvar x then pure a else fail m!"a matcher on `{d}`, not on the predicate's result"
      | none => fail m!"a matcher on `{d}`, not on the predicate's result"
  let side (c : Expr) : ReadM Body := do
    let run : Expr ← match c.consumeMData with
      | .lam _ _ b _ =>
        if b.hasLooseBVars then fail m!"a continuation that reads its unit argument"
        pure b
      | c =>
        unless c.isFVar do
          fail m!"a continuation that is neither a delayed result nor a bound one: `{c}`"
        pure (mkApp c (mkConst ``Unit.unit))
    let b ← readStep sc run n
    addCtx sc run
    return b
  let b ← side c
  return .mtch a b (← side c₁)

/-- **The arms beside `cons`**, before inlining: the class's equations hold term for term (`exactly`),
so a choice and a guard forward one call at the step's own supply, a hole makes one of the level
below, and the others make none. The equations alone don't fix this: a second call, bound and
discarded, or a delayed call run twice, leaves them as they are. -/
def checkArms (G : Name) (α inst : Expr) : MetaM Unit := do
  let cls ← mkAppOptM ``Cleap.Bridge.V20Filter.IsFilterG
    #[some α, some inst, some (mkApp2 (mkConst G) α inst)]
  if let some why ← V21Exact.exactly cls #[G] [`cons] then refuse G why

/-- **The matcher runs a continuation once.** Its equations hold term for term: where the scrutinee
selects a continuation, the matcher runs it, once, and it runs none elsewhere. By its values alone it
could run one twice and discard a result. Its name is `M.L`, with the level `M.G`.

The class of its equations takes the instance for lists as an argument. **It is named here** (step V33), and not found
in scope: another one there could be the matcher's too, and both sides of the comparison would then run alike. -/
def checkMatcher (G M : Name) (α inst : Expr) : MetaM Unit := do
  let .str m "L" := M | refuse G m!"its matcher `{M}` is not a lifted one"
  let MG := m ++ `G
  unless (← getEnv).contains MG do refuse G m!"its matcher `{M}` has no level `{MG}`"
  let L := mkApp2 (mkConst M) α inst
  let g := mkApp2 (mkConst MG) α inst
  let (β, lists) := (mkApp (mkConst ``_root_.List.L) α, mkApp (mkConst ``_root_.List.L.instNonDet) α)
  let clsL ← try mkAppOptM ``Cleap.Bridge.V20Filter.IsCaseBoolL #[β, lists, L, g]
    catch _ => refuse G m!"its matcher `{M}` is not one on a Boolean with two delayed continuations"
  let clsG ← mkAppOptM ``Cleap.Bridge.V20Filter.IsCaseBoolG #[β, lists, g]
  for cls in [clsL, clsG] do
    if let some why ← V21Exact.exactly cls #[M, MG] then
      refuse G m!"its matcher `{M}` may run a continuation otherwise than once: {why}"

/-- **The fuel level makes one call of the level** `u.G`, and hands it the fuel level below: the
equations of `u.L` hold term for term. The reason when they don't. -/
def fuelFault (u : Name) : MetaM (Option MessageData) := do
  let L := u ++ `L
  let G := u ++ `G
  unless (← getEnv).contains L do return some m!"there is no `{L}`"
  forallBoundedTelescope (← inferType (mkConst L)) (some 2) fun lead _ => do
    let cls ← mkAppM ``Cleap.Bridge.V20Filter.IsFilterL
      #[mkAppN (mkConst L) lead, mkAppN (mkConst G) lead]
    V21Exact.exactly cls #[L, G]

/-- **Nothing is lost** between the step and the data. `e` is the `cons` arm of the equation, `e'` the
same with its supplies inlined, and `body` the data read from `e'`. -/
def conserved (G : Name) (xs : Array Expr) (e e' : Expr) (body : Body) : MetaM Unit := do
  let calls := bodyCalls body
  let preds := bodyPreds body
  -- the level, the level below, the predicate, the supply: with the occurrences the data has
  for (y, n) in [(mkConst G, calls), (xs[2]!, calls), (xs[5]!, calls + preds),
      (xs[4]!, calls + preds)] do
    unless countIn y e' == n do
      refuse G m!"its step mentions `{y}` {countIn y e'} times, and the calls read from it {n} times"
    -- inlining the supplies neither dropped nor copied a call
    unless y == xs[4]! || countIn y e == countIn y e' do
      refuse G m!"a bound supply mentions `{y}`"

/-- **The occurrences of the `cons` step of a level of V20's class, before inlining.** -/
def readBody (G : Name) : MetaM Reading := withoutModifyingEnv do
  let some eqDef ← getUnfoldEqnFor? G (nonRec := true) | refuse G m!"it has no unfolding equation"
  forallTelescope (← inferType (mkConst eqDef)) fun xs b => do
    let some (_, _, r) := b.eq? | refuse G m!"`{eqDef}` is not an equation"
    unless xs.size == 7 do refuse G m!"it isn't a level of V20's class (one element type)"
    let β ← inferType xs[6]!
    let supTy ← inferType xs[4]!
    unless β.isAppOfArity ``_root_.List.L 1 && β.appArg! == xs[0]!
        && supTy.isConstOf ``KicsLean.Supply do
      refuse G m!"it isn't a level of V20's class (a supply, a predicate, a list)"
    checkArms G xs[0]! xs[1]!
    withLocalDeclD `h xs[0]! fun h => withLocalDeclD `t β fun t => do
      let cons := mkApp3 (mkConst ``_root_.List.L.cons) xs[0]! h t
      let .reduced e₀ ← reduceMatcher? (r.replaceFVar xs[6]! cons) |
        refuse G m!"its body is not a match on the list"
      let e := Cleap.Meta.PairGen.zetaSupplies e₀
      let st : Step := ⟨G, xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!, h, t, β⟩
      let (body, out) ← ((readStep {} e depthLimit).run st).run {}
      conserved G xs e₀ e body
      let some matcher := out.matcher | refuse G m!"its step applies no matcher"
      checkMatcher G matcher xs[0]! xs[1]!
      let nil := mkApp (mkConst ``_root_.List.L.fail) xs[0]!
      let β1 ← mkArrow β β
      let β2 ← mkArrow β β1
      let ops ← mkAppM ``Ops.ofLists #[nil, ← mkListLit β out.ops0.toList,
        ← mkListLit β1 out.ops1.toList, ← mkListLit β2 out.ops2.toList]
      return { body, ops := ← mkLambdaFVars #[xs[0]!, xs[1]!, h] ops, ctxs := out.ctxs,
               uses := out.uses, matcher }

/-- One line on a reading, for the tests: the data, the check, and how often each context reads
its result. -/
def Reading.line (r : Reading) : String :=
  s!"{repr r.body}; once per path: {r.body.linear}; the contexts read their result \
    {", ".intercalate (r.uses.toList.map toString)} times"

end Cleap.Bridge.V21Read
