import Cleap.Bridge.V21Read
import Cleap.Bridge.V22Zip

/-!
# Cleap.Bridge.V22Read: reading the occurrences of a nested selection before inlining (step V22.2)

doc/TASK-V22.md W2. `readStep G` reads the `cons` step of a level `G` of the class of
`Cleap.Bridge.V22Zip` from its unfolding equation `G.eq_def`, before the equation lemmas inline a
binding: the matcher on the second list and its two arms. It follows the rules of
`Cleap.Bridge.V21Read`, and is trusted for the same one thing: that two occurrences in the equation
are two in the data, and a binding is a binding of the same kind.

* No term is reduced before it is read. A call is the recursion's, on both tails, or the head's
  function on both heads with a supply at each arrow; every supply is a literal site of the step's.
  A call under a binder handed to an unknown function, or in the arm where the second list is empty,
  is refused.
* Nothing is lost: every occurrence of the level, the level below, the supply and the head's function
  is accounted for (`conserved`), and so is every read of a binding (`bind`).
* The other arms, the fuel level and the matcher hold term for term (`V21Exact.exactly`), so each
  runs what it is given as often as the class says.
* The calls read are the validator's own occurrences (`agrees`): two readers, one list.
-/

namespace Cleap.Bridge.V22Read

open Lean Meta
open Cleap.Bridge.V22Zip
open Cleap.Bridge.V21Read (countIn asLet?)

/-- What the reader returns. The operations are closed over the unit's types, its instances, and the
heads the arm has. -/
structure Reading where
  step : Step
  /-- `fun α β γ [insts] h => Ops.ofLists …`, of the `nil` arm. -/
  opsNil : Expr
  /-- `fun α β γ [insts] h h' => Ops.ofLists …`, of the `cons` arm. -/
  opsCons : Expr
  /-- The matcher's level, applied to its types and instances, closed over the unit's. -/
  matcher : Expr
  deriving Inhabited

/-- A refusal of the reader. -/
def refuse {α : Type} (G : Name) (msg : MessageData) : MetaM α :=
  throwError m!"the occurrences of `{G}` cannot be read: {msg}"

/-- The step's fixed locals. -/
structure Fixed where
  G : Name
  /-- The types and instances. -/
  lead : Array Expr
  k : Expr
  lvl : Expr
  s : Expr
  f : Expr
  h : Expr
  t : Expr
  /-- The second list's head and tail, in the arm that has them. -/
  snd : Option (Expr × Expr)
  /-- The element type of the result, with its instance. -/
  γ : Expr
  inst : Expr

/-- The operations read so far, by the number of their results. -/
structure State where
  ops : Array (Array Expr) := #[#[], #[], #[]]

abbrev ReadM := ReaderT Fixed (StateT State MetaM)

def fail {α : Type} (msg : MessageData) : ReadM α := do refuse (← read).G msg

/-- The bindings in scope, innermost first. -/
abbrev Scope := List FVarId

/-- The type of the results that are lists. -/
def Fixed.lst (st : Fixed) : Expr := mkApp (mkConst ``_root_.List.L) st.γ

/-- The type of a result. -/
def Fixed.two (st : Fixed) : Expr := mkApp (mkConst ``Two) st.γ

/-- The literal digit of a supply `site d s` of the step. -/
def digitOf (e : Expr) : ReadM Nat := do
  unless e.isAppOfArity ``Cleap.Supply.site 2 && e.appArg! == (← read).s do
    fail m!"a call at a supply that is not a literal site of the step's: `{e}`"
  let some d := (← whnf e.appFn!.appArg!).rawNatLit? |
    fail m!"a call at a supply that is not a literal site of the step's: `{e}`"
  return d

/-- Whether a term mentions a call or a binding in scope. -/
def mentions (sc : Scope) (e : Expr) : ReadM Bool := do
  let st ← read
  return (e.find? fun x => x.isConstOf st.G || x == st.f || x == st.k || x == st.s ||
    (x.isFVar && sc.contains x.fvarId!)).isSome

/-- The recursive call `G k lvl (site d s) f t' t`. -/
def callOf (e : Expr) : ReadM Tm := do
  let st ← read
  let some (_, t') := st.snd | fail m!"a call where the second list is empty: `{e}`"
  let args := e.getAppArgs
  let n := st.lead.size
  unless args.size == n + 6 do fail m!"a recursive call missing arguments: `{e}`"
  unless args.extract 0 n == st.lead && args[n]! == st.k && args[n + 1]! == st.lvl
      && args[n + 3]! == st.f && args[n + 4]! == t' && args[n + 5]! == st.t do
    fail m!"a recursive call that is not the level's, at its fuel and function, on the two tails: `{e}`"
  return .call (← digitOf args[n + 2]!)

/-- The head's call `f (site a s) h (site b s) h'`. -/
def headOf (e : Expr) : ReadM Tm := do
  let st ← read
  let some (h', _) := st.snd | fail m!"a call where the second list is empty: `{e}`"
  let args := e.getAppArgs
  unless args.size == 4 do fail m!"the head's function not applied at its two arrows: `{e}`"
  unless args[1]! == st.h && args[3]! == h' do
    fail m!"the head's function on something beside the two heads: `{e}`"
  let a ← digitOf args[0]!
  return .head a (← digitOf args[2]!)

/-- The wrapping of a term as a result, by its type. -/
def wrap (ty e : Expr) : ReadM Expr := do
  let st ← read
  if ← isDefEq ty st.lst then return mkApp3 (mkConst ``Two.ofL) st.γ st.inst e
  if ← isDefEq ty st.γ then return mkApp2 (mkConst ``Two.ofE) st.γ e
  fail m!"a term that is neither a result nor an element of one: `{e}`"

/-- The side of a result a term reads, by its type. -/
def side (ty x : Expr) : ReadM Expr := do
  let st ← read
  if ← isDefEq ty st.lst then return mkApp2 (mkConst ``Two.lst) st.γ x
  if ← isDefEq ty st.γ then return mkApp2 (mkConst ``Two.elt) st.γ x
  fail m!"a call's result of another type inside an operation"

/-- Adds an operation on the results `rs`, closed over the heads, and returns its number. -/
def addOp (rs : Array Expr) (e : Expr) : ReadM Nat := do
  let st ← read
  let allowed := st.lead ++ #[st.h] ++ (st.snd.map (#[·.1])).getD #[] ++ rs
  if let some x := (collectFVars {} e).fvarIds.find? fun x => !allowed.contains (.fvar x) then
    fail m!"an operation on results that mentions `{Expr.fvar x}`, beside the heads: `{e}`"
  -- the abstracted results are locals of no context: closed here
  let g := rs.foldr (fun _ b => .lam `r st.two b .default) (e.abstract rs)
  let some l := (← get).ops[rs.size]? | fail m!"an operation on {rs.size} results (at most two are read): `{e}`"
  modify fun s => { s with ops := s.ops.set! rs.size (l.push g) }
  return l.size

/-- The reads of the `i`-th enclosing binding written in a term. -/
def refsTo (i : Nat) : Tm → Nat
  | .ref j => if i == j then 1 else 0
  | .call _ | .head _ _ | .op0 _ => 0
  | .letV v b | .letC v b => refsTo i v + refsTo (i + 1) b
  | .op1 _ x => refsTo i x
  | .op2 _ x y => refsTo i x + refsTo i y

/-- The calls written in a term: each supply's digit, and what it is given to. -/
def written : Tm → List (Nat × Tgt)
  | .call d => [(d, .self)]
  | .head a b => [(a, .arrow 0 a b), (b, .arrow 1 a b)]
  | .ref _ | .op0 _ => []
  | .letV v b | .letC v b | .op2 _ v b => written v ++ written b
  | .op1 _ x => written x

/-- The nesting the reader follows. Past it the reader refuses: a limit of the analysis. -/
def depthLimit : Nat := 200

/-- The refusal at the limit. -/
def tooDeep {α : Type} : ReadM α := fail m!"it nests deeper than {depthLimit} terms (an analysis limit)"

/-- Reads `b` under a binding. Every read of the binding in `b` is one in the data. -/
def bind (sc : Scope) (n : Name) (t b : Expr) (k : Scope → Expr → ReadM Tm) : ReadM Tm :=
  withLocalDeclD n t fun x => do
    let b := b.instantiate1 x
    let c ← k (x.fvarId! :: sc) b
    unless refsTo 0 c == countIn x b do
      fail m!"`{n}` is read {countIn x b} times, and {refsTo 0 c} of the reads are understood: `{b}`"
    return c

mutual

/-- A term over results. -/
def readTm (sc : Scope) (e : Expr) : Nat → ReadM Tm
  | 0 => tooDeep
  | n + 1 => do
    let e := e.consumeMData
    if let some c ← leaf? sc e n then return c
    let ty ← inferType e
    let (e', found) ← (holes sc e n).run #[]
    let e' ← wrap ty e'
    match found with
    | #[] => return .op0 (← addOp #[] e')
    | #[(x, c)] => return .op1 (← addOp #[x] e') c
    | #[(x, c), (y, c')] => return .op2 (← addOp #[x, y] e') c c'
    | _ => fail m!"an operation on {found.size} results (at most two are read): `{e}`"

/-- A term that is a call, a read, a run, or a binding. -/
def leaf? (sc : Scope) (e : Expr) : Nat → ReadM (Option Tm)
  | 0 => tooDeep
  | n + 1 => do
    let st ← read
    if e.getAppFn.isConstOf st.G then return some (← callOf e)
    if e.getAppFn == st.f then return some (← headOf e)
    let ref (x : FVarId) : Option Tm := (sc.idxOf? x).map .ref
    if e.isFVar then
      if let some r := ref e.fvarId! then return some r
    if e.isApp && e.appFn!.isFVar then
      if let some r := ref e.appFn!.fvarId! then
        unless e.appArg!.isConstOf ``Unit.unit do
          fail m!"a delayed result run at an argument other than `()`: `{e}`"
        return some r
    let some (x, t, v, b) := asLet? e | return none
    unless ← mentions sc v do return some (← readTm sc (b.instantiate1 v) n)
    if (← isDefEq t st.lst) || (← isDefEq t st.γ) then
      let cv ← readTm sc v n
      return some (.letV cv (← bind sc x t b fun sc b => readTm sc b n))
    match v.consumeMData with
    | .lam _ d body _ =>
      unless d.isConstOf ``Unit && !body.hasLooseBVars do
        fail m!"a bound function containing a call, not a delayed result: `{v}`"
      let cv ← readTm sc body n
      return some (.letC cv (← bind sc x t b fun sc b => readTm sc b n))
    | _ => fail m!"a bound value containing a call that is neither a result nor a delayed one: `{v}`"

/-- The operation around the results of `e`, each replaced by a side of a new local. -/
def holes (sc : Scope) (e : Expr) : Nat → StateT (Array (Expr × Tm)) ReadM Expr
  | 0 => tooDeep
  | n + 1 => do
    let e := e.consumeMData
    unless ← mentions sc e do return e
    if let some c ← leaf? sc e n then
      -- the local outlives this call: it is abstracted by `addOp`
      let x := mkFVar (← mkFreshFVarId)
      let x' ← side (← inferType e) x
      modify (·.push (x, c))
      return x'
    match e with
    | .app f a =>
      let part (e : Expr) : StateT (Array (Expr × Tm)) ReadM Expr := do
        -- an argument that is itself a result, under its own operation
        let ty ← inferType e
        let st ← read
        if (← mentions sc e) && ((← isDefEq ty st.lst) || (← isDefEq ty st.γ)) then
          let c ← readTm sc e n
          let x := mkFVar (← mkFreshFVarId)
          let x' ← side ty x
          modify (·.push (x, c))
          return x'
        holes sc e n
      return .app (← holes sc f n) (← part a)
    | .proj s i x => return .proj s i (← holes sc x n)
    | _ => fail m!"a call or a bound result under a binder, handed to a function whose runs of it \
        are not known: `{e}`"

end

/-- One arm: its data and its operations. -/
def readArm (st : Fixed) (e : Expr) : MetaM (Tm × Expr) := do
  let (c, out) ← ((readTm [] e depthLimit).run st).run {}
  let two := st.two
  let mut args := #[← mkAppM ``Two.ofL #[mkApp (mkConst ``_root_.List.L.fail) st.γ]]
  let mut ty := two
  for l in out.ops do
    args := args.push (← mkListLit ty l.toList)
    ty ← mkArrow two ty
  let ops ← mkAppM ``Cleap.Bridge.V21Occ.Ops.ofLists args
  return (c, ← mkLambdaFVars (st.lead ++ #[st.h] ++ (st.snd.map (#[·.1])).getD #[]) ops)

/-- **Nothing is lost** between the step and the data: `e` is the `cons` arm of the equation, `e'` the
same with its supplies inlined, and `calls` the calls written in the data. -/
def conserved (st : Fixed) (e e' : Expr) (calls : List (Nat × Tgt)) : MetaM Unit := do
  let recs := calls.countP (·.2 == .self)
  let sups := calls.length
  let heads := (sups - recs) / 2
  for (y, n) in [(mkConst st.G, recs), (st.k, recs), (st.f, recs + heads), (st.s, sups)] do
    unless countIn y e' == n do
      refuse st.G m!"its step mentions `{y}` {countIn y e'} times, and the calls read from it {n} times"
    unless y == st.s || countIn y e == countIn y e' do refuse st.G m!"a bound supply mentions `{y}`"

/-- The levels of a lifted matcher on a list run a continuation once: the reason when they may not. -/
def matcherFault (M : Expr) : MetaM (Option MessageData) := do
  let .const (.str m "L") _ := M.getAppFn | return some m!"`{M}` is not a lifted matcher"
  let MG := m ++ `G
  unless (← getEnv).contains MG do return some m!"`{M}` has no level `{MG}`"
  let g := mkAppN (mkConst MG) M.getAppArgs
  let clsL ← try mkAppM ``V21ListCase.IsCaseListL #[M, g]
    catch _ => return some m!"`{M}` is not a matcher on a list with a continuation for each constructor"
  for cls in [clsL, ← mkAppM ``V21ListCase.IsCaseListG #[g]] do
    if let some why ← V21Exact.exactly cls #[m ++ `L, MG] then
      return some m!"`{M}` may run a continuation otherwise than once: {why}"
  return none

/-- The fuel level `u.L` makes one call of `u.G`, as written: the reason when it may not. -/
def fuelFault (u : Name) : MetaM (Option MessageData) := do
  let L := u ++ `L
  let G := u ++ `G
  unless (← getEnv).contains L do return some m!"there is no `{L}`"
  forallTelescope (← inferType (mkConst L)) fun xs _ => do
    let lead ← xs.filterM fun x => return !(← x.fvarId!.getBinderInfo).isExplicit
    let cls ← try mkAppM ``IsZipL #[mkAppN (mkConst L) lead, mkAppN (mkConst G) lead]
      catch _ => return some m!"`{L}` does not take a supply, a function of two arrows and two lists"
    V21Exact.exactly cls #[L, G]

/-- **The occurrences of the `cons` step of a level of the class, before inlining.** -/
def readStep (G : Name) : MetaM Reading := withoutModifyingEnv do
  let some eqDef ← getUnfoldEqnFor? G (nonRec := true) | refuse G m!"it has no unfolding equation"
  forallTelescope (← inferType (mkConst eqDef)) fun xs b => do
    let some (_, _, r) := b.eq? | refuse G m!"`{eqDef}` is not an equation"
    let lead ← xs.filterM fun x => return !(← x.fvarId!.getBinderInfo).isExplicit
    let n := lead.size
    unless xs.size == n + 6 && xs.extract 0 n == lead do
      refuse G m!"it isn't a level of the class (six arguments after its types)"
    let level := mkAppN (mkConst G) lead
    let cls ← try mkAppM ``IsZipG #[level]
      catch _ => refuse G m!"it isn't a level of the class (a supply, a function of two arrows, \
        two lists)"
    if let some why ← V21Exact.exactly cls #[G] then refuse G why
    let x := xs[n + 5]!
    let y := xs[n + 4]!
    let α := (← inferType x).appArg!
    let β := (← inferType y).appArg!
    let γ := (← inferType (mkAppN level (xs.extract n xs.size))).appArg!
    let inst ← synthInstance (← mkAppM ``KicsLean.NonDet #[γ])
    let tail ← inferType x
    withLocalDeclD `h α fun h => withLocalDeclD `t tail fun t => do
      let .reduced e₀ ← reduceMatcher? (r.replaceFVar x (mkApp3 (mkConst ``_root_.List.L.cons) α h t)) |
        refuse G m!"its body is not a match on the first list"
      let e := (Cleap.Meta.PairGen.zetaSupplies e₀).consumeMData
      let st : Fixed := ⟨G, lead, xs[n]!, xs[n + 1]!, xs[n + 2]!, xs[n + 3]!, h, t, none, γ, inst⟩
      let args := e.getAppArgs
      unless e.getAppFn.isConst && args.size ≥ 4 && args.back! == y && args[args.size - 4]! == st.lvl do
        refuse G m!"its step is not a matcher on the second list, at the step's fuel: `{e}`"
      let M := mkAppN e.getAppFn (args.extract 0 (args.size - 4))
      if let some z := (collectFVars {} M).fvarIds.find? fun z => !lead.contains (.fvar z) then
        refuse G m!"its matcher mentions `{Expr.fvar z}`"
      if let some why ← matcherFault M then refuse G m!"its matcher {why}"
      let .lam _ _ c₀ _ := args[args.size - 3]!.consumeMData |
        refuse G m!"a continuation that is not written in the step: `{args[args.size - 3]!}`"
      if c₀.hasLooseBVars then refuse G m!"a continuation that reads its unit argument"
      let (tNil, opsNil) ← readArm st c₀
      let c₁ := args[args.size - 2]!.consumeMData
      let .lam _ _ (.lam _ _ c₁' _) _ := c₁ |
        refuse G m!"a continuation that is not written in the step: `{c₁}`"
      let tail ← inferType y
      withLocalDeclD `h' β fun h' => withLocalDeclD `t' tail fun t' => do
        let (tCons, opsCons) ← readArm { st with snd := some (h', t') } (c₁'.instantiateRev #[h', t'])
        let step : Step := ⟨tNil, tCons⟩
        conserved st e₀ e (written tNil ++ written tCons)
        return { step, opsNil, opsCons, matcher := ← mkLambdaFVars lead M }

/-- **The two readers agree**: the calls written in the data are the occurrences the validator reads,
each supply at its digit, given to the level or to an arrow of the one parameter. The reason when
they don't. -/
def agrees (G : Name) (B : Step) : MetaM (Option MessageData) := do
  let mine := (written B.nil ++ written B.cons).map fun (d, t) => ([d], match t with
    | .self => none
    | .arrow i _ _ => some i)
  let theirs ← (← Cleap.Meta.PairGen.readOccs G).mapM fun o => do
    match o.kind with
    | .delegate .self => return (o.path, none)
    | .delegate (.param _) => return (o.path, some 0)
    | .delegate (.value ⟨.param _, i⟩) => return (o.path, some i)
    | k => throwError "the validator reads a use of another kind in `{G}`: {repr k}"
  if mine.isPerm theirs then return none
  return some m!"the calls read are {mine}, and the validator's {theirs}"

/-- `#nested_occurrences G`: the data read from `G`, or the refusal. Emits nothing. -/
elab "#nested_occurrences " g:ident : command => Lean.Elab.Command.liftTermElabM do
  let r ← readStep g.getId
  logInfo m!"{repr r.step}; once per path: {r.step.linear}"

end Cleap.Bridge.V22Read
