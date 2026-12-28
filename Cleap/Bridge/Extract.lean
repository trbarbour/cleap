import Lean
import Cleap.Source.RecursionTwo
import Cleap.Source.Syntax
import Cleap.Placeholders
import Cleap.Bridge.CheckedOp
import Cleap.Meta.Ext
import Cleap.Meta.LetNames
library_module bridge

/-!
# Cleap.Bridge.Extract: from a `@[logic]` declaration to a source term (doc/TASK-S2.md, V7)

`source% d` elaborates to the `Cleap.Source.Tm [] a` that the declaration `d` denotes. It reads
the skeleton `LogicSkel.d`, the plain-typed definition that the lifter itself reads (D6), and
not the lifter's output, so the two sides of a paired theorem are not derived from one
already-transformed case tree (ADOPTION S2).

**Fragment.** Types: a data type with exactly two constructors and no fields (read as `bit`,
constructor 0 as `zero`); since step S3 a Peano-shaped type, with one constructor without
fields and one whose single field has the type itself (read as `nat`); and `Prod` of such
types. Terms:

| Skeleton | Source term |
| --- | --- |
| `let x := e; b`, `have x := e; b` | `let_ e b`, with `x` a de Bruijn index |
| a bound variable | `var`, its index counted from the innermost binder |
| `Logic.choice n a (fun _ => b)` | `choice a b` |
| `Logic.failed` | `failed` |
| constructor 0, constructor 1 | `zero`, `one` |
| `(a, b)` | `pair a b` |
| `match s with \| c₀ => t \| c₁ => f`, on `bit` | `caseBit s t f` (alternatives in either order) |
| `match s with \| (a, b) => body`, where `body` first inspects `a` or `b`, or (G15.1) `s` is an unknown | `let_ s body`, with `a` read as `fst #0` and `b` as `snd #0` |
| `(fun x => b) a` | `let_ a b`: a source redex binds its argument once |
| (A12) `(fun x => b) a`, where `a` is a variable and `b` doesn't use `x` | `b` |
| (G8.1) `p.1`, `p.2` outside an `atom!` operand | `fst p`, `snd p` (lazy: an undefined other field is not observed) |
| (S3) the constructors of a Peano-shaped type | `nzero`, `succ e` |
| (S3) `match s with \| z => t \| s n => f`, on a Peano-shaped type | `caseNat s t f`, with `n` bound |
| (A7) `match s with \| z => t \| s z => a \| s (s w) => b`, on such a type, and any match that inspects as much | `caseNat s t (caseNat #0 a b)`: the predecessor is inspected where the compiled match inspects it (`numMatchOf`) |
| (S3) `Logic.free` | `free` |
| (S3) `a =:= b` (`Logic.unify a b`) | `eq a b` |
| (S3) `c &> x` (`Logic.ensure c x`) | `guard c x` |
| (V2.4) `f a₁ … aₙ`, `f` a structural recursion on a number with one recursive call | `recNat x z step` (`recCallOf`), non-variable arguments first bound by `let` |
| (A8) such an `f` with the alternatives `z`, `s z` and `s (s n)`, its one call at `n` | `rec2 x z o step` (`recTwoOf`), a defined term |
| (V2.4) `if h : c then g … h else failed` with a registered `CheckedOp` | `checked o x y` (`checkedOf`) |
| (B2.4) `f a₁ … aₙ`, `f` a non-recursive `@[logic]` declaration read open | `let_ a₁ (… (let_ aₙ body))` (`callOf`), `body` the open term of `f` |

A recursion is read only when its pre-definition (`Structural.eqnInfoExt`, as the lifter reads
it) is a `match` on its parameters that decides on the recursive one alone, and its successor
alternative calls it once, on the predecessor and alternative calls it once, on the predecessor and the unchanged other parameters; or it has three
alternatives and the third calls it once, two below (step A8). Mutual and
well-founded recursion, several recursive calls, a recursion on a non-number and an alternative
that reads the recursive parameter are refused. A checked conditional is read only when a
`CheckedOp` instance proves, against `Op2.eval`, that its condition and callee compute the
operation (`Cleap.Bridge.CheckedOp`); the reader trusts no callee name.

**Annotations** (step REP145). Lean puts `save_info` around a `match` on an expression, for the editor. A definition is read
without its annotations (`bare`), so a `match` may stand inside another one without a name of its own.

A pair match is a `let` of its scrutinee because a `match` evaluates the scrutinee once: the
two pattern variables must observe one value (call-time choice). A `match` also demands the
pair, which a source `let` does not; the two agree only when the body inspects a field before
anything else (`headDemands`), or when the scrutinee is `free` or bound to it (step G15.1: an unknown
pair always has its constructor, `isUnknown`), so other pair matches are rejected. Anything else, such as a call
to a definition that is not `@[logic]`, a `fun` or a nested pattern, is an error naming the
construct.

**Open declarations** (after K2, H13 of doc/REVIEW-K2-DESIGN.md). `source% d` of a declaration
with explicit parameters `p₁ … pₙ` of source types reads its body *open*: a `Tm Γ a` with
`Γ = [tₙ, …, t₁]`, the last parameter innermost (`#0`), as the scope of a `let` would bind them
(`ofDeclOpenWith`). Its pairing is stated over a typed environment and instantiated at a call
by `let` (`Cleap.Bridge.SumToOpen`). A recursive declaration is still read only at its calls,
and the statement reader (`readSource`) still reads closed queries only.

**Calls** (step B2, M4 and M5 of doc/TASK-B2.md). A call `f a₁ … aₙ` of a non-recursive
`@[logic]` declaration is read as `let x₁ := a₁; …; let xₙ := aₙ; body`: each argument bound once,
in the order of `f`'s open context, so `f`'s open pairing applies under the bindings
(`Cleap.Bridge.CallReading`). The callee is first read open on its own, so a callee the reader
refuses is named. An unsaturated application, a callee with a parameter of a function type (a
higher-order argument) and a callee with an implicit or instance parameter are refused.

**Trust.** This reader is unverified meta code. Its output is checked against hand-written
source terms by `rfl` (`Cleap.Bridge.ExtractTests`), and the remaining trusted step is that it
reads the skeleton as Lean means it. The names of binders are used only to report errors:
indices come from binder positions, so shadowing cannot capture (tests X2).
-/

namespace Cleap.Bridge.Extract

open Lean Meta Elab Term

/-- A binder in scope: a real source binder, or a pattern variable of a pair match, which stands
for a projection of the binder that holds the scrutinee. -/
inductive Entry where
  /-- A source binder of type `ty` (an `Expr` of type `Cleap.Source.Ty`); `unknown` when a `let` binds it to
  `free` (step G15.1). -/
  | binder (fv : FVarId) (ty : Expr) (unknown : Bool := false)
  /-- The first (`true`) or second field of the pair bound by the binder `pairFv`. -/
  | proj (fv : FVarId) (first : Bool) (pairFv : FVarId)

/-- The scope, innermost first. Only `binder` entries count towards de Bruijn indices. -/
abbrev Scope := List Entry

/-- The reader's monad: it collects the `CheckedOp` instances it chose. -/
abbrev ReadM := StateRefT (Array Expr) MetaM

def Entry.fvarId : Entry → FVarId
  | .binder fv .. => fv
  | .proj fv _ _ => fv

/-- The source context `Γ` of a scope: the types of its binders, innermost first. -/
def ctxExpr : Scope → MetaM Expr
  | [] => mkAppOptM ``List.nil #[some (mkConst ``Cleap.Source.Ty)]
  | .binder _ ty _ :: s => do mkAppM ``List.cons #[ty, ← ctxExpr s]
  | .proj .. :: s => ctxExpr s

/-- The constructors of a two-constant type, or `none` if the type is not of that shape. -/
def bitCtors? (ty : Expr) : MetaM (Option (Name × Name)) := do
  let ty ← whnf ty
  let .const n _ := ty.getAppFn | return none
  unless ty.getAppNumArgs == 0 do return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  match info.ctors with
  | [c₀, c₁] =>
    let n₀ := (← getConstInfoCtor c₀).numFields
    let n₁ := (← getConstInfoCtor c₁).numFields
    if n₀ == 0 && n₁ == 0 && info.numParams == 0 && info.numIndices == 0 then
      return some (c₀, c₁)
    else return none
  | _ => return none

/-- The constructors of a Peano-shaped type, zero first: no parameters or indices, two
constructors, one without fields and one whose only field has the type itself (step S3). -/
def natCtors? (ty : Expr) : MetaM (Option (Name × Name)) := do
  let ty ← whnf ty
  let .const n _ := ty.getAppFn | return none
  unless ty.getAppNumArgs == 0 do return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  unless info.numParams == 0 && info.numIndices == 0 do return none
  let succLike (c : Name) : MetaM Bool := do
    let ci ← getConstInfoCtor c
    unless ci.numFields == 1 do return false
    forallTelescopeReducing ci.type fun xs _ => do
      let fty ← whnf (← inferType xs[0]!)
      return fty.isConstOf n
  match info.ctors with
  | [c₀, c₁] =>
    let n₀ := (← getConstInfoCtor c₀).numFields
    let n₁ := (← getConstInfoCtor c₁).numFields
    if n₀ == 0 && (← succLike c₁) then return some (c₀, c₁)
    if n₁ == 0 && (← succLike c₀) then return some (c₁, c₀)
    return none
  | _ => return none

/-- A definition's value without its annotations, which mean nothing. -/
def bare (e : Expr) : CoreM Expr := Core.transform e (pre := fun
  | .mdata _ e => return .visit e
  | _ => return .continue)

/-- The source type of a skeleton type. Structural on a depth bound, as every recursion here
is: the metaprograms of this library are total (check C1 exempts none of them). -/
def tyOfAux : Nat → Expr → MetaM Expr
  | 0, ty => throwError "source%: type too deep{indentExpr ty}"
  | fuel + 1, ty => do
  if (← bitCtors? ty).isSome then return mkConst ``Cleap.Source.Ty.bit
  if (← natCtors? ty).isSome then return mkConst ``Cleap.Source.Ty.nat
  let ty' ← whnf ty
  if ty'.isAppOfArity ``Prod 2 then
    return mkApp2 (mkConst ``Cleap.Source.Ty.pair) (← tyOfAux fuel ty'.appFn!.appArg!)
      (← tyOfAux fuel ty'.appArg!)
  throwError "source%: unsupported type{indentExpr ty}\n(only a type with two constants, a Peano-shaped type, and pairs of such types)"

/-- The source type of a skeleton type. -/
def tyOf (ty : Expr) : MetaM Expr := tyOfAux 64 ty

/-- The de Bruijn variable of the binder `fv`: an `Expr` of type `Var Γ a`. -/
def varOf (fv : FVarId) : Scope → MetaM Expr
  | [] => throwError "source%: internal error, a variable is not in scope"
  | .binder fv' ty _ :: s => do
    if fv' == fv then
      mkAppOptM ``Cleap.Source.Var.here #[some (← ctxExpr s), some ty]
    else
      let x ← varOf fv s
      mkAppOptM ``Cleap.Source.Var.there #[none, none, some ty, some x]
  | .proj .. :: s => varOf fv s

/-- Which alternative of a one-discriminant matcher handles constructor `c`: apply the matcher
to `c` and to fresh alternatives, reduce, and see which alternative is the head. -/
def altFor (m : MatcherApp) (c : Name) : MetaM Nat := do
  let f := mkAppN (mkConst m.matcherName m.matcherLevels.toList) (m.params.push m.motive)
  -- A constructor with fields (the successor, step S3) is applied to fresh variables.
  forallTelescopeReducing (← inferType (mkConst c)) fun fields _ => do
  let cv := mkAppN (mkConst c) fields
  let ty ← instantiateForall (← inferType f) #[cv]
  forallBoundedTelescope ty m.alts.size fun alts _ => do
    let r ← whnfD (mkAppN (mkApp f cv) alts)
    let some k := alts.findIdx? (· == r.getAppFn)
      | throwError "source%: cannot tell which alternative handles {c}"
    return k

/-- The operands of a literal linear expression `Logic.Lin` (step P11). -/
def linOperands : Nat → Expr → MetaM (Array Expr)
  | 0, _ => return #[]
  | fuel + 1, l => do
    let l ← instantiateMVars l
    if l.isAppOfArity ``Logic.Lin.cons 4 then
      return #[← instantiateMVars (l.getArg! 2)] ++ (← linOperands fuel (l.getArg! 3))
    return #[]

/-- Whether `e` is strict in one of the variables `vs`: before anything else it is one of
them, or it is a `match` whose scrutinee is. Then every non-bottom observation of `e`
demands that variable, so reading a pair `match` as a lazy `let` loses no demand: in the
source, `fst p` derives a non-bottom value only if `p` derives a pair (Codex on PR 44).

Since step P11 (Fable's ruling 2b) also a guard `atom!(…) &> t` whose atom has one of them as an
operand: the guard derives a non-bottom value only if its atom holds, the atom holds only if each
operand derives a number, and `fst p` derives a number only if `p` derives a pair. -/
def headDemands (vs : Array FVarId) : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | fuel + 1, e => do
    match (← instantiateMVars e).headBeta with
    | .fvar f => return vs.contains f
    | e' =>
      if e'.isAppOfArity ``Logic.ensure 3 then
        let c ← instantiateMVars e'.appFn!.appArg!
        if c.isAppOfArity ``Logic.atom 3 then
          return (← linOperands fuel c.appArg!).any fun x => x.isFVar && vs.contains x.fvarId!
        return false
      let some m ← matchMatcherApp? e' | return false
      unless m.discrs.size == 1 do return false
      headDemands vs fuel m.discrs[0]!

/-- Which alternative of the matcher `m` handles the discriminants `ds`, and with which
arguments: apply it to fresh alternatives, reduce, and read the head (V2.4). -/
def altWith (m : MatcherApp) (ds : Array Expr) : MetaM (Option (Nat × Array Expr)) := do
  let f := mkAppN (Lean.mkConst m.matcherName m.matcherLevels.toList) (m.params.push m.motive)
  let ty ← instantiateForall (← inferType f) ds
  forallBoundedTelescope ty m.alts.size fun alts _ => do
    let r ← whnfD (mkAppN (mkAppN f ds) alts)
    let some k := alts.findIdx? (· == r.getAppFn) | return none
    let rargs := r.getAppArgs
    if rargs.any (fun a => alts.any (a.containsFVar ·.fvarId!)) then return none
    return some (k, rargs)

/-- The source term of the alternative a number match gives at the constructor term `v` (step A7).
Its argument is what the compiled match passes it: `Unit`, the variable `v` ends in (a binder of
`s`), or a value built on it, when a pattern `p` or `succ p` stands where the match already inspected
further. Such a value is bound by a `let`, once, if the alternative reads it. -/
def numAltOf (rec : Scope → Expr → ReadM Expr) (s : Scope) (m : MatcherApp) (k : Nat)
    (args : Array Expr) : ReadM Expr := do
  let a := m.alts[k]!
  unless m.altNumParams[k]! == 1 && args.size == 1 && a.isLambda do
    throwError "source%: unsupported alternative{indentExpr a}"
  let x := args[0]!
  let ty ← inferType x
  if (← whnf ty).isConstOf ``PUnit then
    if a.bindingBody!.hasLooseBVars then throwError "source%: unsupported alternative{indentExpr a}"
    return ← rec s a.bindingBody!
  if x.isFVar || !a.bindingBody!.hasLooseBVars then return ← rec s (a.beta #[x])
  withLetDecl a.bindingName! ty x fun p => do rec s (← mkLetFVars #[p] (a.beta #[p]))

/-- **A `match` on a number, read by what it inspects** (step A7, Z2). The compiled match is applied
to constructors and reduced (`altWith`). At `succ p` with `p` a variable, either an alternative is
given, and the predecessor is not inspected: the source is one case. Or the match is stuck on `p`:
the source is a second case, on the predecessor, whose branches are what the match gives at `succ 0`
and at `succ (succ w)`. So the source term inspects the predecessor exactly where the compiled match
does, also where Lean merged alternatives. A match stuck on `w` too inspects further and is refused;
four alternatives would be a third case, read the same way (Z7). -/
def numMatchOf (rec : Scope → Expr → ReadM Expr) (s : Scope) (e : Expr) (m : MatcherApp)
    (cz cs : Name) : ReadM Expr := do
  let d := m.discrs[0]!
  let dty ← inferType d
  let natTy := Lean.mkConst ``Cleap.Source.Ty.nat
  let zero := Lean.mkConst cz
  let succ (x : Expr) := mkApp (Lean.mkConst cs) x
  let some (kz, az) ← altWith m #[zero]
    | throwError "source%: cannot tell which alternative handles {cz}{indentExpr e}"
  let ez ← numAltOf rec s m kz az
  let ed ← rec s d
  withLocalDeclD `p dty fun p => do
    let s₁ := .binder p.fvarId! natTy :: s
    if let some (ks, as) ← altWith m #[succ p] then
      return ← mkAppM ``Cleap.Source.Tm.caseNat #[ed, ez, ← numAltOf rec s₁ m ks as]
    let some (k₁, a₁) ← altWith m #[succ zero]
      | throwError "source%: cannot tell which alternative handles `{cs} {cz}`{indentExpr e}"
    let e₁ ← numAltOf rec s₁ m k₁ a₁
    withLocalDeclD `w dty fun w => do
      let some (k₂, a₂) ← altWith m #[succ (succ w)]
        | throwError "source%: a `match` on a number that inspects the predecessor of its \
            predecessor (more than the three alternatives `{cz}`, `{cs} {cz}`, `{cs} ({cs} w)`) is not \
            in the fragment{indentExpr e}"
      let e₂ ← numAltOf rec (.binder w.fvarId! natTy :: s₁) m k₂ a₂
      let f ← mkAppM ``Cleap.Source.Tm.caseNat #[← rec s₁ p, e₁, e₂]
      mkAppM ``Cleap.Source.Tm.caseNat #[ed, ez, f]

/-- Whether `d` is a variable that a `let` binds to `free` (step G15.1). A `match` on such a pair demands
nothing: an unknown pair always has its constructor, whatever its fields are, so the `match` and the source
`let` give the same results also where no field is read (`Cleap.Bridge.G15Open.unknown_opens`). -/
def isUnknown (s : Scope) (d : Expr) : Bool :=
  d.isFVar && s.any fun
    | .binder fv _ unknown => unknown && fv == d.fvarId!
    | .proj .. => false

/-- The source term of a `match` (see the module doc), given the reader for subterms. -/
def matchOf (rec : Scope → Expr → ReadM Expr) (s : Scope) (e : Expr) (m : MatcherApp) :
    ReadM Expr := do
  unless m.discrs.size == 1 && m.remaining.isEmpty do
    throwError "source%: only a `match` on one scrutinee is in the fragment{indentExpr e}"
  let d := m.discrs[0]!
  let dty ← inferType d
  if let some (c₀, c₁) ← bitCtors? dty then
    unless m.alts.size == 2 do throwError "source%: a `match` on a bit needs two alternatives"
    let k₀ ← altFor m c₀
    let k₁ ← altFor m c₁
    let branch (k : Nat) : ReadM Expr := do
      let a := m.alts[k]!
      unless m.altNumParams[k]! == 1 && a.isLambda && !a.bindingBody!.hasLooseBVars do
        throwError "source%: unsupported alternative{indentExpr a}"
      rec s a.bindingBody!
    return ← mkAppM ``Cleap.Source.Tm.caseBit #[← rec s d, ← branch k₀, ← branch k₁]
  if let some (cz, cs) ← natCtors? dty then
    return ← numMatchOf rec s e m cz cs
  let dty' ← whnf dty
  if dty'.isAppOfArity ``Prod 2 then
    unless m.alts.size == 1 && m.altNumParams[0]! == 2 do
      throwError "source%: only the pattern `(a, b)` is in the fragment for a pair{indentExpr e}"
    let pty ← tyOf dty
    let ed ← rec s d
    let unknown := isUnknown s d || ed.isAppOf ``Cleap.Source.Tm.free
    return ← withLocalDeclD `p dty fun p => do
      lambdaBoundedTelescope m.alts[0]! 2 fun xs body => do
        unless xs.size == 2 do throwError "source%: unsupported pair alternative"
        -- Step G15.1 (Y3): matching an unknown demands nothing of it, so there the condition is not asked.
        let demands ← headDemands (xs.map (·.fvarId!)) 64 body
        unless unknown || demands do
          throwError "source%: a pair `match` whose body does not first inspect a field is not in the fragment: the `match` demands the pair, a source `let` would not{indentExpr e}"
        let s' := .proj xs[1]!.fvarId! false p.fvarId! :: .proj xs[0]!.fvarId! true p.fvarId! ::
          .binder p.fvarId! pty :: s
        mkAppM ``Cleap.Source.Tm.let_ #[ed, ← body |> rec s']
  throwError "source%: a `match` on an unsupported type{indentExpr dty}"

/-- `x` is a variable bound as a binder (not a pair projection) in `s`. -/
def isBoundVar (s : Scope) (x : Expr) : Bool :=
  if x.isFVar then
    match s.find? (·.fvarId == x.fvarId!) with
    | some (.binder ..) => true
    | _ => false
  else false

/-- An operand of an `atom!` as the reader binds it (step P11): a binder, or a field of a pair
binder. -/
inductive AtomOperand where
  | var (fv : FVarId)
  | field (pairFv : FVarId) (first : Bool)

/-- What an `atom!` operand `x` is in `s`: a binder; a pattern variable of a pair `match` (a
field of the binder that holds the scrutinee); or `Prod.fst p`, `Prod.snd p` of a pair binder
`p` (step P11, Fable's ruling 2b). Anything else, a nested projection or a projection of a
non-variable, is none. -/
def atomOperand? (s : Scope) (x : Expr) : Option AtomOperand :=
  if x.isFVar then
    match s.find? (·.fvarId == x.fvarId!) with
    | some (.binder ..) => some (.var x.fvarId!)
    | some (.proj _ first p) => some (.field p first)
    | none => none
  else if (x.isAppOfArity ``Prod.fst 3 || x.isAppOfArity ``Prod.snd 3) && x.appArg!.isFVar then
    match s.find? (·.fvarId == x.appArg!.fvarId!) with
    | some (.binder ..) => some (.field x.appArg!.fvarId! (x.isAppOfArity ``Prod.fst 3))
    | _ => none
  else none

/-- The occurrences of the constant `c` as an application head in `e` (each with its arguments). -/
def callsOf (c : Name) (e : Expr) : Array Expr :=
  let rec go : Nat → Expr → Array Expr → Array Expr
    | 0, _, acc => acc
    | fuel + 1, e, acc =>
      if e.getAppFn.isConstOf c then
        e.getAppArgs.foldl (fun acc a => go fuel a acc) (acc.push e)
      else
        match e with
        | .app f a => go fuel a (go fuel f acc)
        | .lam _ t b _ => go fuel b (go fuel t acc)
        | .forallE _ t b _ => go fuel b (go fuel t acc)
        | .letE _ t v b _ => go fuel b (go fuel v (go fuel t acc))
        | .mdata _ b => go fuel b acc
        | .proj _ _ b => go fuel b acc
        | _ => acc
  go (e.approxDepth.toNat + 1) e #[]

/-- **A recursion that steps by two** (step A8, Z6, Z7). The `match` of the recursion `c`
inspects the predecessor of the recursive parameter: its alternatives are `zero`, `succ zero` and
`succ (succ n)`, and there is one recursive call, at `n`, with the other parameters unchanged. It is read
as `rec2 x z o step` (`Tm.rec2`; meaning `rec2_iff`): `z` and `o` are the alternatives at zero and one,
`step` the third one with the result at `n` bound to `#0` and `n` to `#1`. Where the third alternative
reads the predecessor of the parameter, that is `succ n`.

The rest is refused by name: a match that inspects `n` too, a call at `succ n`, a call that changes
another argument, and more than one call. Two calls at `n` would share one result here, and in the
program each makes its own choices. -/
def recTwoOf (rec : Scope → Expr → ReadM Expr) (s : Scope) (c : Name) (m : MatcherApp)
    (args ps : Array Expr) (k : Nat) (cz cs : Name) (cty tz eo body : Expr) :
    ReadM Expr := do
  withLocalDeclD `n (← inferType ps[k]!) fun n => do
  let zero := Lean.mkConst cz
  let succ (e : Expr) := mkApp (Lean.mkConst cs) e
  if eo.containsFVar ps[k]!.fvarId! then
    throwError "source%: the alternative `{succ zero}` of a recursion reads the recursive parameter{indentExpr eo}"
  let some (kt, at') ← altWith m (m.discrs.map fun d => if d == ps[k]! then succ (succ n) else d)
    | throwError "source%: the recursion's `match` inspects its recursive parameter below `{succ (succ n)}` (four alternatives or more), which is not in the fragment: a recursion has the alternatives `{zero}` and `{succ n}`, or `{zero}`, `{succ zero}` and `{succ (succ n)}`{indentExpr body}"
  -- A name that a `let` gives to `n` is `n` in the call, as for the lifter (step A11).
  let et := Cleap.Meta.resolveCalls (if · == c then some k else none) (m.alts[kt]!.beta at')
  if et.containsFVar ps[k]!.fvarId! then
    throwError "source%: the alternative `{succ (succ n)}` of a recursion reads the recursive parameter{indentExpr et}"
  unless (callsOf c eo).isEmpty do
    throwError "source%: the alternative `{succ zero}` of a recursion that steps by two calls it again{indentExpr eo}"
  let calls := callsOf c et
  for call in calls do
    let cargs := call.getAppArgs
    if cargs.size == ps.size && cargs[k]! == succ n then
      throwError "source%: a recursion with the alternatives `{zero}`, `{succ zero}` and `{succ (succ n)}` calls itself at `{succ n}`, one below its parameter; it is in the fragment when its call is at `{n}`, two below{indentExpr call}"
    unless cargs.size == ps.size && cargs[k]! == n &&
        (List.range ps.size).all (fun i => i == k || cargs[i]! == args[i]!) do
      throwError "source%: the recursive call must be on `{n}`, two below, with the other parameters unchanged{indentExpr call}"
  unless calls.size == 1 do
    throwError "source%: a recursion with {calls.size} recursive calls is not in the fragment (exactly one){indentExpr et}"
  let natTy := Lean.mkConst ``Cleap.Source.Ty.nat
  let to ← rec s eo
  withLocalDeclD `r (← inferType et) fun r => do
  let et' := et.replace fun x => if x == calls[0]! then some r else none
  let tf ← rec (.binder r.fvarId! cty :: .binder n.fvarId! natTy :: s) et'
  mkAppM ``Cleap.Source.Tm.rec2 #[← rec s args[k]!, tz, to, tf]

/-- **V2.4, a structural recursion on a number** (D38, F8). The call `f a₁ … aₙ` of a
`@[logic]` function whose pre-definition is a `match` on its parameters, with one recursive call
in the successor alternative, on the predecessor and the unchanged other parameters, is read as
`recNat x z step`: `z` is the zero alternative, `step` the successor alternative with the
recursive call bound to `#0` and the predecessor to `#1`. The arguments are variables (others are
first bound by `let`, once each, as the lifter binds them, D27); the recursion's own parameter is
a fresh variable that neither alternative may mention. -/
def recCallOf (rec : Scope → Expr → ReadM Expr) (s : Scope) (e : Expr) (c : Name)
    (ls : List Level) (args : Array Expr) : ReadM Expr := do
  let env ← getEnv
  let some info := Structural.eqnInfoExt.find? env c | throwError "source%: internal error, no recursion info for `{c}`"
  unless info.declNames.size == 1 do
    throwError "source%: mutual recursion (`{c}` with {info.declNames.toList.erase c}) is not in the fragment"
  let value ← bare (info.value.instantiateLevelParams info.levelParams ls)
  let k := info.recArgPos
  -- Bind every argument that is not a variable, once, then read the call on variables.
  unless args.all (isBoundVar s ·) do
    let rec bindArgs : List Expr → Array Expr → Array Expr → ReadM Expr
      | [], acc, xs => mkLetFVars xs (mkAppN (.const c ls) acc)
      | a :: as, acc, xs =>
        if isBoundVar s a then bindArgs as (acc.push a) xs
        else do withLetDecl `a (← inferType a) a fun x => bindArgs as (acc.push x) (xs.push x)
    return ← rec s (← bindArgs args.toList #[] #[])
  lambdaTelescope value fun ps body => do
  unless ps.size == args.size do
    throwError "source%: the recursive call {e} is applied to {args.size} arguments, not {ps.size}"
  for p in ps do
    unless (← p.fvarId!.getBinderInfo).isExplicit do
      throwError "source%: a recursion with implicit parameters is not in the fragment{indentExpr e}"
  let some (cz, cs) ← natCtors? (← inferType ps[k]!)
    | throwError "source%: a recursion on a parameter that is not a number is not in the fragment{indentExpr e}"
  -- The fixed parameters become the caller's variables; the recursive one stays fresh.
  let fixed := (List.range ps.size).filter (· != k)
  let sub := ps.mapIdx fun i p => if i == k then p else args[i]!
  let body := body.replaceFVars ps sub
  let some m ← matchMatcherApp? body
    | throwError "source%: the body of a recursion must be a `match` on its parameters{indentExpr body}"
  unless m.remaining.isEmpty && m.discrs.all (fun d => sub.contains d) do
    throwError "source%: the body of a recursion must be a `match` on its parameters{indentExpr body}"
  let ty ← inferType e
  let cty ← tyOf ty
  let natTy := Lean.mkConst ``Cleap.Source.Ty.nat
  -- The zero alternative.
  let dz := m.discrs.map fun d => if d == ps[k]! then Lean.mkConst cz else d
  let some (kz, az) ← altWith m dz
    | throwError "source%: the recursion's `match` must decide on its recursive parameter alone (a fixed parameter is matched){indentExpr body}"
  let ez := m.alts[kz]!.beta az
  if ez.containsFVar ps[k]!.fvarId! then
    throwError "source%: the zero alternative of a recursion reads the recursive parameter{indentExpr ez}"
  let tz ← rec s ez
  -- The successor alternative, with the predecessor `p`.
  withLocalDeclD `p (← inferType ps[k]!) fun p => do
  let ds := m.discrs.map fun d => if d == ps[k]! then mkApp (Lean.mkConst cs) p else d
  let some (ks, as) ← altWith m ds
    | if let some (ko, ao) ← altWith m (m.discrs.map fun d =>
          if d == ps[k]! then mkApp (Lean.mkConst cs) (Lean.mkConst cz) else d) then
        return ← recTwoOf rec s c m args ps k cz cs cty tz (m.alts[ko]!.beta ao) body
      throwError "source%: the recursion's `match` must decide on its recursive parameter alone (a fixed parameter is matched){indentExpr body}"
  let es := Cleap.Meta.resolveCalls (if · == c then some k else none) (m.alts[ks]!.beta as)
  if es.containsFVar ps[k]!.fvarId! then
    throwError "source%: the successor alternative of a recursion reads the recursive parameter{indentExpr es}"
  let calls := callsOf c es
  unless calls.size == 1 do
    throwError "source%: a recursion with {calls.size} recursive calls is not in the fragment (exactly one)"
  let call := calls[0]!
  let cargs := call.getAppArgs
  unless cargs.size == ps.size && cargs[k]! == p && fixed.all (fun i => cargs[i]! == args[i]!) do
    throwError "source%: the recursive call must be on the predecessor, with the other parameters unchanged{indentExpr call}"
  withLocalDeclD `r ty fun r => do
  let es' := es.replace fun x => if x == call then some r else none
  let tf ← rec (.binder r.fvarId! cty :: .binder p.fvarId! natTy :: s) es'
  mkAppM ``Cleap.Source.Tm.recNat #[← rec s args[k]!, tz, tf]

/-- **V2.4, a checked conditional** (D35, F8). `if h : c then body else failed`, where `c` and
`body` mention exactly two bound number variables, is read as `checked o x y` when an instance
`CheckedOp o z s (fun x y => c) (fun x y h => body)` resolves for exactly one order of the two
variables: a kernel-checked theorem that the condition and the callee compute `o`. -/
def checkedOf (s : Scope) (e : Expr) (args : Array Expr) : ReadM Expr := do
  unless args.size == 5 do throwError "source%: `if h : _ then _ else _` applied to {args.size} arguments"
  let c := args[1]!
  let t := args[3]!
  let el := args[4]!
  unless el.isLambda && !el.bindingBody!.hasLooseBVars && el.bindingBody!.isAppOf ``Logic.failed do
    throwError "source%: a checked conditional's `else` branch must be `failed`{indentExpr e}"
  unless t.isLambda do throwError "source%: unsupported checked conditional{indentExpr e}"
  let ty ← inferType e
  let some (cz, cs) ← natCtors? ty
    | throwError "source%: a checked conditional must return a number{indentExpr e}"
  -- The bound number variables that the condition and the branch mention.
  let mut vs : Array Expr := #[]
  for fv in (collectFVars {} (← instantiateMVars (mkApp2 (mkConst ``Unit.unit) c t))).fvarIds do
    let x := mkFVar fv
    unless isBoundVar s x do
      throwError "source%: a checked conditional's operands must be variables (bind them with `let`){indentExpr e}"
    unless (← natCtors? (← inferType x)).isSome do
      throwError "source%: a checked conditional's operands must be numbers{indentExpr e}"
    unless vs.contains x do vs := vs.push x
  unless vs.size == 2 do
    throwError "source%: a checked conditional must read exactly two distinct variables, not {vs.size}{indentExpr e}"
  let tryOrder (a b : Expr) : MetaM (Option (Expr × Expr)) := do
    let P ← mkLambdaFVars #[a, b] c
    let F ← mkLambdaFVars #[a, b] t
    let o ← mkFreshExprMVar (mkConst ``Cleap.Source.Op2)
    let inst ← mkAppM ``Cleap.Bridge.CheckedOp #[o, mkConst cz, mkConst cs, P, F]
    match ← (try synthInstance? inst catch _ => pure none) with
    | some i => return some (← instantiateMVars o, ← instantiateMVars i)
    | none => return none
  let x := vs[0]!
  let y := vs[1]!
  match ← tryOrder x y, ← tryOrder y x with
  | some (o, i), none =>
    modify (·.push i)
    mkAppM ``Cleap.Source.Tm.checked #[o, ← varOf x.fvarId! s, ← varOf y.fvarId! s]
  | none, some (o, i) =>
    modify (·.push i)
    mkAppM ``Cleap.Source.Tm.checked #[o, ← varOf y.fvarId! s, ← varOf x.fvarId! s]
  | some _, some _ =>
    throwError "source%: a checked conditional registered in both argument orders is ambiguous{indentExpr e}"
  | none, none =>
    throwError "source%: no registered checked operation (`CheckedOp`) for this conditional{indentExpr e}"

/-- **B2.4, a call of a non-recursive declaration** (M4, M5 of doc/TASK-B2.md). The call
`f a₁ … aₙ` of a `@[logic]` declaration `f` that is not a recursion is read as
`let x₁ := a₁; …; let xₙ := aₙ; body`, with `body` the skeleton of `f` over its parameters: each
argument is bound once, in the order of `f`'s open context (`ofDeclOpenWith`), so the open theorem
of `f` applies under those bindings. Refused, each with its own message: a callee with an
implicit or instance parameter or a parameter of a function type (a higher-order argument), a
unsaturated application, and a callee whose body the reader can't read open. -/
def callOf (rec : Scope → Expr → ReadM Expr) (s : Scope) (e : Expr) (c : Name)
    (ls : List Level) (args : Array Expr) : ReadM Expr := do
  let some ci := (← getEnv).find? c | throwError "source%: internal error, no declaration `{c}`"
  -- Messages name the declaration as the user wrote it, not its skeleton.
  let c := Cleap.Meta.publicName (← getEnv) c
  let some v := ci.value? | throwError "source%: `{c}` has no value, so its call can't be read"
  let v ← bare (v.instantiateLevelParams ci.levelParams ls)
  let ty := ci.type.instantiateLevelParams ci.levelParams ls
  let arity ← forallTelescopeReducing ty fun ps _ => do
    for p in ps do
      unless (← p.fvarId!.getBinderInfo).isExplicit do
        throwError "source%: the call of `{c}` is not in the fragment: `{c}` has an implicit or instance parameter{indentExpr e}"
      if (← whnf (← inferType p)).isForall then
        throwError "source%: the call of `{c}` is not in the fragment: its parameter `{p}` has a function type, so the call takes a higher-order argument{indentExpr e}"
    return ps.size
  if args.size < arity then
    throwError "source%: an unsaturated application of `{c}` ({args.size} of its {arity} arguments) is not in the fragment{indentExpr e}"
  if args.size > arity then
    throwError "source%: `{c}` applied to {args.size} arguments, more than its {arity} parameters{indentExpr e}"
  -- One pass (Codex on PR 122: a separate validation read made a chain of calls exponential):
  -- each argument is read in the caller's scope, extended by the binders before it, as the
  -- `let x := a; …` of M4 would be read; the callee's body is read once, under all of them, and a
  -- refusal there names the callee.
  let rec chain : Scope → Expr → List Expr → ReadM Expr
    | sc, body, [] => do
      try rec sc body
      catch ex =>
        throwError "source%: the call of `{c}` is not in the fragment: the reader can't read `{c}` open: {ex.toMessageData}"
    | sc, .lam n t b _, a :: as => do
      let ty ← tyOf t
      let ea ← rec sc a
      withLocalDeclD n t fun x => do
        let eb ← chain (.binder x.fvarId! ty :: sc) (b.instantiate1 x) as
        mkAppM ``Cleap.Source.Tm.let_ #[ea, eb]
    | _, _, _ :: _ => throwError "source%: the value of `{c}` is not a `fun` over its {arity} parameters"
  chain s v args.toList

/-- The source term of a skeleton expression, under the scope `s`, within a depth bound. -/
def tmOfAux : Nat → Scope → Expr → ReadM Expr
  | 0, _, e => throwError "source%: expression too deep{indentExpr e}"
  | fuel + 1, s, e => do
  let rec' := tmOfAux fuel
  let e ← instantiateMVars e
  -- The lifter writes the variable for such a name too; here a name that is still used is a `let`.
  if let some e := Cleap.Meta.dropUnusedName? e then return ← rec' s e
  -- An applied `fun` is a source redex. It is read as a `let` of its first argument, which
  -- binds the argument once, as the lifter does (D27), and never beta-reduced: that would
  -- duplicate a choice (Codex on PR 44).
  let e := match e.getAppFn with
    | .lam n t b _ =>
      if e.getAppNumArgs == 0 then e else
      let args := e.getAppArgs
      .letE n t args[0]! (mkAppN b (args.extract 1 args.size)) true
    | _ => e
  match e with
  | .letE n t v b _ =>
    -- A function-valued `let` of a `@[logic]` declaration is an unsaturated application: read it,
    -- so that the refusal names it (B2.4, M5), rather than the function type.
    if (← whnf t).isForall then
      if let .const c _ := v.getAppFn then
        if (Cleap.Meta.findIn Cleap.Meta.liftedFunExt (← getEnv) c).isSome then
          discard <| rec' s v
    let ty ← tyOf t
    let ev ← rec' s v
    withLocalDeclD n t fun x => do
      let eb ← rec' (.binder x.fvarId! ty (ev.isAppOf ``Cleap.Source.Tm.free) :: s) (b.instantiate1 x)
      mkAppM ``Cleap.Source.Tm.let_ #[ev, eb]
  | .fvar fv =>
    match s.find? (·.fvarId == fv) with
    | some (.binder ..) => mkAppM ``Cleap.Source.Tm.var #[← varOf fv s]
    | some (.proj _ first p) =>
      let pv ← mkAppM ``Cleap.Source.Tm.var #[← varOf p s]
      mkAppM (if first then ``Cleap.Source.Tm.fst else ``Cleap.Source.Tm.snd) #[pv]
    | none => throwError "source%: a variable that is not bound in the declaration{indentExpr e}"
  | _ =>
    if let some m ← matchMatcherApp? e then return ← matchOf rec' s e m
    let fn := e.getAppFn
    let args := e.getAppArgs
    let ctx ← ctxExpr s
    match fn with
    | .const ``Logic.choice _ =>
      unless args.size == 4 do throwError "source%: `<|>` applied to {args.size} arguments"
      let b := args[3]!
      unless b.isLambda && !b.bindingBody!.hasLooseBVars do
        throwError "source%: the right operand of `<|>` is not a suspension{indentExpr b}"
      mkAppM ``Cleap.Source.Tm.choice #[← rec' s args[2]!, ← rec' s b.bindingBody!]
    | .const ``Logic.failed _ =>
      mkAppOptM ``Cleap.Source.Tm.failed #[some ctx, some (← tyOf (← inferType e))]
    | .const ``Prod.mk _ =>
      unless args.size == 4 do throwError "source%: a pair applied to {args.size} arguments"
      mkAppM ``Cleap.Source.Tm.pair #[← rec' s args[2]!, ← rec' s args[3]!]
    | .const ``Prod.fst _ | .const ``Prod.snd _ =>
      -- Step G8.1: a projection outside an `atom!` operand is the source's lazy projection
      -- (`Derives.fst_iff`: an undefined other field stays unobserved, H3).
      unless args.size == 3 do throwError "source%: a projection applied to {args.size} arguments"
      mkAppM (if fn.isConstOf ``Prod.fst then ``Cleap.Source.Tm.fst else ``Cleap.Source.Tm.snd)
        #[← rec' s args[2]!]
    | .const ``Logic.free _ =>
      mkAppOptM ``Cleap.Source.Tm.free #[some ctx, some (← tyOf (← inferType e))]
    | .const ``Logic.unify _ =>
      unless args.size == 3 do throwError "source%: `=:=` applied to {args.size} arguments"
      mkAppM ``Cleap.Source.Tm.eq #[← rec' s args[1]!, ← rec' s args[2]!]
    | .const ``Logic.atom _ =>
      -- `atom!` (step C3d): a source atom ranges over variables, so each operand must be a
      -- variable bound by `let` (or a `match`), of number type. Since step P11 (Fable's ruling
      -- 2b) an operand may also be a field of a pair: `Prod.fst p` or `Prod.snd p` of a pair
      -- binder `p`, or a pattern variable of a pair `match`. Such an operand is read by wrapping
      -- the atom alone in `let_ (fst (var p))` (one `let_` per distinct field, in order of first
      -- occurrence), so no constructor is added and the binding telescope is untouched.
      unless args.size == 3 do throwError "source%: `atom!` applied to {args.size} arguments"
      let rel ← match (← whnf args[1]!).constName? with
        | some ``Logic.Rel.le => pure (Lean.mkConst ``Cleap.Source.Rel.le)
        | some ``Logic.Rel.eq => pure (Lean.mkConst ``Cleap.Source.Rel.eq)
        | _ => throwError "source%: `atom!` needs a literal relation"
      -- First pass: the operands, each a binder or a field of a pair binder.
      let mut ops : Array (Expr × AtomOperand) := #[]
      let mut fields : Array (FVarId × Bool × FVarId) := #[]
      let mut l := args[2]!
      let mut k? : Option Expr := none
      for _ in [:l.approxDepth.toNat + 1] do
        let l' ← instantiateMVars l
        if l'.isAppOfArity ``Logic.Lin.nil 2 then
          k? := some l'.appArg!
          break
        else if l'.isAppOfArity ``Logic.Lin.cons 4 then
          let x ← instantiateMVars (l'.getArg! 2)
          let some o := atomOperand? s x
            | throwError "source%: an `atom!` operand must be a variable (bind it with `let`){indentExpr x}"
          unless (← natCtors? (← inferType x)).isSome do
            throwError "source%: an `atom!` operand must be a number{indentExpr x}"
          let o ← match o with
            | .var fv => pure (AtomOperand.var fv)
            | .field pfv first =>
              match fields.find? (fun (p, f, _) => p == pfv && f == first) with
              | some (_, _, fv) => pure (AtomOperand.var fv)
              | none =>
                let fv ← mkFreshFVarId
                fields := fields.push (pfv, first, fv)
                pure (AtomOperand.var fv)
          ops := ops.push (l'.getArg! 1, o)
          l := l'.getArg! 3
        else throwError "source%: `atom!` needs a literal linear expression"
      let some k := k? | throwError "source%: `atom!` needs a literal linear expression"
      -- The scope of the atom: one number binder per field, the first outermost.
      let natTy := Lean.mkConst ``Cleap.Source.Ty.nat
      let sAtom : Scope := fields.foldl (fun sc (_, _, fv) => .binder fv natTy :: sc) s
      let ctxA ← ctxExpr sAtom
      let varTy ← mkAppM ``Cleap.Source.Var #[ctxA, natTy]
      let pairTy ← mkAppM ``Prod #[Lean.mkConst ``Int, varTy]
      let mut ts : Array Expr := #[]
      for (c, o) in ops do
        let .var fv := o | throwError "source%: internal error, an unbound field operand"
        let v ← varOf fv sAtom
        ts := ts.push (← mkAppOptM ``Prod.mk #[some (Lean.mkConst ``Int), some varTy, some c, some v])
      let mut body ← mkAppOptM ``Cleap.Source.Tm.atom
        #[some ctxA, some rel, some (← mkListLit pairTy ts.toList), some k]
      -- Wrap, innermost field first.
      let mut sc := sAtom
      for (pfv, first, _) in fields.reverse do
        sc := sc.drop 1
        let pv ← mkAppM ``Cleap.Source.Tm.var #[← varOf pfv sc]
        let ev ← mkAppM (if first then ``Cleap.Source.Tm.fst else ``Cleap.Source.Tm.snd) #[pv]
        body ← mkAppM ``Cleap.Source.Tm.let_ #[ev, body]
      return body
    | .const ``dite _ => checkedOf s e args
    | .const ``Logic.ensure _ =>
      unless args.size == 3 do throwError "source%: `&>` applied to {args.size} arguments"
      mkAppM ``Cleap.Source.Tm.guard #[← rec' s args[1]!, ← rec' s args[2]!]
    | .const c _ =>
      if args.isEmpty then
        if let some (c₀, c₁) ← bitCtors? (← inferType e) then
          if c == c₀ then return ← mkAppOptM ``Cleap.Source.Tm.zero #[some ctx]
          if c == c₁ then return ← mkAppOptM ``Cleap.Source.Tm.one #[some ctx]
      if let some (cz, cs) ← natCtors? (← inferType e) then
        if c == cz && args.isEmpty then return ← mkAppOptM ``Cleap.Source.Tm.nzero #[some ctx]
        if c == cs && args.size == 1 then
          return ← mkAppM ``Cleap.Source.Tm.succ #[← rec' s args[0]!]
      if (Structural.eqnInfoExt.find? (← getEnv) c).isSome then
        -- Only a callee the lifter lifts by narrowing has the lazy recursion `recNat` means;
        -- any other is called rigidly, its arguments made ground first (Codex on PR 93).
        unless (Cleap.Meta.findIn Cleap.Meta.liftedFunExt (← getEnv) c).isSome do
          throwError "source%: `{c}` is called rigidly (it has no narrowing lift); only a `@[logic]` recursion is read as `recNat`"
        return ← recCallOf rec' s e c (fn.constLevels!) args
      if (WF.eqnInfoExt.find? (← getEnv) c).isSome then
        throwError "source%: `{c}` uses well-founded recursion; only structural recursion on a number is in the fragment"
      -- B2.4: a call of a non-recursive `@[logic]` declaration (one the lifter lifts).
      if (Cleap.Meta.findIn Cleap.Meta.liftedFunExt (← getEnv) c).isSome then
        return ← callOf rec' s e c (fn.constLevels!) args
      throwError "source%: unsupported constant `{c}` (calls to other definitions are not in the fragment)"
    | .lam .. => throwError "source%: functions are not in the fragment{indentExpr e}"
    | _ => throwError "source%: unsupported construct{indentExpr e}"

/-- The source term of a skeleton expression. -/
def tmOf (s : Scope) (e : Expr) : ReadM Expr := tmOfAux 10000 s e

/-- The source term of the declaration `n`, read from its skeleton, with the `CheckedOp`
instances the reader chose (R4 of doc/TASK-B1.md: evidence of every capability that uses the
term). -/
def ofDeclWith (n : Name) : MetaM (Expr × Array Expr) := do
  let skel := `LogicSkel ++ n
  let some ci := (← getEnv).find? skel
    | throwError "source%: `{n}` has no skeleton `{skel}` (is it a `@[logic]` definition?)"
  let some v := ci.value? | throwError "source%: `{skel}` has no value"
  unless (← whnf ci.type).isForall == false do
    throwError "source%: `{n}` has parameters (functions are not in the fragment)"
  (tmOf [] (← bare v)).run #[]

/-- The source term of the declaration `n`, read from its skeleton. -/
def ofDecl (n : Name) : MetaM Expr := return (← ofDeclWith n).1

/-- **The open reading** (after K2, H13): the source term of the declaration `n`, open in its
explicit parameters: a `Tm Γ a` with `Γ` the parameters' source types, the last parameter
innermost. A declaration with no parameters is read as by `ofDeclWith`. Implicit or instance
parameters, parameters whose type is not a source type, and recursive declarations (read only at
their calls, as `recNat`) are refused. -/
def ofDeclOpenWith (n : Name) : MetaM (Expr × Array Expr) := do
  let skel := `LogicSkel ++ n
  let some ci := (← getEnv).find? skel
    | throwError "source%: `{n}` has no skeleton `{skel}` (is it a `@[logic]` definition?)"
  let some v := ci.value? | throwError "source%: `{skel}` has no value"
  if (Structural.eqnInfoExt.find? (← getEnv) skel).isSome ||
      (WF.eqnInfoExt.find? (← getEnv) skel).isSome then
    throwError "source%: `{n}` is recursive; a recursion is read at its calls (as `recNat`), not on its own"
  let arity ← forallTelescopeReducing ci.type fun ps _ => do
    for p in ps do
      unless (← p.fvarId!.getBinderInfo).isExplicit do
        throwError "source%: `{n}` has an implicit or instance parameter (not in the fragment)"
    return ps.size
  lambdaBoundedTelescope (← bare v) arity fun xs body => do
    unless xs.size == arity do
      throwError "source%: the value of `{skel}` is not a `fun` over its {arity} parameters"
    let mut sc : Scope := []
    for x in xs do
      sc := .binder x.fvarId! (← tyOf (← inferType x)) :: sc
    (tmOf sc body).run #[]

/-- `source% d`: the source term of the `@[logic]` declaration `d`: `Cleap.Source.Tm [] a` for a
closed one, `Tm Γ a` open in its parameters otherwise (`ofDeclOpenWith`). -/
elab (name := sourceTerm) "source% " id:ident : term => do
  -- A `@[logic] def d` declares `LogicSkel.d` and `d.L`, not `d` itself, so the name is
  -- resolved through the lift, with the usual namespace and `open` rules.
  let lifted := mkIdentFrom id (id.getId ++ `L)
  let n ← try realizeGlobalConstNoOverloadWithInfo lifted catch _ =>
    throwErrorAt id "source%: `{id.getId}` is not a `@[logic]` definition (no `{id.getId}.L`)"
  return (← ofDeclOpenWith n.getPrefix).1

/-- **One read** of the query `q` (R4 of doc/TASK-B1.md): its source term, and the constants of
every instance the reader chose for it, each instantiated term walked whole, arguments included
(an instance function applied to a witness depends on the witness too), without repeats. A read
that fails fails here, with its cause; an instance left with an unassigned variable is refused,
since its dependencies are not known. -/
def readSource (q : Name) : MetaM (Expr × Array Name) := do
  let (e, insts) ← ofDeclWith q
  let mut acc : Array Name := #[]
  for i in insts do
    let i ← instantiateMVars i
    if i.hasMVar then
      throwError "source%: an instance the reader chose for `{q}` is not fully determined:{indentExpr i}\nso its dependencies are not known"
    for c in i.getUsedConstants do
      unless acc.contains c do acc := acc.push c
  return (e, acc)

initialize Cleap.Meta.sourceReaderHook.set (some readSource)

end Cleap.Bridge.Extract
