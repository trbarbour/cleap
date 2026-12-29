import Cleap.Meta.Body
import Cleap.Bridge.Extract
import Cleap.Bridge.REP157Recursion

/-!
# Cleap.Bridge.REP167Read: the text of a recursive definition, read from it (step REP167, an experiment)

doc/TASK-LEAN-AFTER-1379.md, "REP167"; doc/DESIGN.md D3, D12, D23, D24, Q22; doc/reports/REPORT-REP167.md. Step REP157 has a text
with fuel for a definition that calls itself on the predecessor of a number, with other bits as arguments. The texts and the
proofs were written by hand, since `source%` refuses a self-call that changes an argument.

* **`recursion% f`**: the text of `f`, of type `REP157.Rec m`, where `m` is the number of the bits among its parameters.
* **`recursion_agreement% f`**: the proof that the generated program follows it, at every fuel and place, for every number tree.
  `recursion_agreement% f for g` tries the text of `g`.

**How it reads.** The definition is taken at `zero` and at a successor. Each name stands for a variable of the text, or for a known
bit, if a match has read it. A `let` is a `bind`. An argument that isn't a variable is bound first, as in step REP146. The body of
another definition stands at the place of its call.

**How it proves.** The program's body is taken as the generator wrote it, with its `let`s, so that a shared expression is gone
through once. The proof rules of step REP157 follow the reading, one for each construct. All the generator's equations hold by
`rfl`.

**It isn't trusted.** The kernel checks the proof. What isn't in the fragment is named. **No command, rule or table reads this
module.**
-/

namespace Cleap.REP167

open Lean Meta Elab Term
open Cleap.REP157

/-! ## Reading -/

/-- Why there is no text. -/
def refuse {α : Type} (what : MessageData) : MetaM α := throwError "recursion%: {what}"

/-- A variable of the text: a parameter, or the `l`-th name that was bound. -/
inductive Name'
  | param (i : Nat)
  | bound (l : Nat)

/-- What a name stands for. -/
inductive Value
  | lit (b : Bool)
  | var (x : Name')

/-- **A body as it was read.** -/
inductive Reading
  | lit (b : Bool)
  | var (x : Name')
  | free
  | test (e t f : Reading)
  | bind (a b : Reading)
  | post (a b : Reading)
  | inside (f : Name) (a : Reading)
  | self (xs : List Name')
  /-- The `i`-th argument of the call behind it isn't a variable, so it is bound first. -/
  | arg (i : Nat) (a b : Reading)

/-- What a definition is, for the reader: its name, the place of its number, and how many bits it has besides. -/
structure Shape where
  name : Name
  number : Nat
  bits : Nat

/-- The names in scope. The number of the definition isn't among them. -/
abbrev Names := List (FVarId × Value)

/-- An expression outside the fragment, with the construct that it is. -/
def outside {α : Type} (e : Expr) : MetaM α := do
  let env ← getEnv
  let why : MessageData := match e.getAppFn.constName? with
    | some ``Logic.choice => "a choice `<|>`"
    | some ``Logic.unify => "an equality `=:=`"
    | some ``Logic.failed => "`failed`"
    | some c => m!"a use of `{Cleap.Meta.publicName env c}`"
    | none => "an expression without a rule"
  refuse m!"{why} is not in the fragment:{indentExpr e}"

/-- Whether an expression is a bit. -/
def isBit (e : Expr) : MetaM Bool := return (← whnf (← inferType e)).isConstOf ``Bool

/-- **The arguments of a call**, read by `read` under `d` names, from the `i`-th on. One that isn't a variable is bound first.
`call` gets the names of all. -/
def args (read : Nat → Expr → MetaM Reading) (call : Nat → List Name' → MetaM Reading) : Nat → Nat → List Name' → List Expr →
    MetaM Reading
  | d, _, done, [] => call d done.reverse
  | d, i, done, a :: as => do
    unless ← isBit a do refuse m!"an argument that isn't a bit:{indentExpr a}"
    match ← read d a with
    | .var x => args read call d (i + 1) (x :: done) as
    | r => return .arg i r (← args read call (d + 1) (i + 1) (.bound d :: done) as)

/-- **Reads a body** with `d` bound names. `self` is the definition with the name of the predecessor, if calls are allowed. -/
def read (self : Option (Shape × FVarId)) : Nat → Names → Nat → Expr → MetaM Reading
  | 0, _, _, _ => refuse "the definition is too deep"
  | fuel + 1, σ, d, e => do
    let e := e.headBeta
    if let .fvar x := e then
      match σ.find? (·.1 == x) with
      | some (_, .lit b) => return .lit b
      | some (_, .var x) => return .var x
      | none => refuse m!"the number `{e}` is used outside the call of the definition itself"
    if let .letE n ty v body _ := e then
      unless (← whnf ty).isConstOf ``Bool do refuse m!"the name `{n}` isn't a bit, its type is{indentExpr ty}"
      let a ← read self fuel σ d v
      return ← withLocalDeclD n ty fun y => do
        return .bind a (← read self fuel ((y.fvarId!, .var (.bound d)) :: σ) (d + 1) (body.instantiate1 y))
    if let some m ← matchMatcherApp? e then
      let #[x] := m.discrs | refuse m!"a match that isn't on one bit:{indentExpr e}"
      unless m.remaining.isEmpty && m.alts.size == 2 && (← isBit x) do refuse m!"a match that isn't on one bit:{indentExpr e}"
      let branch (b : Bool) : MetaM Reading := do
        let k ← Cleap.Bridge.Extract.altFor m (if b then ``Bool.true else ``Bool.false)
        let .lam _ _ body _ := m.alts[k]! | refuse m!"a branch that isn't read:{indentExpr m.alts[k]!}"
        if body.hasLooseBVars then refuse m!"a branch that isn't read:{indentExpr m.alts[k]!}"
        -- The generator puts the known bit in the place of the name that was matched on.
        let σ := match x with | .fvar x => (x, .lit b) :: σ | _ => σ
        read self fuel σ d body
      return .test (← read self fuel σ d x) (← branch true) (← branch false)
    match e.getAppFnArgs with
    | (``Bool.true, #[]) => return .lit true
    | (``Bool.false, #[]) => return .lit false
    | (``Logic.free, _) => return .free
    | (``Logic.ensure, #[_, a, b]) => return .post (← read self fuel σ d a) (← read self fuel σ d b)
    | (c, xs) =>
      if let some (f, p) := self then
        if c == `LogicSkel ++ f.name then
          let some x := xs[f.number]? | outside e
          unless xs.size == f.bits + 1 do outside e
          unless x == .fvar p do refuse m!"the number in the self-call isn't the predecessor:{indentExpr e}"
          return ← args (read self fuel σ) (fun _ xs => return .self xs) d 0 [] (xs.toList.eraseIdx f.number)
      let env ← getEnv
      if (Structural.eqnInfoExt.find? env c).isSome then outside e
      unless (`LogicSkel).isPrefixOf c do outside e
      let some v := (env.find? c).bind Cleap.Meta.valueOrProof? | outside e
      let v ← Cleap.Bridge.Extract.bare v
      -- Another definition: its parameters stand for the arguments, and it can't see the names of its caller.
      let f := c.replacePrefix `LogicSkel .anonymous
      args (read self fuel σ) (fun d ys => lambdaBoundedTelescope v xs.size fun ps body => do
        unless ps.size == xs.size do outside e
        return .inside f (← read none fuel ((ps.toList.map (·.fvarId!)).zip (ys.map .var)) d body)) d 0 [] xs.toList

/-- The parameters of a definition: one number, on which it recurses, and bits. -/
def shape (f : Name) : MetaM (Shape × Expr) := do
  let env ← getEnv
  let some i := Structural.eqnInfoExt.find? env (`LogicSkel ++ f)
    | refuse m!"`{f}` doesn't call itself on a smaller number"
  let v ← Cleap.Bridge.Extract.bare i.value
  let bits ← lambdaTelescope v fun xs body => do
    unless (← whnf (← inferType body)).isConstOf ``Bool do refuse m!"the result of `{f}` isn't a bit"
    for (x, j) in xs.zipIdx do
      let ty ← whnf (← inferType x)
      if j == i.recArgPos then
        unless ty.isConstOf ``Cleap.Std.N do refuse m!"`{f}` recurses on `{x}`, whose type isn't `{``Cleap.Std.N}`"
      else unless ty.isConstOf ``Bool do
        refuse m!"the parameter `{x}` of `{f}` isn't a bit, its type is{indentExpr ty}"
    return xs.size - 1
  return ({ name := f, number := i.recArgPos, bits }, v)

/-- A `match` on the number, taken at one of its constructors. The `let`s in the branch stay. -/
def at' (what : MessageData) (body : Expr) : MetaM Expr := do
  match ← reduceMatcher? body.headBeta with
  | .reduced e => return e.headBeta
  | _ => refuse m!"{what} doesn't begin with a match that is decided by `zero` or `succ` alone:{indentExpr body}"

/-- **The readings of the two branches.** -/
def readDef (f : Name) : MetaM (Shape × Reading × Reading) := do
  let (sh, v) ← shape f
  lambdaTelescope v fun xs body => do
    let x := xs[sh.number]!
    let σ : Names := ((xs.toList.eraseIdx sh.number).map (·.fvarId!)).zipIdx.map fun (x, i) => (x, .var (.param i))
    let base ← read none 1000 σ 0 (← at' m!"`{f}`" (body.replaceFVar x (Lean.mkConst ``Cleap.Std.N.zero)))
    let step ← withLocalDeclD `k (Lean.mkConst ``Cleap.Std.N) fun k => do
      read (some (sh, k.fvarId!)) 1000 σ 0 (← at' m!"`{f}`" (body.replaceFVar x (mkApp (Lean.mkConst ``Cleap.Std.N.succ) k)))
    return (sh, base, step)

/-! ## The text -/

/-- A function on `Fin m` by its values. -/
def vector (xs : List Term) : TermElabM Term := match xs with
  | [] => `(fun i => i.elim0)
  | [x] => `(fun _ => $x)
  | xs => do
    let ks := (Array.range xs.length).map fun k => Syntax.mkNumLit (toString k)
    `(fun $[| ⟨$ks, _⟩ => $(xs.toArray)]*)

/-- A proof about every element of `Fin m`, by cases. Each is `rfl`. -/
def cases (m : Nat) : TermElabM Term := do
  if m == 0 then return ← `(fun i => i.elim0)
  let ks := (Array.range m).map fun k => Syntax.mkNumLit (toString k)
  let rs ← ks.mapM fun _ => `(rfl)
  `(fun $[| ⟨$ks, _⟩ => $rs]*)

/-- The index of a variable under `d` bound names. -/
def index (d : Nat) : Name' → Term
  | .param i => quote (d + i)
  | .bound l => quote (d - 1 - l)

/-- **The text of a reading** under `d` bound names. -/
def text (d : Nat) : Reading → TermElabM Term
  | .lit b => do `(Text.lit $(quote b))
  | .var x => `(Text.var $(index d x))
  | .free => `(Text.free)
  | .test e t f => do `(Text.test $(← text d e) $(← text d t) $(← text d f))
  | .bind a b | .arg _ a b => do `(Text.bind $(← text d a) $(← text (d + 1) b))
  | .post a b => do `(Text.post $(← text d a) $(← text d b))
  | .inside _ a => do `(Text.inside $(← text d a))
  | .self xs => do `(Text.self rfl $(← vector (xs.map (index d))))

/-- The text of a definition. -/
def textOf (sh : Shape) (base step : Reading) : TermElabM Expr := do
  let e ← `(({ base := $(← text 0 base), step := $(← text 0 step) } : Rec $(quote sh.bits)))
  let e ← withoutErrToSorry (elabTerm e none)
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-! ## The proof -/

/-- What the prover knows of the program. -/
structure Site where
  shape : Shape
  /-- The body of the program with the arguments in a function, at the fuel and the number of the call. -/
  call : Term
  /-- What is known of the self-call. -/
  known : Term

/-- The parts of a goal `Writes n self s env a t k`: the text `a`, the program `t` and the label `k`. -/
def parts (g : MVarId) : MetaM (Expr × Expr × Expr) := g.withContext do
  let args := (← instantiateMVars (← g.getType)).getAppArgs
  return (args[7]!, args[8]!, args[9]!)

/-- The same goal with the program `t`. -/
def withProgram (g : MVarId) (t : Expr) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  g.change (mkAppN ty.getAppFn (ty.getAppArgs.set! 8 t))

/-- The text and the program differ. -/
def differ {α : Type} (what : MessageData) (g : MVarId) : MetaM α := g.withContext do
  let (a, t, k) ← parts g
  throwError "recursion_agreement%: the text has {what} here, with the label {← reduce k}:{indentExpr (← whnfR a)}\n{
    ""}and the generated program has{indentExpr t}"

/-- One rule for a goal, with the number of its premises. The construct picks it, so nothing is searched. -/
def rule (what : MessageData) (g : MVarId) (r : Term) (count : Nat) : TermElabM (List MVarId) := g.withContext do
  let gs ← try
      withoutErrToSorry (Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic (← `(tactic| refine $r)))))
    catch _ => differ what g
  unless gs.length == count do differ what g
  return gs

/-- A bound expression of the program, `t = body e`, is proved once. -/
def bound (what : MessageData) (g : MVarId) (e body : Expr) : TermElabM (MVarId × MVarId) := g.withContext do
  let [g₁, g₂] ← rule what g (← `(Writes.bind (e := $(← exprToSyntax e)) (body := $(← exprToSyntax body)) ?_ ?_)) 2
    | differ what g
  let (_, g₂) ← g₂.intro1P
  return (g₁, g₂)

/-- The places of the bits among the arguments of a call. -/
def bitArgs (g : MVarId) (t : Expr) : MetaM (List Nat) := g.withContext do
  let args := t.getAppArgs
  (List.range args.size).filterM fun k => return (← whnf (← inferType args[k]!)).isConstOf ``_root_.Bool.L

/-- The program without the names that only the generator gives: it names the bit of some matches first. -/
def strip : Nat → Expr → Expr
  | 0, t => t
  | fuel + 1, t => match t.headBeta with
    | .letE _ _ e body _ => strip fuel (body.instantiate1 e)
    | t => t

/-- **Proves a goal `Writes n self s env a t k` for the text of a reading**, by recursion on the reading. -/
def prove (site : Site) : Reading → MVarId → TermElabM Unit
  | .bind a b, g => do
    let .letE x ty e body _ := (← parts g).2.1.headBeta | differ "a `let`" g
    let (g₁, g₂) ← bound "a `let`" g e (.lam x ty body .default)
    prove site a g₁; prove site b g₂
  | .lit b, g => do last m!"the bit `{b}`" (← stripped g) (← `(Writes.lit $(quote b)))
  | .var _, g => do last "a variable" (← stripped g) (← `(Writes.var _ rfl))
  | .free, g => do last "a draw" (← stripped g) (← `(Writes.free))
  | .test e t f, g => do
    let g ← stripped g
    let some (.str c "L") := (← parts g).2.1.getAppFn.constName? | differ "a match" g
    let [g₁, g₂, g₃] ← rule "a match" g (← `(Writes.test (M := $(mkIdent (c ++ `L)))
      (Cleap.REP76.isTest $(mkIdent (c ++ `G))) ?_ ?_ ?_)) 3 | differ "a match" g
    prove site e g₁; prove site f g₂; prove site t g₃
  | .post a b, g => do
    let g ← stripped g
    let [g₁, g₂] ← rule "`&>`" g (← `(Writes.post ?_ ?_)) 2 | differ "`&>`" g
    prove site a g₁; prove site b g₂
  | .inside f a, g => do
    let what := m!"the body of `{f}`"
    let g ← stripped g
    unless (← parts g).2.1.isAppOf (f ++ `L) do differ what g
    if (← getEnv).contains (f ++ `G) then
      throwError "recursion_agreement%: the program of `{f}` is itself a match on a parameter, with a body `{f}.G` of its own. {
        ""}There is no rule for that. A `let` in front of the match avoids it"
    let [g'] ← rule what g (← `(Writes.inside ?_)) 1 | differ what g
    let some t ← g'.withContext do delta? (← parts g').2.1 | differ what g
    prove site a (← withProgram g' t)
  | .self _, g => do
    let what : MessageData := "the call of the definition itself"
    let g ← stripped g
    let t := (← parts g).2.1
    let ks ← bitArgs g t
    unless t.isAppOf (site.shape.name ++ `G) && ks.length == site.shape.bits do differ what g
    let env ← ks.mapM fun k => g.withContext (exprToSyntax t.getAppArgs[k]!)
    let each ← cases env.length
    last what g (← `(Writes.self (m := $(quote site.shape.bits)) (q := $site.call) $site.known rfl _ $(← vector env) $each))
  | .arg i a b, g => do
    let what : MessageData := "an argument that is bound first"
    let g ← stripped g
    let t := (← parts g).2.1
    let some k := (← bitArgs g t)[i]? | differ what g
    let args := t.getAppArgs
    let (g₁, g₂) ← bound what g args[k]! (.lam `y (Lean.mkConst ``_root_.Bool.L) (mkAppN t.getAppFn (args.set! k (.bvar 0))) .default)
    prove site a g₁; prove site b g₂
where
  stripped (g : MVarId) : TermElabM MVarId := do withProgram g (strip 100 (← parts g).2.1)
  last (what : MessageData) (g : MVarId) (r : Term) : TermElabM Unit := do discard <| rule what g r 0

/-- The program's body at `zero` or a successor, as the generator wrote it. -/
def bodyAt (f : Name) (args : Array Expr) : MetaM Expr := do
  let some i := Structural.eqnInfoExt.find? (← getEnv) (f ++ `G) | throwError "recursion_agreement%: `{f}` has no body `{f}.G`"
  match ← reduceMatcher? (i.value.beta args) with
  | .reduced e => return e.headBeta
  | _ => throwError "recursion_agreement%: the body `{f}.G` doesn't begin with a match on the number"

/-- **The proof** that the program of `f` follows the text of `h`. -/
def agreement (f h : Name) : TermElabM Expr := do
  let (sh, _) ← shape f
  let (sh', base, step) ← readDef h
  unless sh.bits == sh'.bits do throwError "recursion_agreement%: `{f}` has {sh.bits} bits as arguments, and `{h}` has {sh'.bits}"
  let takesPlace ← forallTelescope (← getConstInfo (f ++ `L)).type fun xs _ => xs.anyM fun x =>
    return (← inferType x).isConstOf ``KicsLean.Supply
  unless takesPlace do
    throwError "recursion_agreement%: `{f}` has no draw, so its program takes no place for labels. There is no rule for that"
  let r ← textOf sh' base step
  let r' ← exprToSyntax r
  let (L, G) := (mkIdent (f ++ `L), mkIdent (f ++ `G))
  let number := Lean.mkConst ``Cleap.Std.N.L
  -- The order of the arguments in the generated body, and in the program below that it takes.
  let order (ty : Expr) (skip : Nat) : MetaM (List Bool) := forallTelescope ty fun xs _ =>
    (xs.toList.drop skip).mapM fun x => return (← inferType x) == number
  let ty := (← getConstInfo (f ++ `G)).type
  let outer ← order ty 3
  let inner ← order ty.bindingDomain! 1
  let ats (e : Term) : TermElabM (List Term) := (List.range sh.bits).mapM fun i => `($e $(quote i))
  -- The bits `bs` in their order, with the number `x` where it stands.
  let place (ns : List Bool) (x : Term) (bs : List Term) : List Term :=
    (ns.foldl (fun (acc, bs) isNumber => if isNumber then (x :: acc, bs) else match bs with
      | b :: bs => (b :: acc, bs)
      | [] => (acc, [])) (([] : List Term), bs)).1.reverse
  let bs : List Term := (List.range sh.bits).map fun i => mkIdent (.mkSimple s!"b{i}")
  let below ← `(fun s $((place inner (← `(y)) bs).toArray)* => k s y $(← vector bs))
  let front := (List.range (sh.bits + 1)).map (· == sh.number)
  let program ← `(fun n s x e => $L n s $((place front (← `(x)) (← ats (← `(e)))).toArray)*)
  let body ← `(fun k n s x e => $G $below n s $((place outer (← `(x)) (← ats (← `(e)))).toArray)*)
  let eta ← cases sh.bits
  let goal ← elabTermEnsuringType (← `(Follows $program $r')) (some (.sort .zero))
  synthesizeSyntheticMVarsNoPostponing
  let main ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars goal)
  let gs ← withoutErrToSorry <| Tactic.run main.mvarId! <| Tactic.withoutRecover <| Tactic.evalTactic (← `(tactic|
    refine Rec.follows $body (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
      (fun k n s i e => (funext $eta : $(← vector (← ats (← `(e)))) = e) ▸
        congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)) ?_ ?_))
  let [g₀, g₁] := gs | throwError "recursion_agreement%: `{f}.G` doesn't have the generator's equations"
  -- The goal of a branch, with the program's body in it.
  let start (g : MVarId) (names : List Name) (reading : Reading) : TermElabM Unit := do
    let (xs, g) ← g.introN names.length names
    g.withContext do
      let t := (← parts g).2.1.headBeta
      let g ← withProgram g (← bodyAt f t.getAppArgs)
      let (call, known) ← match ← xs.toList.mapM fun x => exprToSyntax (.fvar x) with
        | [k, n, _, x, _, _, h] => pure (← `(fun s e => $body $k $n s $x e), h)
        -- At `zero` the text can't have a call of the definition itself.
        | _ => pure (← `(fun _ _ => .fail), ← `(rfl))
      prove { shape := sh, call, known } reading g
  start g₀ [`k, `n, `s, `e] base
  start g₁ [`k, `n, `s, `x, `e, `self, `h] step
  mkExpectedTypeHint (← instantiateMVars main) (← instantiateMVars goal)

/-- The definition that an identifier names, found by its program. -/
def defOf (id : Ident) : TermElabM Name := do
  let n ← try realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L)) catch _ =>
    throwErrorAt id "recursion%: `{id.getId}` is not a `@[logic]` definition"
  return n.getPrefix

/-- **`recursion% f`**: the text of `f`, read from its definition. -/
elab "recursion% " id:ident : term => do
  let (sh, base, step) ← readDef (← defOf id)
  textOf sh base step

/-- **`recursion_agreement% f`**: the generated program of `f` follows its text, at every fuel. -/
elab "recursion_agreement% " id:ident : term => do
  let f ← defOf id
  agreement f f

/-- `recursion_agreement% f for g`: the program of `f` follows the text of `g`, if it does. -/
elab "recursion_agreement% " id:ident " for " other:ident : term => do agreement (← defOf id) (← defOf other)

end Cleap.REP167
