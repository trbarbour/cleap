import Cleap.Bridge.REP211Pairs

/-!
# Cleap.Bridge.REP211Read: the text with unknown pairs, read from a definition (step REP211, an experiment)

doc/TASK-LEAN-AFTER-1635.md, "REP211"; `Cleap/Bridge/REP211Pairs.lean`; doc/reports/REPORT-REP211.md. Step REP200's reader for the text of step
REP211.

* **`pairs% f`**: the text of `f`, of type `REP211.Rec m`, where `m` is the number of the bits among its parameters.
* **`pairs_agreement% f`**: the proof that the generated program is that text, at every fuel and place, for all trees.
  `pairs_agreement% f for g` tries the text of `g`.

**What is new.** `let p : Bool × Bool := free` gives `p` a label, and nothing opens it there. A called definition that takes `p` and matches on it
opens it, with one unit of its own fuel. So does each further call. An unknown written as the argument itself is read as if it had a name.

**It isn't trusted.** The kernel checks the proof. What isn't in the fragment is named, and a refusal leaves no declaration behind.
**No command, rule or table reads this module.**
-/

namespace Cleap.REP211

open Lean Meta Elab Term
open Cleap.REP167 (Name' isBit vector cases)
open Cleap.REP200 (Value strip leavingNothing withProgram parts bitArgs)

/-! ## Reading -/

/-- Why there is no text. -/
def refuse {α : Type} (what : MessageData) : MetaM α := throwError "pairs%: {what}"

/-- An argument: a variable, or a pair of arguments. -/
inductive Tree
  | var (x : Name')
  | pair (u v : Tree)

/-- **A body as it was read.** -/
inductive Reading
  | lit (b : Bool)
  | var (x : Name')
  | free
  | test (e t f : Reading)
  | bind (a b : Reading)
  /-- An unknown of a type that is drawn and gets a name. -/
  | draw (a : REP178.Shape) (b : Reading)
  | post (a b : Reading)
  | inside (f : Name) (a : Reading)
  /-- A call of a definition that step REP178 reads. -/
  | fused (f : Name) (xs : List Tree)
  | self (xs : List Name')
  /-- The `i`-th leaf among the arguments of the call behind it isn't a variable, so it is bound first. -/
  | arg (i : Nat) (a b : Reading)
  /-- The same for an unknown pair. -/
  | argDraw (i : Nat) (a : REP178.Shape) (b : Reading)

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

/-- The type of an unknown, if it is made of bits and pairs. -/
def unknown? (ty v : Expr) : MetaM (Option REP178.Shape) := do
  unless v.isAppOf ``Logic.free do return none
  REP178.shapeOf 64 ty

/-- **An argument of a call**, read by `read` under `d` names, where `i` leaves stand before it. A leaf is a bit, or a pair that isn't written out.
One that isn't a variable is bound first. `call` gets the new `d` and `i`. -/
def tree (σ : Names) (read : Nat → Expr → MetaM Reading) :
    Nat → Nat → Nat → Expr → (Nat → Nat → Tree → MetaM Reading) → MetaM Reading
  | 0, _, _, _, _ => refuse "an argument is too deep"
  | fuel + 1, d, i, a, call => do
    if ← isBit a then
      match ← read d a with
      | .var x => call d (i + 1) (.var x)
      | r => return .arg i r (← call (d + 1) (i + 1) (.var (.bound d)))
    else
      if let some (_, .var x) := σ.find? (.fvar ·.1 == a) then return ← call d (i + 1) (.var x)
      if let some ty ← unknown? (← inferType a) a then return .argDraw i ty (← call (d + 1) (i + 1) (.var (.bound d)))
      match a.getAppFnArgs with
      | (``Prod.mk, #[_, _, u, v]) => tree σ read fuel d i u fun d i u => tree σ read fuel d i v fun d i v => call d i (.pair u v)
      | _ => refuse m!"an argument that is neither a bit, nor a name, nor a pair written as `(a, b)`:{indentExpr a}"

/-- All arguments of a call. -/
def readArgs (σ : Names) (read : Nat → Expr → MetaM Reading) (call : Nat → List Tree → MetaM Reading) :
    Nat → Nat → List Tree → List Expr → MetaM Reading
  | d, _, done, [] => call d done.reverse
  | d, i, done, a :: as => tree σ read 64 d i a fun d i x => readArgs σ read call d i (x :: done) as

/-- Arguments that are all bits. -/
def bitNames (e : Expr) (xs : List Tree) : MetaM (List Name') := xs.mapM fun
  | .var x => return x
  | .pair _ _ => refuse m!"a pair as an argument here:{indentExpr e}"

/-- **Reads a body** with `d` bound names. `self` is the definition with the name of the predecessor, if calls are allowed. -/
def read (self : Option (REP167.Shape × FVarId)) : Nat → Names → Nat → Expr → MetaM Reading
  | 0, _, _, _ => refuse "the definition is too deep"
  | fuel + 1, σ, d, e => do
    let e := e.headBeta
    if let .fvar x := e then
      match σ.find? (·.1 == x) with
      | some (_, .lit b) => return .lit b
      | some (_, .var x) => return .var x
      | none => refuse m!"`{e}` is used here, which is no bit:{indentExpr (← inferType e)}"
    if let .letE n ty v body _ := e then
      unless (← whnf ty).isConstOf ``Bool do
        let some a ← unknown? ty v | refuse m!"the name `{n}` is neither a bit nor an unknown made of bits and pairs:{indentExpr v}"
        return ← withLocalDeclD n ty fun y => do
          return .draw a (← read self fuel ((y.fvarId!, .var (.bound d)) :: σ) (d + 1) (body.instantiate1 y))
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
          return ← readArgs σ (read self fuel σ) (fun _ xs => return .self (← bitNames e xs)) d 0 [] (xs.toList.eraseIdx f.number)
      let env ← getEnv
      if (Structural.eqnInfoExt.find? env c).isSome then outside e
      unless (`LogicSkel).isPrefixOf c do outside e
      let some v := (env.find? c).bind Cleap.Meta.valueOrProof? | outside e
      let f := c.replacePrefix `LogicSkel .anonymous
      -- A match on a parameter is joined with what stands below it, so the definition has a body `f.G` of its own.
      if env.contains (f ++ `G) || !(← xs.allM isBit) then
        let (Γ, _) ← REP178.readDef f
        unless Γ.length == xs.size do outside e
        return ← readArgs σ (read self fuel σ) (fun _ xs => return .fused f xs) d 0 [] xs.toList
      let v ← Cleap.Bridge.Extract.bare v
      -- Another definition: its parameters stand for the arguments, and it can't see the names of its caller.
      readArgs σ (read self fuel σ) (fun d ys => lambdaBoundedTelescope v xs.size fun ps body => do
        unless ps.size == xs.size do outside e
        return .inside f (← read none fuel ((ps.toList.map (·.fvarId!)).zip ((← bitNames e ys).map .var)) d body)) d 0 [] xs.toList

/-- **The readings of the two branches.** -/
def readDef (f : Name) : MetaM (REP167.Shape × Reading × Reading) := do
  let (sh, v) ← REP167.shape f
  lambdaTelescope v fun xs body => do
    let x := xs[sh.number]!
    let σ : Names := ((xs.toList.eraseIdx sh.number).map (·.fvarId!)).zipIdx.map fun (x, i) => (x, .var (.param i))
    let base ← read none 1000 σ 0 (← REP167.at' m!"`{f}`" (body.replaceFVar x (Lean.mkConst ``Cleap.Std.N.zero)))
    let step ← withLocalDeclD `k (Lean.mkConst ``Cleap.Std.N) fun k => do
      read (some (sh, k.fvarId!)) 1000 σ 0 (← REP167.at' m!"`{f}`" (body.replaceFVar x (mkApp (Lean.mkConst ``Cleap.Std.N.succ) k)))
    return (sh, base, step)

/-! ## The text -/

/-- The variable of a name under `d` bound ones. The last one comes first. -/
def index (d : Nat) : Name' → TermElabM Term
  | .param i => REP178.varTerm (d + i)
  | .bound l => REP178.varTerm (d - 1 - l)

/-- An argument as a term of `Arg`. -/
def argTerm (d : Nat) : Tree → TermElabM Term
  | .var x => do `(Arg.var $(← index d x))
  | .pair u v => do `(Arg.pair $(← argTerm d u) $(← argTerm d v))

def argsTerm (d : Nat) (xs : List Tree) : TermElabM Term := do
  xs.foldrM (fun x e => do `(Args.cons $(← argTerm d x) $e)) (← `(Args.nil))

/-- **The text of a reading** under `d` bound names. -/
def text (d : Nat) : Reading → TermElabM Term
  | .lit b => do `(Text.lit $(quote b))
  | .var x => do `(Text.var $(← index d x))
  | .free => `(Text.free)
  | .test e t f => do `(Text.enter (Text.test $(← text d e) (Text.leave $(← text d t)) (Text.leave $(← text d f))))
  | .bind a b | .arg _ a b => do `(Text.bind $(← text d a) $(← text (d + 1) b))
  | .draw a b | .argDraw _ a b => do `(Text.draw $(← REP178.shapeTerm a) $(← text (d + 1) b))
  | .post a b => do `(Text.post $(← text d a) $(← text d b))
  | .inside _ a => do `(Text.inside $(← text d a))
  | .fused f xs => do `(Text.inside (Text.placed (joined% $(mkIdent f)) $(← argsTerm d xs)))
  | .self xs => do `(Text.self rfl $(← vector (← xs.mapM (index d))))

/-- The text of a definition. -/
def textOf (sh : REP167.Shape) (base step : Reading) : TermElabM Expr := do
  let e ← `(({ base := $(← text 0 base), step := $(← text 0 step) } : Rec $(quote sh.bits)))
  let e ← withoutErrToSorry (elabTerm e none)
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-! ## The proof -/

/-- What the prover knows of the program. -/
structure Site where
  shape : REP167.Shape
  /-- The body of the program with the arguments in a function, at the fuel and the number of the call. -/
  call : Term
  /-- What is known of the self-call. -/
  known : Term

/-- The text and the program differ. -/
def differ {α : Type} (what : MessageData) (g : MVarId) : MetaM α := g.withContext do
  let (a, t, k) ← parts g
  throwError "pairs_agreement%: the text has {what} here, with the label {← reduce k}:{indentExpr (← whnfR a)}\n{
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

/-- The leaves among the arguments of a call: bits, and pairs that aren't written out. Each is changed by `f`, which gets its number. -/
def leaves (f : Nat → Expr → Expr) : Nat → Nat → Expr → MetaM (Expr × Nat)
  | 0, i, a => return (a, i)
  | fuel + 1, i, a => do
    match a.getAppFnArgs with
    | (``_root_.Prod.L.mk, #[α, β, u, v]) =>
      let (u, i) ← leaves f fuel i u
      let (v, i) ← leaves f fuel i v
      return (mkAppN a.getAppFn #[α, β, u, v], i)
    | _ =>
      let ty ← whnf (← inferType a)
      return if ty.isConstOf ``_root_.Bool.L || ty.isAppOf ``_root_.Prod.L then (f i a, i + 1) else (a, i)

def callLeaves (f : Nat → Expr → Expr) (t : Expr) : MetaM (Expr × Nat) := do
  let (args, i) ← t.getAppArgs.foldlM (fun (done, i) a => do
    let (a, i) ← leaves f 64 i a
    return (done.push a, i)) (#[], 0)
  return (mkAppN t.getAppFn args, i)

/-- The `i`-th leaf of a call `t`, and the call as a function of it. -/
def leaf (what : MessageData) (g : MVarId) (t : Expr) (i : Nat) : TermElabM (Expr × Expr) := g.withContext do
  let found := `found
  let (t', _) ← callLeaves (fun j a => if i == j then mkApp (.const found []) a else a) t
  let some e := (t'.find? (·.isAppOfArity found 1)).map (·.appArg!) | differ what g
  let (body, _) ← callLeaves (fun j a => if i == j then .bvar 0 else a) t
  return (e, .lam `y (← inferType e) body .default)

/-- An unknown `v` of the program, `t = body v`, gets its name. -/
def drawn (what : MessageData) (g : MVarId) (a : REP178.Shape) (v body : Expr) : TermElabM MVarId := g.withContext do
  let [g] ← rule what g (← `(Writes.draw (a := $(← REP178.shapeTerm a)) (v := $(← exprToSyntax v))
      (body := $(← exprToSyntax body)) rfl ?_)) 1
    | differ what g
  return g

/-- **Proves a goal `Writes n self s env a t k` for the text of a reading** under `d` bound names, by recursion on the reading. -/
def prove (site : Site) : Nat → Reading → MVarId → TermElabM Unit
  | d, .bind a b, g => do
    let .letE x ty e body _ := (← parts g).2.1.headBeta | differ "a `let`" g
    let (g₁, g₂) ← bound "a `let`" g e (.lam x ty body .default)
    prove site d a g₁; prove site (d + 1) b g₂
  | d, .draw a b, g => do
    let .letE x ty v body _ := (← parts g).2.1.headBeta | differ "an unknown" g
    prove site (d + 1) b (← drawn "an unknown" g a v (.lam x ty body .default))
  | _, .lit b, g => do last m!"the bit `{b}`" (← stripped g) (← `(Writes.lit $(quote b)))
  | _, .var _, g => do last "a variable" (← stripped g) (← `(Writes.var _ rfl))
  | _, .free, g => do last "a draw" (← stripped g) (← `(Writes.free))
  | d, .test e t f, g => do
    let g ← stripped g
    let some (.str c "L") := (← parts g).2.1.getAppFn.constName? | differ "a match" g
    let [g₁, g₂, g₃] ← rule "a match" g (← `(Writes.match' (M := $(mkIdent (c ++ `L)))
      (Cleap.REP76.isTest $(mkIdent (c ++ `G))) ?_ ?_ ?_)) 3 | differ "a match" g
    prove site d e g₁; prove site d f g₂; prove site d t g₃
  | d, .post a b, g => do
    let g ← stripped g
    let [g₁, g₂] ← rule "`&>`" g (← `(Writes.post ?_ ?_)) 2 | differ "`&>`" g
    prove site d a g₁; prove site d b g₂
  | d, .inside f a, g => do
    let what := m!"the body of `{f}`"
    let g ← stripped g
    unless (← parts g).2.1.isAppOf (f ++ `L) do differ what g
    let [g'] ← rule what g (← `(Writes.inside ?_)) 1 | differ what g
    let some t ← g'.withContext do delta? (← parts g').2.1 | differ what g
    prove site d a (← withProgram g' t)
  | d, .fused f xs, g => do
    let what := m!"the joined match of `{f}`"
    let g ← stripped g
    let t := (← parts g).2.1
    unless t.isAppOf (f ++ `L) do differ what g
    let args ← (t.getAppArgs.toList.drop 1).mapM fun a => g.withContext (exprToSyntax a)
    let id := mkIdent f
    last what g (← `(Writes.fused (joined% $id) $(← argsTerm d xs) ((joined_agreement% $id) _ $(args.toArray)*)))
  | _, .self _, g => do
    let what : MessageData := "the call of the definition itself"
    let g ← stripped g
    let t := (← parts g).2.1
    let ks ← bitArgs g t
    unless t.isAppOf (site.shape.name ++ `G) && ks.length == site.shape.bits do differ what g
    let env ← ks.mapM fun k => g.withContext (exprToSyntax t.getAppArgs[k]!)
    let each ← cases env.length
    last what g (← `(Writes.self (m := $(quote site.shape.bits)) (q := $site.call) $site.known rfl _ $(← vector env) $each))
  | d, .arg i a b, g => do
    let what : MessageData := "an argument that is bound first"
    let g ← stripped g
    let (e, body) ← leaf what g (← parts g).2.1 i
    let (g₁, g₂) ← bound what g e body
    prove site d a g₁; prove site (d + 1) b g₂
  | d, .argDraw i a b, g => do
    let what : MessageData := "an unknown as an argument"
    let g ← stripped g
    let (v, body) ← leaf what g (← parts g).2.1 i
    prove site (d + 1) b (← drawn what g a v body)
where
  stripped (g : MVarId) : TermElabM MVarId := do withProgram g (strip 100 (← parts g).2.1)
  last (what : MessageData) (g : MVarId) (r : Term) : TermElabM Unit := do discard <| rule what g r 0

/-- **The proof** that the program of `f` follows the text of `h`. -/
def agreement (f h : Name) : TermElabM Expr := leavingNothing do
  let (sh, _) ← REP167.shape f
  let (sh', base, step) ← readDef h
  unless sh.bits == sh'.bits do throwError "pairs_agreement%: `{f}` has {sh.bits} bits as arguments, and `{h}` has {sh'.bits}"
  let takesPlace ← forallTelescope (← getConstInfo (f ++ `L)).type fun xs _ => xs.anyM fun x =>
    return (← inferType x).isConstOf ``KicsLean.Supply
  unless takesPlace do
    throwError "pairs_agreement%: `{f}` has no draw, so its program takes no place for labels. There is no rule for that"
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
        congrArg (_root_.Bool.L.choice i [0, 1]) (funext fun | 0 => rfl | 1 => rfl | _ + 2 => rfl)) ?_ ?_))
  let [g₀, g₁] := gs | throwError "pairs_agreement%: `{f}.G` doesn't have the generator's equations"
  -- The goal of a branch, with the program's body in it.
  let start (g : MVarId) (names : List Name) (reading : Reading) : TermElabM Unit := do
    let (xs, g) ← g.introN names.length names
    g.withContext do
      let t := (← parts g).2.1.headBeta
      let g ← withProgram g (← REP167.bodyAt f t.getAppArgs)
      let (call, known) ← match ← xs.toList.mapM fun x => exprToSyntax (.fvar x) with
        | [k, n, _, x, _, _, h] => pure (← `(fun s e => $body $k $n s $x e), h)
        -- At `zero` the text can't have a call of the definition itself.
        | _ => pure (← `(fun _ _ => .fail), ← `(rfl))
      prove { shape := sh, call, known } 0 reading g
  start g₀ [`k, `n, `s, `e] base
  start g₁ [`k, `n, `s, `x, `e, `self, `h] step
  mkExpectedTypeHint (← instantiateMVars main) (← instantiateMVars goal)

/-- The definition that an identifier names, found by its program. -/
def defOf (id : Ident) : TermElabM Name := do
  let n ← try realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L)) catch _ =>
    throwErrorAt id "pairs%: `{id.getId}` is not a `@[logic]` definition"
  return n.getPrefix

/-- **`pairs% f`**: the text of `f` with both fuels and its unknown pairs, read from its definition. -/
elab "pairs% " id:ident : term => do
  let (sh, base, step) ← readDef (← defOf id)
  leavingNothing (textOf sh base step)

/-- **`pairs_agreement% f`**: the generated program of `f` is its text, at every fuel. -/
elab "pairs_agreement% " id:ident : term => do
  let f ← defOf id
  agreement f f

/-- `pairs_agreement% f for g`: the program of `f` is the text of `g`, if it is. -/
elab "pairs_agreement% " id:ident " for " other:ident : term => do agreement (← defOf id) (← defOf other)

end Cleap.REP211
