import Cleap.Bridge.REP135Read
import Cleap.Bridge.REP146Inputs

/-!
# Cleap.Bridge.REP146Read: the proof for a query that calls with several arguments, made by a program (step REP146)

doc/TASK-LEAN-AFTER-1258.md (#1314), "REP146"; `Cleap/Bridge/REP146Inputs.lean`; doc/reports/REPORT-REP146.md. It goes
along the text of `source%` and the generated term, as the program of step REP135 does. At a call it takes the arguments
one after the other, each in the scope of those before it, and then uses the proof for the definition.

* **`inputs% f`** proves that a definition follows its text for all trees of its inputs, from a fuel on. For two inputs
  that is `Takes₂`.
* **`passes% q`** is the laid text of a query without inputs, and **`passesFrom% q`** proves `From` for it.
  `passesFrom% q for o` tries another text `o`.
* The least fuel is 0 as in step REP135, unless a definition is its own match and a branch uses fuel. Then it is one
  more than the branches need, and two at least. A caller needs what its definitions need.

A definition may call others, with any number of inputs. Inputs and results are bits, and there is no recursion. The
elaborators aren't trusted: the kernel checks each proof. **No command, rule or table reads this module, and the
generator is unchanged.**
-/

namespace Cleap.REP146

open KicsLean Cleap.REP31 Cleap.REP35 Cleap.REP125 Cleap.REP135
open Cleap.REP76 hiding differ

/-- The text of a definition with `m` inputs, after the generator's substitution. Nothing is known of the inputs. The
elaborators refuse `none`. -/
def inputsText {m : Nat} (o : Option (Raw m)) : Raw m := (o.getD (.lit false)).known fun _ => none

open Lean Meta Elab Term

/-- A definition that is called: how many inputs it has, its least fuel, its places, and the proof for every fuel, place
and input, and then for the condition on the fuel. -/
structure Callee where
  inputs : Nat
  need : Nat
  proof : Expr
  places : List (List Nat)
deriving Inhabited

/-- The definitions that were read, by name. -/
abbrev Callees := List (Name × Callee)

/-- What stays the same along the term. `enough` proves `need ≤ fuel`. -/
structure Site where
  fuel : Expr
  need : Nat
  enough : Expr
  supply : Expr
  callees : Callees

/-- The number of inputs of a definition, and whether its program gets a place. Each input and the result is a bit. -/
def shape (q : Name) : MetaM (Nat × Bool) := do
  let own := Lean.mkConst ``_root_.Bool.L
  forallTelescope (← inferType (Lean.mkConst (q ++ `L))) fun xs res => do
    let tys ← xs.mapM fun x => inferType x
    let draws := tys.size > 1 && tys[1]!.isConstOf ``Supply
    let rest := tys.extract (if draws then 2 else 1) tys.size
    unless res == own do throwError "the result of `{q}` isn't a bit"
    for t in rest do unless t == own do throwError "an input of `{q}` isn't a bit"
    return (rest.size, draws)

/-- `a ≤ b` for two numbers. -/
def leProof (a b : Nat) : MetaM Expr := do mkDecideProof (← mkLe (mkNatLit a) (mkNatLit b))

/-- The scope with these inputs, the first one bound first. -/
def scope (xs : Array Expr) (env : Expr) : MetaM Expr :=
  xs.foldlM (fun env x => do mkAppM ``push #[← mkAppM ``_root_.Bool.L.toRef #[x], env]) env

/-- **The proof of `Written n s t r env l k k'`** by recursion on the text `r`, with `l` and `k'`. -/
def prove (σ : Site) (depth : Nat) (t r env : Expr) (k : Nat) : TermElabM (Expr × List (List Nat) × Nat) := do
  let depth + 1 := depth | throwError "the text is too deep"
  let t := t.headBeta
  let N := mkNatLit
  let goal (t r env : Expr) (l : List (List Nat)) (k k' : Nat) :=
    mkAppM ``Written #[σ.fuel, σ.supply, t, r, env, toExpr l, N k, N k']
  let toRef (t : Expr) := mkAppM ``_root_.Bool.L.toRef #[t]
  -- Each proof is stated with its places and numbers as literals.
  let done (what : String) (h : Expr) (l : List (List Nat)) (k' : Nat) := do
    let g ← goal t r env l k k'
    unless ← isDefEq (← inferType h) g do differ what t r
    return (← mkExpectedTypeHint h g, l, k')
  let bindRule (x : Name) (ty e body he hb : Expr) :=
    mkAppOptM ``Written.bind #[none, none, none, none, none, none, none, none, none, some e,
      some (.lam x ty body .default), none, none, some he, some hb]
  let callee? : TermElabM (Option (Name × Callee)) := do
    let some c := t.getAppFn.constName? | return none
    let some q ← programOf c | return none
    let some c := σ.callees.lookup q | throwError "a recursion isn't in the fragment: `{q}`"
    return some (q, c)
  if let some (q, c) ← callee? then return ← call depth q c 0 t r env k
  let r' ← whnf r
  let (rule, args) := r'.getAppFnArgs
  if rule == ``Raw.bind then
    let .letE x ty e body _ := t | differ "a `let`" t r'
    let (he, l₁, k₁) ← prove σ depth e args[1]! env k
    let (hb, l₂, k₂) ← withLocalDeclD x ty fun v => do
      let (h, l₂, k₂) ← prove σ depth (body.instantiate1 v) args[2]! (← scope #[v] env) k₁
      return (← mkLambdaFVars #[v] h, l₂, k₂)
    return ← done "a `let`" (← bindRule x ty e body he hb) (l₁ ++ l₂) k₂
  -- The generator names the bit of some matches first.
  if let .letE _ _ e body _ := t then return ← prove σ depth (body.instantiate1 e) r env k
  let (g, xs) := t.getAppFnArgs
  let one (f : Expr) := (mkApp f (Lean.mkConst ``Unit.unit)).headBeta
  if rule == ``Raw.lit then
    let own ← toRef t
    for (c, b) in [(``Written.false, ``KicsLean.Bool.L.false), (``Written.true, ``KicsLean.Bool.L.true)] do
      if ← isDefEq own (Lean.mkConst b) then
        return ← done "a value" (← mkAppOptM c #[some σ.fuel, some σ.supply, none, some env, some (N k)]) [] k
    differ "a value" t r'
  if rule == ``Raw.var then
    let h ← mkEqRefl (← toRef t)
    let want ← mkEq (mkApp env args[1]!) (← toRef t)
    unless ← isDefEq (← inferType h) want do differ "a variable" t r'
    return ← done "a variable" (← mkAppOptM ``Written.var #[some σ.fuel, some σ.supply, none, some env, some (N k),
      some args[1]!, some t, some h]) [] k
  if rule == ``Raw.free then
    return ← done s!"an unknown with the number {k}"
      (← mkAppOptM ``Written.free #[some σ.fuel, some σ.supply, none, some env, some (N k)]) [[k]] (k + 1)
  if rule == ``Raw.or then
    unless g == ``Cleap.choice2 && xs.size == 5 do differ "`<|>`" t r'
    let (ha, _, _) ← prove σ depth (one xs[3]!) args[1]! env (k + 1)
    let (hb, _, _) ← prove σ depth (one xs[4]!) args[2]! env (k + 1)
    return ← done s!"`<|>` with the number {k}" (← mkAppM ``Written.or #[N k, ha, hb]) [[k]] (k + 1)
  if rule == ``Raw.test then
    unless xs.size == 4 && g.getString! == "L" && g != ``ensure.L do differ "a match" t r'
    let hM ← matchProof t.getAppFn
    let (he, l₁, k₁) ← prove σ depth xs[3]! args[1]! env k
    let (ht, l₂, k₂) ← prove σ depth (one xs[2]!) args[2]! env k₁
    let (hf, l₃, k₃) ← prove σ depth (one xs[1]!) args[3]! env k₂
    let h ← mkAppOptM ``Written.test (#[none, none, none, none, none, none, none, none, none, none, none, none,
      some hM, some xs[3]!, some xs[2]!, some xs[1]!, none, none, none, some he, some ht, some hf])
    return ← done "a match" h (l₁ ++ (l₂ ++ l₃)) k₃
  if rule == ``Raw.eq then
    unless g == ``_root_.Bool.L.ofRef && xs.size == 1 do differ "`=:=`" t r'
    let (u, ys) := xs[0]!.getAppFnArgs
    unless u == ``unify && ys.size == 5 do differ "`=:=`" t r'
    let (ha, _, _) ← prove σ depth ys[3]! args[1]! env (k + 1)
    let (hb, _, _) ← prove σ depth ys[4]! args[2]! env (k + 1)
    return ← done s!"`=:=` with the number {k}" (← mkAppM ``Written.eq #[N k, ha, hb]) [[k]] (k + 1)
  if rule == ``Raw.post then
    unless g == ``ensure.L && 2 ≤ xs.size do differ "`&>`" t r'
    let (_, #[c]) := xs[xs.size - 2]!.getAppFnArgs | differ "`&>`" t r'
    let (ha, l₁, k₁) ← prove σ depth c args[1]! env k
    let (hb, l₂, k₂) ← prove σ depth xs.back! args[2]! env k₁
    return ← done "`&>`" (← mkAppM ``Written.post #[ha, hb]) (l₁ ++ l₂) k₂
  throwError "no rule for the text{indentExpr r'}"
where
  /-- A call of `q` whose first `i` arguments are bound. When all are, they are the last variables of the scope, and the
  definition's own proof is used. -/
  call (depth : Nat) (q : Name) (c : Callee) (i : Nat) (t r env : Expr) (k : Nat) :
      TermElabM (Expr × List (List Nat) × Nat) := do
    let depth + 1 := depth | throwError "the text is too deep"
    let args := t.getAppArgs
    let first := args.size - c.inputs
    let done (h : Expr) (l : List (List Nat)) (k' : Nat) := do
      let g ← mkAppM ``Written #[σ.fuel, σ.supply, t, r, env, toExpr l, mkNatLit k, mkNatLit k']
      unless ← isDefEq (← inferType h) g do differ s!"no call of `{q}` with the number {k}" t r
      return (← mkExpectedTypeHint h g, l, k')
    if i < c.inputs then
      let (rule, rs) := (← whnf r).getAppFnArgs
      unless rule == ``Raw.bind do
        throwError "the text has no argument {i + 1} for `{q}` here:{indentExpr r}"
      let a := args[first + i]!
      let (ha, l₁, k₁) ← prove σ depth a rs[1]! env k
      let ty ← inferType a
      let (hb, body, l₂, k₂) ← withLocalDeclD `x ty fun v => do
        let t := mkAppN t.getAppFn (args.set! (first + i) v)
        let (h, l₂, k₂) ← call depth q c (i + 1) t rs[2]! (← scope #[v] env) k₁
        return (← mkLambdaFVars #[v] h, ← mkLambdaFVars #[v] t, l₂, k₂)
      let h ← mkAppOptM ``Written.bind #[none, none, none, none, none, none, none, none, none, some a, some body,
        none, none, some ha, some hb]
      done h (l₁ ++ l₂) k₂
    else
      let xs := args.extract first args.size
      let enough ← mkAppM ``Nat.le_trans #[← leProof c.need σ.need, σ.enough]
      let below := mkApp2 (Lean.mkConst ``Supply.site) (mkNatLit k) σ.supply
      let w := mkApp (mkAppN c.proof (#[σ.fuel, below] ++ xs)) enough
      -- The scope without the inputs, and the proof that they are its last variables.
      let mut out := env
      for _ in xs do out := out.appArg!
      let mut same ← mkAppM ``last_none #[out]
      for x in xs do same ← mkAppM ``last_push #[← mkAppM ``_root_.Bool.L.toRef #[x], same]
      let l := c.places.map (· ++ [k])
      done (← mkAppM ``Written.passLast #[same, w]) l (k + min 1 l.length)

/-- A definition whose whole body is a match on one of its inputs: which input that is, and its branches for `true` and
`false`, taken from the generator's body. -/
structure OwnMatch where
  input : Nat
  yes : Expr
  no : Expr

def ownMatch? (q : Name) (draws : Bool) (n s : Expr) (xs : Array Expr) (r : Expr) : MetaM (Option OwnMatch) := do
  unless (← getEnv).contains (q ++ `G) do return none
  let bodyName := q ++ `G ++ `_f
  let .forallE _ K _ _ ← inferType (Lean.mkConst bodyName) | throwError "`{q}` has no generated body"
  let (rule, args) := (← whnf r).getAppFnArgs
  let (bit, x) := (← whnf args[1]!).getAppFnArgs
  let input ← if rule == ``Raw.test && bit == ``Raw.var then
      evalNat (← whnf (← mkAppM ``Fin.val #[x[1]!])) else pure none
  let some input := input | differ "no match on an input" (program q draws n s xs) r
  -- The input that was bound last is the variable 0.
  let input := xs.size - 1 - input
  let branch (b : Name) : MetaM Expr := withLocalDeclD `k K fun k => do
    -- The body takes the inputs that stay the same first.
    let head := mkAppN (Lean.mkConst bodyName)
      (#[k, n] ++ (if draws then #[s] else #[]) ++ xs.eraseIdxIfInBounds input ++ #[Lean.mkConst b])
    let .forallE _ below _ _ ← whnf (← inferType head) | throwError "`{q}` has no generated body"
    withLocalDeclD `below below fun d => do
      let some t ← delta? (.app head d) | throwError "`{q}` has no generated body"
      -- A `let` at the top of the branch stays.
      let t ← withConfig (fun c => { c with zeta := false }) (whnfCore t)
      if t.hasAnyFVar fun v => v == k.fvarId! || v == d.fvarId! then throwError "`{q}` has no generated body"
      return t
  return some ⟨input, ← branch ``_root_.Bool.L.true, ← branch ``_root_.Bool.L.false⟩

/-- The proof for such a definition. If the branches don't use the fuel, that is step REP135's rule, and otherwise the
one with two fuels, where the branches follow their texts from the fuel `m` on. -/
def proveOwn (σ : Site) (q : Name) (draws : Bool) (xs : Array Expr) (own : OwnMatch) (m? : Option Nat) (r env : Expr) :
    TermElabM (Expr × List (List Nat) × Nat) := do
  let (_, args) := (← whnf r).getAppFnArgs
  let bitTy := Lean.mkConst ``_root_.Bool.L
  let .forallE _ K _ _ ← inferType (Lean.mkConst (q ++ `G ++ `_f)) | throwError "`{q}` has no generated body"
  let place := if draws then 1 else 0
  let given := (if draws then #[σ.supply] else #[]) ++ xs.eraseIdxIfInBounds own.input
  -- The generator's body and its recursive calls take the matched input last. `L` is the program in that order.
  let run ← withLocalDeclD `k K fun k => withLocalDeclD `b bitTy fun b =>
    mkLambdaFVars #[k, b] (mkAppN k (given.push b))
  let L ← withLocalDeclD `n (Lean.mkConst ``Nat) fun n => forallTelescope K fun ys _ =>
    mkLambdaFVars (#[n] ++ ys) (mkAppN (Lean.mkConst (q ++ `L))
      (#[n] ++ ys.pop.insertIdxIfInBounds (place + own.input) ys.back!))
  let c ← forallTelescope K fun xs _ => mkLambdaFVars xs (mkConst ``_root_.Bool.L.cut)
  let G ← withLocalDeclD `k K fun k => withLocalDeclD `n (Lean.mkConst ``Nat) fun n => do
    mkLambdaFVars #[k, n] (mkAppN (Lean.mkConst (q ++ `G))
      (#[k, n] ++ given))
  let (he, l₁, k₁) ← prove σ 1000 xs[own.input]! args[1]! env 0
  match m? with
  | none =>
    let (ht, l₂, k₂) ← prove σ 1000 own.yes args[2]! env k₁
    let (hf, l₃, k₃) ← prove σ 1000 own.no args[3]! env k₂
    let same ← withSynthesize <| elabTerm (← `(ownMatch₁ (L := $(← exprToSyntax L)) $(← exprToSyntax run)
      $(← exprToSyntax c) $(← exprToSyntax G) $(← exprToSyntax own.no) $(← exprToSyntax own.yes) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl))) none
    return (← mkAppM ``Written.own #[same, he, ht, hf], l₁ ++ (l₂ ++ l₃), k₃)
  | some m =>
    let branch (t r : Expr) (k : Nat) : TermElabM (Expr × List (List Nat) × Nat) :=
      withLocalDeclD `n (Lean.mkConst ``Nat) fun n => do
        withLocalDeclD `enough (← mkLe (mkNatLit m) n) fun i => do
          let (h, l, k') ← prove { σ with fuel := n, need := m, enough := i } 1000 (t.replaceFVar σ.fuel n) r env k
          return (← mkLambdaFVars #[n, i] h, l, k')
    let (ht, l₂, k₂) ← branch own.yes args[2]! k₁
    let (hf, l₃, k₃) ← branch own.no args[3]! k₂
    let (yes, no) := (← mkLambdaFVars #[σ.fuel] own.yes, ← mkLambdaFVars #[σ.fuel] own.no)
    let same ← withSynthesize <| elabTerm (← `(ownMatch₂ (L := $(← exprToSyntax L)) $(← exprToSyntax run)
      $(← exprToSyntax no) $(← exprToSyntax yes) $(← exprToSyntax c) $(← exprToSyntax G) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl))) none
    let F ← withLocalDeclD `b bitTy fun b =>
      mkLambdaFVars #[σ.fuel, b] (program q draws σ.fuel σ.supply (xs.set! own.input b))
    let h ← mkAppOptM ``Written.ownFuel #[none, none, none, none, none, none, none, none, none, none, none, some F,
      some yes, some no, some xs[own.input]!, none, none, none, some (mkNatLit m), some same, some (← leProof 1 m),
      some σ.enough, some he, some ht, some hf]
    return (h, l₁ ++ (l₂ ++ l₃), k₃)

/-- The definitions that `q` calls itself. -/
def callsOf (q : Name) : MetaM (Array Name) := do
  let some ci := (← getEnv).find? (`LogicSkel ++ q) | throwError "`{q}` has no skeleton"
  let some v := Cleap.Meta.valueOrProof? ci | throwError "`{q}` has no body"
  let env ← getEnv
  return (v.getUsedConstants.filter fun c => (Cleap.Meta.findIn Cleap.Meta.liftedFunExt env c).isSome).map
    (Cleap.Meta.publicName env)

/-- The proof for the program of `q` with the text `r`, for every fuel, place and input, from the least fuel on. -/
def proveAll (callees : Callees) (q : Name) (inputs : Nat) (draws : Bool) (r : Expr) : TermElabM Callee :=
  withLocalDeclD `n (Lean.mkConst ``Nat) fun n => withLocalDeclD `s (Lean.mkConst ``Supply) fun s => do
    let decls := (Array.range inputs).map fun i => (Name.mkSimple s!"x{i + 1}", Lean.mkConst ``_root_.Bool.L)
    withLocalDeclsDND decls fun xs => do
      let whole := program q draws n s xs
      let env ← scope xs (← noVars)
      let below := (← callsOf q).foldl (fun m c => max m ((callees.lookup c).elim 0 (·.need))) 0
      let own? ← ownMatch? q draws n s xs r
      let uses := own?.any fun o => o.yes.containsFVar n.fvarId! || o.no.containsFVar n.fvarId!
      let need := if uses then max 1 below + 1 else below
      withLocalDeclD `enough (← mkLe (mkNatLit need) n) fun i => do
        let σ : Site := ⟨n, need, i, s, callees⟩
        let (h, l, k) ← match own? with
          | some own => proveOwn σ q draws xs own (if uses then some (max 1 below) else none) r env
          | none => do
            let some t ← delta? whole | throwError "`{q}` has no program"
            prove σ 1000 t r env 0
        let h ← mkExpectedTypeHint h
          (← mkAppM ``Written #[n, s, whole, r, env, toExpr l, mkNatLit 0, mkNatLit k])
        return ⟨inputs, need, ← mkLambdaFVars (#[n, s] ++ xs ++ #[i]) h, l⟩

/-- A text `o` as `source%` reads it, after the generator's substitution. -/
def textFor (inputs : Nat) (o : Expr) : MetaM Expr :=
  mkAppOptM ``inputsText #[some (mkNatLit inputs), some o]

/-- The definitions that `q` calls, those that they call, and so on, each proved once. A definition is added after
those that it calls. `above` are the ones that are being read. -/
def readAll (depth : Nat) (above : List Name) (known : Callees) (q : Name) : TermElabM Callees := do
  let depth + 1 := depth | throwError "too many layers: `{q}`"
  let mut known := known
  for c in ← callsOf q do
    if (known.lookup c).isSome then continue
    if c == q || above.contains c then throwError "a recursion isn't in the fragment: `{c}`"
    let (inputs, draws) ← shape c
    known ← readAll depth (q :: above) known c
    known := (c, ← proveAll known c inputs draws (← textFor inputs (← sourceText c))) :: known
  return known

/-- The proof for `q` itself, whose text is `own?` or that of `source%`. -/
def readTop (id : Ident) (query : Bool) (own? : Option Expr := none) : TermElabM Callee := do
  let q ← queryName id
  let (inputs, draws) ← shape q
  unless query == (inputs == 0) do
    throwError "`{q}` {if inputs == 0 then "has no input: use `passesFrom%`" else "has an input: use `inputs%`"}"
  let known ← readAll 100 [] [] q
  let o ← own?.getDM (sourceText q)
  proveAll known q inputs draws (← textFor inputs o)

/-- **`inputs% f`**: the definition `f` follows its text for all trees of its inputs, from its least fuel on. -/
elab "inputs% " id:ident : term => do instantiateMVars (← readTop id false).proof

/-- **`passes% q`**: the text of `q` with its calls written out, and the place of each number. -/
elab "passes% " id:ident : term => do instantiateMVars (← mkAppM ``laidFrom #[(← readTop id true).proof])

/-- **`passesFrom% q`**: the generated program of `q` stands for `passes% q`, from its least fuel on.
**`passesFrom% q for o`**: for the text `o`, of type `Option (Raw 0)`. -/
syntax (name := passesStx) "passesFrom% " ident (" for " term)? : term

@[term_elab passesStx] def elabPasses : TermElab := fun stx _ => do
  let own? ← if stx[2].getNumArgs == 2 then
      let o ← elabTermEnsuringType stx[2][1] (← mkAppM ``Option #[← mkAppM ``Raw #[mkNatLit 0]])
      synthesizeSyntheticMVarsNoPostponing
      pure (some (← instantiateMVars o))
    else pure none
  instantiateMVars (← mkAppM ``from_written #[(← readTop ⟨stx[1]⟩ true own?).proof])

end Cleap.REP146
