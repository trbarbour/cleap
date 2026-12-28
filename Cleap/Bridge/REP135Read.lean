import Cleap.Bridge.REP125Read
import Cleap.Bridge.REP135Shared

/-!
# Cleap.Bridge.REP135Read: the proof for a query that calls with an argument, made by a program (step REP135)

doc/TASK-LEAN-AFTER-1201.md (#1258), "REP135"; `Cleap/Bridge/REP135Shared.lean`; doc/reports/REPORT-REP135.md. The
text is that of the library's reader `source%`, which writes a call out as a `let` of its argument. The program goes
along that text and the generated term, and at a call it uses the proof for the definition, made once and before.

* **`takes% f`** proves `Takes` for a definition with one input: it follows its text for every tree.
* **`shared% q`** is the laid text of a query without inputs, and **`sharedStands% q`** proves step REP125's `Stands`.
  `sharedStands% q for o` tries another text `o`.

A definition may call others, with one argument or none. What isn't in the fragment is refused with a message: two
inputs, an input or a result that isn't a bit, a recursion, and what step REP76 refuses. The elaborators aren't
trusted: the kernel checks each proof. **No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP135

open KicsLean Cleap.REP31 Cleap.REP35 Cleap.REP125
open Cleap.REP76 hiding differ

/-- The text of a definition with one input, after the generator's substitution. Nothing is known of the input. The
elaborators refuse `none`. -/
def inputText (o : Option (Raw 1)) : Raw 1 := (o.getD (.lit false)).known fun _ => none

open Lean Meta Elab Term

/-- A definition that is called: how many inputs it has, the proof for every fuel, place and input, and its places. -/
structure Callee where
  inputs : Nat
  proof : Expr
  places : List (List Nat)

/-- The definitions that were read, by name. -/
abbrev Callees := List (Name × Callee)

/-- What stays the same along the term. -/
structure Site where
  fuel : Expr
  supply : Expr
  callees : Callees

/-- The user's name of the definition whose generated program is `c`. -/
def programOf (c : Name) : MetaM (Option Name) := do
  let .str q "L" := c | return none
  return if (← getEnv).contains (`LogicSkel ++ q) then some q else none

/-- The number of inputs of a definition, and whether its program gets a place. Each input and the result is a bit. -/
def shape (q : Name) : MetaM (Nat × Bool) := do
  let own := Lean.mkConst ``_root_.Bool.L
  forallTelescope (← inferType (Lean.mkConst (q ++ `L))) fun xs res => do
    let tys ← xs.mapM fun x => inferType x
    let draws := tys.size > 1 && tys[1]!.isConstOf ``Supply
    let rest := tys.extract (if draws then 2 else 1) tys.size
    unless res == own do throwError "the result of `{q}` isn't a bit"
    for t in rest do unless t == own do throwError "an input of `{q}` isn't a bit"
    if rest.size > 1 then throwError "`{q}` has {rest.size} inputs. At most one is in the fragment"
    return (rest.size, draws)

def program (q : Name) (draws : Bool) (n s : Expr) (input : Array Expr) : Expr :=
  mkAppN (Lean.mkConst (q ++ `L)) (#[n] ++ (if draws then #[s] else #[]) ++ input)

/-- **The proof of `Written n s t r env l k k'`** by recursion on the text `r`, with `l` and `k'`. -/
def prove (σ : Site) : Nat → Expr → Expr → Expr → Nat → TermElabM (Expr × List (List Nat) × Nat)
  | 0, _, _, _, _ => throwError "the text is too deep"
  | fuel + 1, t, r, env, k => do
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
    -- The proof for a definition that is called at the number `k`.
    let use (c : Callee) (k : Nat) := (mkApp2 c.proof σ.fuel (mkApp2 (Lean.mkConst ``Supply.site) (N k) σ.supply),
      c.places.map (· ++ [k]), k + min 1 c.places.length)
    let callee? (t : Expr) : TermElabM (Option (Name × Callee)) := do
      let some c := t.getAppFn.constName? | return none
      let some q ← programOf c | return none
      let some c := σ.callees.lookup q | throwError "a recursion isn't in the fragment: `{q}`"
      return some (q, c)
    if let some (q, c) ← callee? t then
      if c.inputs == 0 then
        let (h, l, k') := use c k
        let h ← mkAppOptM ``Written.call #[none, none, none, some env, some (N k), none, none, none, none, some h]
        return ← done s!"no call of `{q}` with the number {k}" h l k'
    let r' ← whnf r
    let (rule, args) := r'.getAppFnArgs
    if rule == ``Raw.bind then
      -- A call shares its argument as a `let` of the program does.
      if let some (q, c) ← callee? t then
        let (he, l₁, k₁) ← prove σ fuel t.appArg! args[1]! env k
        let (h, l₂, k₂) := use c k₁
        let h ← mkAppM ``Written.apply #[he, h]
        return ← done s!"no call of `{q}` with the number {k₁}" h (l₁ ++ l₂) k₂
      let .letE x ty e body _ := t | differ "a `let`" t r'
      let (he, l₁, k₁) ← prove σ fuel e args[1]! env k
      let (hb, l₂, k₂) ← withLocalDeclD x ty fun v => do
        let env' ← mkAppM ``push #[← toRef v, env]
        let (h, l₂, k₂) ← prove σ fuel (body.instantiate1 v) args[2]! env' k₁
        return (← mkLambdaFVars #[v] h, l₂, k₂)
      let h ← mkAppOptM ``Written.bind #[none, none, none, none, none, none, none, none, none, some e,
        some (.lam x ty body .default), none, none, some he, some hb]
      return ← done "a `let`" h (l₁ ++ l₂) k₂
    -- The generator names the bit of some matches first.
    if let .letE _ _ e body _ := t then return ← prove σ fuel (body.instantiate1 e) r env k
    let (g, xs) := t.getAppFnArgs
    let one (f : Expr) := (mkApp f (Lean.mkConst ``Unit.unit)).headBeta
    if rule == ``Raw.lit then
      let own ← mkAppM ``_root_.Bool.L.toRef #[t]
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
      let (ha, _, _) ← prove σ fuel (one xs[3]!) args[1]! env (k + 1)
      let (hb, _, _) ← prove σ fuel (one xs[4]!) args[2]! env (k + 1)
      return ← done s!"`<|>` with the number {k}" (← mkAppM ``Written.or #[N k, ha, hb]) [[k]] (k + 1)
    if rule == ``Raw.test then
      unless xs.size == 4 && g.getString! == "L" && g != ``ensure.L do differ "a match" t r'
      let hM ← matchProof t.getAppFn
      let (he, l₁, k₁) ← prove σ fuel xs[3]! args[1]! env k
      let (ht, l₂, k₂) ← prove σ fuel (one xs[2]!) args[2]! env k₁
      let (hf, l₃, k₃) ← prove σ fuel (one xs[1]!) args[3]! env k₂
      let h ← mkAppOptM ``Written.test (#[none, none, none, none, none, none, none, none, none, none, none, none,
        some hM, some xs[3]!, some xs[2]!, some xs[1]!, none, none, none, some he, some ht, some hf])
      return ← done "a match" h (l₁ ++ (l₂ ++ l₃)) k₃
    if rule == ``Raw.eq then
      unless g == ``_root_.Bool.L.ofRef && xs.size == 1 do differ "`=:=`" t r'
      let (u, ys) := xs[0]!.getAppFnArgs
      unless u == ``unify && ys.size == 5 do differ "`=:=`" t r'
      let (ha, _, _) ← prove σ fuel ys[3]! args[1]! env (k + 1)
      let (hb, _, _) ← prove σ fuel ys[4]! args[2]! env (k + 1)
      return ← done s!"`=:=` with the number {k}" (← mkAppM ``Written.eq #[N k, ha, hb]) [[k]] (k + 1)
    if rule == ``Raw.post then
      unless g == ``ensure.L && 2 ≤ xs.size do differ "`&>`" t r'
      let (_, #[c]) := xs[xs.size - 2]!.getAppFnArgs | differ "`&>`" t r'
      let (ha, l₁, k₁) ← prove σ fuel c args[1]! env k
      let (hb, l₂, k₂) ← prove σ fuel xs.back! args[2]! env k₁
      return ← done "`&>`" (← mkAppM ``Written.post #[ha, hb]) (l₁ ++ l₂) k₂
    throwError "no rule for the text{indentExpr r'}"

/-- The proof for a definition whose whole body is a match on its input, by `ownMatch`. The branches come from the
generator's body, and they must not use the fuel. -/
def proveOwn (σ : Site) (q : Name) (draws : Bool) (x r env : Expr) : TermElabM (Expr × List (List Nat) × Nat) := do
  let bodyName := q ++ `G ++ `_f
  let bodyTy ← instantiateForall (← inferType (Lean.mkConst bodyName)) #[]
  let .forallE _ K _ _ := bodyTy | throwError "`{q}` has no generated body"
  let own := Lean.mkConst ``_root_.Bool.L
  let branch (b : Name) : MetaM Expr := withLocalDeclD `k K fun k => do
    let head := mkAppN (Lean.mkConst bodyName)
      (#[k, σ.fuel] ++ (if draws then #[σ.supply] else #[]) ++ #[Lean.mkConst b])
    let .forallE _ below _ _ ← whnf (← inferType head) | throwError "`{q}` has no generated body"
    withLocalDeclD `below below fun d => do
      let some t ← delta? (.app head d) | throwError "`{q}` has no generated body"
      let t ← whnfCore t
      if t.hasAnyFVar fun v => v == k.fvarId! || v == d.fvarId! || v == σ.fuel.fvarId! then
        throwError "the whole body of `{q}` is a match on its input, and a branch needs fuel. There the generated \
          program has one unit less than the text. Name the input first: `let y := x`"
      return t
  let (t, f) := (← branch ``_root_.Bool.L.true, ← branch ``_root_.Bool.L.false)
  let (rule, args) := (← whnf r).getAppFnArgs
  unless rule == ``Raw.test do differ "no match on the input" (program q draws σ.fuel σ.supply #[x]) r
  let (he, l₁, k₁) ← prove σ 1000 x args[1]! env 0
  let (ht, l₂, k₂) ← prove σ 1000 t args[2]! env k₁
  let (hf, l₃, k₃) ← prove σ 1000 f args[3]! env k₂
  let run ← withLocalDeclD `k K fun k => withLocalDeclD `b own fun b =>
    mkLambdaFVars #[k, b] (mkAppN k ((if draws then #[σ.supply] else #[]) ++ #[b]))
  let c ← forallTelescope K fun xs _ => mkLambdaFVars xs (mkConst ``_root_.Bool.L.cut)
  let (L, G) := (mkIdent (q ++ `L), mkIdent (q ++ `G))
  let same ← withSynthesize <| elabTerm (← `(ownMatch (L := $L) $(← exprToSyntax run) $(← exprToSyntax f)
    $(← exprToSyntax t) $(← exprToSyntax c) $G (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ => rfl))) none
  return (← mkAppM ``Written.own #[same, he, ht, hf], l₁ ++ (l₂ ++ l₃), k₃)

/-- The proof for the program of `q` with the text `r`, for every fuel, place and input, with its places. -/
def proveAll (callees : Callees) (q : Name) (inputs : Nat) (draws : Bool) (r : Expr) :
    TermElabM (Expr × List (List Nat) × Nat) :=
  withLocalDeclD `n (Lean.mkConst ``Nat) fun n => withLocalDeclD `s (Lean.mkConst ``Supply) fun s => do
    let input (k : Array Expr → TermElabM (Expr × List (List Nat) × Nat)) :=
      if inputs == 0 then k #[] else withLocalDeclD `x (Lean.mkConst ``_root_.Bool.L) fun x => k #[x]
    input fun xs => do
      let whole := program q draws n s xs
      let env ← xs.foldrM (fun x env => do mkAppM ``push #[← mkAppM ``_root_.Bool.L.toRef #[x], env]) (← noVars)
      let σ : Site := ⟨n, s, callees⟩
      let (h, l, k) ← if inputs == 1 && (← getEnv).contains (q ++ `G) then proveOwn σ q draws xs[0]! r env else do
        let some t ← delta? whole | throwError "`{q}` has no program"
        prove σ 1000 t r env 0
      let h ← mkExpectedTypeHint h
        (← mkAppM ``Written #[n, s, whole, r, env, toExpr l, mkNatLit 0, mkNatLit k])
      return (← mkLambdaFVars (#[n, s] ++ xs) h, l, k)

/-- The text of `q` as `source%` reads it, in the fragment of step REP76. -/
def sourceText (q : Name) : TermElabM Expr := do
  let o ← mkAppM ``ofTm #[(← Bridge.Extract.ofDeclOpenWith q).1]
  some! q o
  return o

/-- The definitions that `q` calls, those that they call, and so on, each proved once. A definition is added after
those that it calls. `above` are the ones that are being read. -/
def readAll : Nat → List Name → Callees → Name → TermElabM (Callees)
  | 0, _, _, q => throwError "too many layers: `{q}`"
  | fuel + 1, above, known, q => do
    let some ci := (← getEnv).find? (`LogicSkel ++ q) | throwError "`{q}` has no skeleton"
    let some v := Cleap.Meta.valueOrProof? ci | throwError "`{q}` has no body"
    let mut known := known
    for c in v.getUsedConstants do
      unless (Cleap.Meta.findIn Cleap.Meta.liftedFunExt (← getEnv) c).isSome do continue
      let c := Cleap.Meta.publicName (← getEnv) c
      if (known.lookup c).isSome then continue
      if c == q || above.contains c then throwError "a recursion isn't in the fragment: `{c}`"
      let (inputs, draws) ← shape c
      known ← readAll fuel (q :: above) known c
      let r ← mkAppM (if inputs == 0 then ``textOf else ``inputText) #[← sourceText c]
      let (h, l, _) ← proveAll known c inputs draws r
      known := (c, ⟨inputs, h, l⟩) :: known
    return known

/-- The proof for `q` itself, whose text is `own?` or that of `source%`. -/
def readTop (id : Ident) (inputs : Nat) (own? : Option Expr := none) : TermElabM Expr := do
  let q ← queryName id
  let (m, draws) ← shape q
  unless m == inputs do
    throwError "`{q}` {if m == 0 then "has no input: use `sharedStands%`" else "has an input: use `takes%`"}"
  let known ← readAll 100 [] [] q
  let o ← own?.getDM (sourceText q)
  let r ← mkAppM (if inputs == 0 then ``textOf else ``inputText) #[o]
  return (← proveAll known q inputs draws r).1

/-- **`takes% f`**: the definition `f` with one input follows its text for every tree. -/
elab "takes% " id:ident : term => do instantiateMVars (← readTop id 1)

/-- **`shared% q`**: the text of `q` with its calls written out, and the place of each number. -/
elab "shared% " id:ident : term => do instantiateMVars (← mkAppM ``laid #[← readTop id 0])

/-- **`sharedStands% q`**: the generated program of `q` stands for `shared% q`. **`sharedStands% q for o`**: for the
text `o`, of type `Option (Raw 0)`. -/
syntax (name := sharedStx) "sharedStands% " ident (" for " term)? : term

@[term_elab sharedStx] def elabShared : TermElab := fun stx _ => do
  let own? ← if stx[2].getNumArgs == 2 then
      let o ← elabTermEnsuringType stx[2][1] (← mkAppM ``Option #[← mkAppM ``Raw #[mkNatLit 0]])
      synthesizeSyntheticMVarsNoPostponing
      pure (some (← instantiateMVars o))
    else pure none
  instantiateMVars (← mkAppM ``stands #[← readTop ⟨stx[1]⟩ 0 own?])

end Cleap.REP135
