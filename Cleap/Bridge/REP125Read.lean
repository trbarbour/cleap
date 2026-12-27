import Cleap.Meta.Body
import Cleap.Bridge.REP125Layers
import Cleap.Bridge.REP76Agree

/-!
# Cleap.Bridge.REP125Read: a reader that keeps the calls of a query, and its proof producer (step REP125)

doc/TASK-LEAN-AFTER-1147.md (#1203), "REP125"; `Cleap/Bridge/REP125Layers.lean`; doc/reports/REPORT-REP125.md. The
library's reader `source%` writes the calls of a query out. Here a program puts a variable for each definition that the
query calls, and has the same reader read the rest. So a call stays where it is, and `source%` is unchanged.

* **`bodyOf`**: the reader's term as a `Body` of step REP56. A variable for a definition is a call. The generator's
  numbering is that of the text in the fragment of step REP76, and here a call may take a number too.
* `Body.given`: the generator's substitution. It never puts a value for a call: two calls are two draws.
* `Sim`: the rules of step REP76 for a text with calls. `Sim.call` is new.
* **`caller% q`** is the text of a query with one layer of calls, as a `Caller`, and **`called% q`** proves step
  REP106's `Called` for it.
* **`layers% q`** is the laid text of a query with any number of layers, and **`stands% q`** proves that the generated
  program stands for it.

What isn't in the fragment is refused with a message: a call with arguments (so every recursion), a call whose
result isn't a bit, for `caller%` a query without calls or with a second layer, and what step REP76 refuses.

The elaborators aren't trusted. The kernel checks each proof against its statement, and a client compares the text with
that of `source%`. **No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP56.Body

open Cleap.REP31 Cleap.REP35

variable {m : Nat}

/-- What a branch knows: if a variable was read, its value there. The result of a call has no name of its own. -/
def learn {Γ : Nat} (K : Raw.Facts Γ) (b : Bool) : Body m Γ → Raw.Facts Γ
  | var x => fun y => if y = x then some b else K y
  | _ => K

/-- Where the value of a variable was read, the value takes its place, as `Raw.known`. -/
def known : {Γ : Nat} → Body m Γ → Raw.Facts Γ → Body m Γ
  | _, lit b, _ => .lit b
  | _, var x, K => match K x with
    | some b => .lit b
    | none => .var x
  | _, free, _ => .free
  | _, pick b bs, _ => .pick b bs
  | _, or a b, K => .or (known a K) (known b K)
  | _, bind e body, K => .bind (known e K) (known body (push none K))
  | _, test e t f, K => .test (known e K) (known t (learn K true e)) (known f (learn K false e))
  | _, eq a b, K => .eq (known a K) (known b K)
  | _, post a b, K => .post (known a K) (known b K)
  | _, call f, _ => .call f

/-- The substitution over a whole text. -/
def given (p : Body m 0) : Body m 0 := p.known nobody

/-- The numbers of a text with its calls written out, if a definition `f` has `size f`. -/
def numbers (size : Fin m → Nat) : {Γ : Nat} → Body m Γ → Nat
  | _, lit _ | _, var _ => 0
  | _, free | _, pick .. => 1
  | _, or a b | _, eq a b => 1 + (numbers size a + numbers size b)
  | _, bind a b | _, post a b => numbers size a + numbers size b
  | _, test e t f => numbers size e + (numbers size t + numbers size f)
  | _, call f => size f

end Cleap.REP56.Body

namespace Cleap.REP125

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP56 Cleap.REP76 Cleap.REP106
open Cleap.Source (Ty Tm Var Ctx)

/-! ## The reader's term -/

section Body

variable {m : Nat} (size : Fin m → Nat)

/-- A match, unless both branches have something to number. A call counts if its definition has a number. -/
def branch {Γ : Nat} (e t f : Body m Γ) : Option (Body m Γ) :=
  if t.numbers size = 0 ∨ f.numbers size = 0 then some (.test e t f) else none

/-- An operator with a number, if its operands have nothing to number. -/
def plain {Γ : Nat} (op : Body m Γ → Body m Γ → Body m Γ) (a b : Body m Γ) : Option (Body m Γ) :=
  if a.numbers size = 0 ∧ b.numbers size = 0 then some (op a b) else none

/-- A variable of the text, or behind these one for each definition: that is a call. -/
def place (m Γ x : Nat) : Option (Body m Γ) :=
  if h : x < Γ then some (.var ⟨x, h⟩) else if h : x - Γ < m then some (.call ⟨x - Γ, h⟩) else none

/-- **The reader's term as a text with calls**, if it is in the fragment. It has `Γ` variables, and behind them one for
each definition. -/
def bodyOf : {Δ : Ctx} → {a : Ty} → Tm Δ a → (Γ : Nat) → Option (Body m Γ)
  | _, .bit, .var x, Γ => place m Γ (ofVar x).val
  | _, .bit, .let_ (a := .bit) e body, Γ => (bodyOf e Γ).bind fun e => (bodyOf body (Γ + 1)).map (.bind e)
  | _, .bit, .choice e e', Γ => (bodyOf e Γ).bind fun e => (bodyOf e' Γ).bind (plain size .or e)
  | _, _, .zero, _ => some (.lit false)
  | _, _, .one, _ => some (.lit true)
  | _, .bit, .caseBit e f t, Γ =>
    (bodyOf e Γ).bind fun e => (bodyOf t Γ).bind fun t => (bodyOf f Γ).bind (branch size e t)
  | _, .bit, .free, _ => some .free
  | _, _, .eq (a := .bit) e e', Γ => (bodyOf e Γ).bind fun e => (bodyOf e' Γ).bind (plain size .eq e)
  | _, .bit, .guard e e', Γ => (bodyOf e Γ).bind fun e => (bodyOf e' Γ).map (.post e)
  | _, _, _, _ => none

end Body

/-- The text of a definition without calls, after the generator's substitution. The elaborators refuse `none`. -/
def textOf (o : Option (Raw 0)) : Raw 0 := (o.getD (.lit false)).given
/-- The same for a text with calls. -/
def bodyFrom {m : Nat} (o : Option (Body m 0)) : Body m 0 := (o.getD (.lit false)).given

/-- **A query with one layer of calls**: the texts of the definitions, and its own text with the calls in it. -/
structure Caller where
  defs : List (Raw 0)
  body : Body defs.length 0

/-- The text of each definition. -/
abbrev Caller.raw (c : Caller) : Fin c.defs.length → Raw 0 := c.defs.get

def callerOf {Δ : Ctx} (defs : List (Raw 0)) (e : Tm Δ .bit) : Caller :=
  ⟨defs, bodyFrom (bodyOf (fun f => (defs.get f).labels) e 0)⟩

/-- A query with calls of laid texts. -/
def laidOf {Δ : Ctx} (defs : List Laid) (e : Tm Δ .bit) : Laid :=
  .of defs.get (bodyFrom (bodyOf (fun f => (defs.get f).text.labels) e 0))

/-! ## The rules -/

section Rules

variable {m : Nat} (defs : Fin m → Nat → Ref × Nat) (n : Nat) (s : Supply)

/-- **The generated term `t` is the translation of `p`**, with the numbers from `k` up to `k'`. A call `f` at the
number `k` gives `defs f k`. -/
def Sim (t : Own) {Γ : Nat} (p : Body m Γ) (env : Fin Γ → Ref) (k k' : Nat) : Prop :=
  p.trans (.at s) n defs env k = (t.toRef, k')

namespace Sim

variable {defs n s} {Γ : Nat} {env : Fin Γ → Ref} {k k₁ k₂ k₃ : Nat}

/-- **A call**, from what the definition gives at this number. -/
theorem call {f : Fin m} {t : Own} (h : t.toRef = (defs f k).1) (h' : (defs f k).2 = k₁) :
    Sim defs n s t (.call f) env k k₁ := Prod.ext h.symm h'

theorem false : Sim defs n s .false (.lit false) env k k := rfl
theorem true : Sim defs n s .true (.lit true) env k k := rfl
theorem var (x : Fin Γ) (t : Own) (h : env x = t.toRef) : Sim defs n s t (.var x) env k k := congrArg (·, k) h
theorem free (k : Nat) : Sim defs n s (NonDet.hole (Supply.idAt k s)) .free env k (k + 1) := rfl

theorem or (k : Nat) {a b : Own} {pa pb : Body m Γ} (ha : Sim defs n s a pa env (k + 1) (k + 1))
    (hb : Sim defs n s b pb env (k + 1) (k + 1)) :
    Sim defs n s (choice2 (Supply.idAt k s) (fun _ => a) fun _ => b) (.or pa pb) env k (k + 1) := by
  unfold Sim at *
  simp only [Body.trans, ha, hb]
  refine Prod.ext (congrArg (KicsLean.Bool.L.choice _ [0, 0]) (funext fun
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl)) rfl

/-- **A shared expression** is proved once, a call too. The body is proved for any value in its place. -/
theorem bind {e : Own} {body : Own → Own} {pe : Body m Γ} {pb : Body m (Γ + 1)} (he : Sim defs n s e pe env k k₁)
    (hb : ∀ x : Own, Sim defs n s (body x) pb (push x.toRef env) k₁ k₂) :
    Sim defs n s (body e) (.bind pe pb) env k k₂ := by
  unfold Sim at *
  simp only [Body.trans, he]; exact hb e

theorem test {M : Match} (hM : IsTest M) {e : Own} {t f : Unit → Own} {pe pt pf : Body m Γ}
    (he : Sim defs n s e pe env k k₁) (ht : Sim defs n s (t ()) pt env k₁ k₂) (hf : Sim defs n s (f ()) pf env k₂ k₃) :
    Sim defs n s (M n f t e) (.test pe pt pf) env k k₃ := by
  unfold Sim at *
  simp only [Body.trans, he, ht, hf, hM n f t e]

theorem eq (k : Nat) {a b : Own} {pa pb : Body m Γ} (ha : Sim defs n s a pa env (k + 1) (k + 1))
    (hb : Sim defs n s b pb env (k + 1) (k + 1)) :
    Sim defs n s (_root_.Bool.L.ofRef (unify (Supply.site k s) a b)) (.eq pa pb) env k (k + 1) := by
  unfold Sim at *
  simp only [Body.trans, ha, hb, _root_.Bool.L.toRef_ofRef]; rfl

theorem post {a b : Own} {pa pb : Body m Γ} (ha : Sim defs n s a pa env k k₁) (hb : Sim defs n s b pb env k₁ k₂) :
    Sim defs n s (ensure.L n a.toRef b) (.post pa pb) env k k₂ := by
  unfold Sim at *
  simp only [Body.trans, ha, hb, ensure_ref]

end Sim

end Rules

/-- A proof along the rules is one of step REP106's `Called`. -/
theorem called_of {q : Program Own} {m : Nat} {raw : Fin m → Raw 0} {p : Body m 0} {k : Nat}
    (h : ∀ (n : Nat) (s : Supply), Sim (called raw n s) n s (q n s) p nobody 0 k) : Called q raw p :=
  fun n s => (congrArg Prod.fst (h n s)).symm

/-- Or that the program stands for the laid text. -/
theorem stands_of {q : Program Own} {m : Nat} {defs : Fin m → Laid} {p : Body m 0} {k : Nat}
    (h : ∀ (n : Nat) (s : Supply), Sim (calls defs n s) n s (q n s) p nobody 0 k) : Stands q (.of defs p) :=
  .of fun n s => (congrArg Prod.fst (h n s)).symm

/-- A program without calls, by the rules of step REP76. -/
theorem leaf_of {q : Program Own} {r : Raw 0} {k : Nat}
    (h : ∀ (n : Nat) (s : Supply), REP76.Sim n s (q n s) r nobody 0 k) : Stands q (.leaf r) :=
  .leaf fun n s => (congrArg Prod.fst (h n s)).symm

/-! ## The program that reads -/

open Lean Meta Elab Term

/-- The definitions that the query with the skeleton `v` calls. Each has to be a bit without parameters. -/
def calleesOf (v : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for c in v.getUsedConstants do
    unless (Cleap.Meta.findIn Cleap.Meta.liftedFunExt env c).isSome do continue
    let user := Cleap.Meta.publicName env c
    let ty := (← getConstInfo c).type
    if (← whnf ty).isForall then
      throwError "a call with arguments isn't in the fragment: `{user}`"
    unless (← Bridge.Extract.bitCtors? ty).isSome do
      throwError "a call whose result isn't a bit isn't in the fragment: `{user}`"
    out := out.push c
  return out

/-- The skeleton of a query without parameters. -/
def skeletonOf (q : Name) : MetaM Expr := do
  let skel := `LogicSkel ++ q
  let some ci := (← getEnv).find? skel | throwError "`{q}` has no skeleton (is it a `@[logic]` definition?)"
  if (← whnf ci.type).isForall then throwError "`{q}` has parameters"
  let some v := Cleap.Meta.valueOrProof? ci | throwError "`{skel}` has no value"
  return v

/-- **The reader's term with a variable for each definition**, by the library's reader. -/
def readOpen (v : Expr) (callees : Array Name) : MetaM Expr := do
  let bit := Lean.mkConst ``Cleap.Source.Ty.bit
  let decls ← callees.mapM fun c => return (`f, fun _ => return (← getConstInfo c).type)
  withLocalDeclsD decls fun xs => do
    let v := v.replace fun e => do xs[← callees.findIdx? (e.isConstOf ·)]?
    let (e, _) ← (Bridge.Extract.tmOf (xs.toList.map fun x => .binder x.fvarId! bit) v).run #[]
    let e ← instantiateMVars e
    if e.hasFVar then throwError "a definition is used outside a call{indentExpr e}"
    return e

/-- The name before `L` in the generated program's name. -/
def queryName (id : Ident) : TermElabM Name := do
  let n ← try realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L)) catch _ =>
    throwErrorAt id "`{id.getId}` is not a `@[logic]` definition"
  return n.getPrefix

/-- Refuses a text that is `none`. -/
def some! (q : Name) (o : Expr) : MetaM Unit := do
  unless (← whnf o).isAppOf ``Option.some do
    throwError "the text of `{q}` is outside the fragment. Two causes are draws below `<|>` or `=:=`, and draws in \
      both branches of a match. The draws of a definition count as well"

/-- The text of a query without calls, by `source%`. -/
def leafText (q : Name) : MetaM Expr := do
  let o ← mkAppM ``ofTm #[← Bridge.Extract.ofDecl q]
  some! q o
  mkAppM ``textOf #[o]

/-- The generated program with a fuel and a place. A definition without a number gets no place. -/
def program (q : Name) (n s : Expr) : MetaM Expr := do
  let L := Lean.mkConst (q ++ `L)
  match ← forallTelescope (← inferType L) fun xs _ => return xs.size with
  | 1 => return mkApp L n
  | 2 => return mkApp2 L n s
  | _ => throwError "`{q}` has parameters"

/-! ## The program that applies the rules -/

/-- What stays the same along the term: the fuel, the place, what the calls give, and for each definition the proof
that its program gives it. -/
structure Site where
  fuel : Expr
  supply : Expr
  defs : Expr
  proofs : Array Expr

def differ {α : Type} (what : String) (t p : Expr) : MetaM α := do
  let p ← reduce p
  throwError "the text has {what} here:{indentExpr p}\nand the generated program has{indentExpr t}"

/-- **The proof of `Sim defs n s t p env k k'`** by recursion on the text `p`, with `k'`, as in step REP76. -/
def prove (σ : Site) : Nat → Expr → Expr → Expr → Nat → TermElabM (Expr × Nat)
  | 0, _, _, _, _ => throwError "the text is too deep"
  | fuel + 1, t, p, env, k => do
    let p ← whnf p
    let t := t.headBeta
    let (rule, args) := p.getAppFnArgs
    let N := mkNatLit
    let own := Lean.mkConst ``_root_.Bool.L
    let toRef (t : Expr) := mkAppM ``_root_.Bool.L.toRef #[t]
    let sim (t p env : Expr) (k k' : Nat) := mkAppM ``Sim #[σ.defs, σ.fuel, σ.supply, t, p, env, N k, N k']
    let fits (what : String) (goal proof : Expr) : TermElabM Expr := do
      unless ← isDefEq (← inferType proof) goal do differ what t p
      return proof
    -- Every rule begins with these.
    let common := #[none, some σ.defs, some σ.fuel, some σ.supply]
    if rule == ``Body.bind then
      let .letE x ty e body _ := t | differ "a `let`" t p
      let pe := args[2]!
      let pb := args[3]!
      let (he, k₁) ← prove σ fuel e pe env k
      let (hb, k₂) ← withLocalDeclD x ty fun v => do
        let env' ← mkAppM ``push #[← toRef v, env]
        let (h, k₂) ← prove σ fuel (body.instantiate1 v) pb env' k₁
        let h ← mkExpectedTypeHint h (← sim (body.instantiate1 v) pb env' k₁ k₂)
        return (← mkLambdaFVars #[v] h, k₂)
      let he ← mkExpectedTypeHint he (← sim e pe env k k₁)
      return (← mkAppOptM ``Sim.bind (common ++ #[none, none, none, none, none, some e, some (.lam x ty body .default),
        some pe, some pb, some he, some hb]), k₂)
    -- The generator names the bit of some matches first.
    if let .letE _ _ e body _ := t then return ← prove σ fuel (body.instantiate1 e) p env k
    if rule == ``Body.call then
      let some (.lit (.natVal f)) := (← evalFin args[2]!) | throwError "an unknown definition{indentExpr p}"
      let some proof := σ.proofs[f]? | throwError "an unknown definition{indentExpr p}"
      let here := mkApp2 (Lean.mkConst ``Supply.site) (N k) σ.supply
      let proof := mkApp2 proof σ.fuel here
      let goal ← mkEq (← toRef t) (← mkAppM ``Prod.fst #[mkApp2 σ.defs args[2]! (N k)])
      unless ← isDefEq (← inferType proof) goal do differ s!"a call with the number {k}" t p
      let next ← mkAppM ``Prod.snd #[mkApp2 σ.defs args[2]! (N k)]
      for k' in [k, k + 1] do
        if ← isDefEq next (N k') then
          let h' ← mkExpectedTypeHint (← mkEqRefl next) (← mkEq next (N k'))
          return (← mkAppOptM ``Sim.call (common ++ #[none, some env, some (N k), some (N k'), some args[2]!, some t,
            some (← mkExpectedTypeHint proof goal), some h']), k')
      differ s!"a call with the number {k}" t p
    if rule == ``Body.lit then
      let goal ← sim t p env k k
      for c in [``Sim.false, ``Sim.true] do
        let h ← mkAppOptM c (common ++ #[none, some env, some (N k)])
        if ← isDefEq (← inferType h) goal then return (h, k)
      differ "a value" t p
    if rule == ``Body.var then
      let h ← mkEqRefl (← toRef t)
      let want ← mkEq (mkApp env args[2]!) (← toRef t)
      unless ← isDefEq (← inferType h) want do differ "a variable" t p
      return (← mkAppOptM ``Sim.var (common ++ #[none, some env, some (N k), some args[2]!, some t, some h]), k)
    if rule == ``Body.free then
      let h ← mkAppOptM ``Sim.free (common ++ #[none, some env, some (N k)])
      return (← fits s!"an unknown with the number {k}" (← sim t p env k (k + 1)) h, k + 1)
    let (g, xs) := t.getAppFnArgs
    let one (f : Expr) := (mkApp f (Lean.mkConst ``Unit.unit)).headBeta
    if rule == ``Body.or then
      unless g == ``Cleap.choice2 && xs.size == 5 do differ "`<|>`" t p
      let (a, b) := (one xs[3]!, one xs[4]!)
      let (ha, _) ← prove σ fuel a args[2]! env (k + 1)
      let (hb, _) ← prove σ fuel b args[3]! env (k + 1)
      let h ← mkAppOptM ``Sim.or (common ++ #[none, none, some (N k), some a, some b, some args[2]!, some args[3]!,
        some ha, some hb])
      return (← fits s!"`<|>` with the number {k}" (← sim t p env k (k + 1)) h, k + 1)
    if rule == ``Body.test then
      unless xs.size == 4 && g.getString! == "L" && g != ``ensure.L && (← inferType t).isConstOf own.constName! do
        differ "a match" t p
      let hM ← matchProof t.getAppFn
      let (he, k₁) ← prove σ fuel xs[3]! args[2]! env k
      let (ht, k₂) ← prove σ fuel (one xs[2]!) args[3]! env k₁
      let (hf, k₃) ← prove σ fuel (one xs[1]!) args[4]! env k₂
      let h ← mkAppOptM ``Sim.test (common ++ #[none, some env, some (N k), some (N k₁), some (N k₂), some (N k₃),
        some t.getAppFn, some hM, some xs[3]!, some xs[2]!, some xs[1]!, some args[2]!, some args[3]!, some args[4]!,
        some he, some ht, some hf])
      return (← fits "a match" (← sim t p env k k₃) h, k₃)
    if rule == ``Body.eq then
      unless g == ``_root_.Bool.L.ofRef && xs.size == 1 do differ "`=:=`" t p
      let (u, ys) := xs[0]!.getAppFnArgs
      unless u == ``unify && ys.size == 5 do differ "`=:=`" t p
      let (ha, _) ← prove σ fuel ys[3]! args[2]! env (k + 1)
      let (hb, _) ← prove σ fuel ys[4]! args[3]! env (k + 1)
      let h ← mkAppOptM ``Sim.eq (common ++ #[none, none, some (N k), some ys[3]!, some ys[4]!, some args[2]!,
        some args[3]!, some ha, some hb])
      return (← fits s!"`=:=` with the number {k}" (← sim t p env k (k + 1)) h, k + 1)
    if rule == ``Body.post then
      unless g == ``ensure.L && 2 ≤ xs.size do differ "`&>`" t p
      let (_, #[c]) := xs[xs.size - 2]!.getAppFnArgs | differ "`&>`" t p
      let (ha, k₁) ← prove σ fuel c args[2]! env k
      let (hb, k₂) ← prove σ fuel xs.back! args[3]! env k₁
      let h ← mkAppOptM ``Sim.post (common ++ #[none, some env, some (N k), some (N k₁), some (N k₂), some c,
        some xs.back!, some args[2]!, some args[3]!, some ha, some hb])
      return (← fits "`&>`" (← sim t p env k k₂) h, k₂)
    throwError "no rule for the text{indentExpr p}"
where
  /-- The number of a definition. -/
  evalFin (f : Expr) : MetaM (Option Expr) := do
    let v ← whnf f
    unless v.isAppOfArity ``Fin.mk 3 do return none
    return (← Meta.evalNat (← whnf v.appFn!.appArg!)).map mkRawNatLit

/-- The empty scope. -/
def noVars : TermElabM Expr := do
  elabTermEnsuringType (← `(nobody)) (← mkArrow (← mkAppM ``Fin #[mkNatLit 0]) (Lean.mkConst ``KicsLean.Bool.L))

/-- `fun n s => …` with the term of the program `q`, opened. -/
def withProgram (q : Name) (k : Expr → Expr → Expr → Expr → TermElabM Expr) : TermElabM Expr :=
  withLocalDeclD `n (Lean.mkConst ``Nat) fun n => withLocalDeclD `s (Lean.mkConst ``Supply) fun s => do
    let whole ← program q n s
    let some t ← delta? whole | throwError "`{q}` has no program"
    mkLambdaFVars #[n, s] (← k n s whole t.headBeta)

def programFun (q : Name) : TermElabM Expr := withProgram q fun _ _ whole _ => return whole

/-- The proof that a query without calls stands for the text `r`. -/
def proveLeaf (q : Name) (r : Expr) : TermElabM Expr := do
  let none' ← noVars
  let last ← IO.mkRef 0
  let h ← withProgram q fun n s whole t => do
    let (h, k) ← REP76.prove ⟨n, s⟩ 1000 t r none' 0
    last.set k
    mkExpectedTypeHint h (← mkAppM ``REP76.Sim #[n, s, whole, r, none', mkNatLit 0, mkNatLit k])
  mkAppOptM ``leaf_of #[← programFun q, r, mkNatLit (← last.get), h]

/-- The proof along the rules for the query `q` with the text `p`. `defs n s` is what the calls give. -/
def proveCaller (q : Name) (p : Expr) (defs : Expr → Expr → MetaM Expr) (proofs : Array Expr) :
    TermElabM (Expr × Nat) := do
  let none' ← noVars
  let last ← IO.mkRef 0
  let h ← withProgram q fun n s whole t => do
    let D ← defs n s
    let (h, k) ← prove ⟨n, s, D, proofs⟩ 1000 t p none' 0
    last.set k
    mkExpectedTypeHint h (← mkAppM ``Sim #[D, n, s, whole, p, none', mkNatLit 0, mkNatLit k])
  return (h, ← last.get)

/-- The query's name before the skeletons' prefix. -/
def userName (c : Name) : MetaM Name := return Cleap.Meta.publicName (← getEnv) c

/-- Reads a query with one layer: the texts of the definitions, the reader's term, and the definitions. -/
def readCaller (q : Name) : MetaM (Expr × Array Name) := do
  let v ← skeletonOf q
  let cs ← calleesOf v
  if cs.isEmpty then throwError "`{q}` makes no calls: use `agreement%` of step REP76"
  let users ← cs.mapM fun c => userName c
  for u in users do
    unless (← calleesOf (← skeletonOf u)).isEmpty do
      throwError "a second layer: `{u}` has calls itself. Use `layers%` and `stands%`"
  let e ← readOpen v cs
  let defs ← mkListLit (← mkAppM ``Raw #[mkNatLit 0]) (← users.mapM leafText).toList
  some! q (← mkAppM ``bodyOf #[← withLocalDeclD `f (← mkAppM ``Fin #[← mkAppM ``List.length #[defs]]) fun f => do
    mkLambdaFVars #[f] (← mkAppM ``Raw.labels #[← mkAppM ``List.get #[defs, f]]), e, mkNatLit 0])
  return (← mkAppM ``callerOf #[defs, e], users)

/-- **`caller% q`**: the text of the query `q` with its calls, for one layer. -/
elab "caller% " id:ident : term => do return (← readCaller (← queryName id)).1

/-- **`called% q`**: the generated program of `q` calls as its text says. **`called% q for c`**: as the text `c` says,
which has to have the same definitions. -/
syntax (name := calledStx) "called% " ident (" for " term)? : term

@[term_elab calledStx] def elabCalled : TermElab := fun stx _ => do
  let q ← queryName ⟨stx[1]⟩
  let (own, users) ← readCaller q
  let c ← if stx[2].getNumArgs == 2 then
      let c ← elabTermEnsuringType stx[2][1] (Lean.mkConst ``Caller)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars c
    else pure own
  let raw ← mkAppM ``Caller.raw #[c]
  let p ← mkAppM ``Caller.body #[c]
  -- What a definition gives at a place, in the words of `called`.
  let proofs ← users.mapM fun u => do
    let r ← leafText u
    withProgram u fun n s whole t => do
      let (h, k) ← REP76.prove ⟨n, s⟩ 1000 t r (← noVars) 0
      let h ← mkExpectedTypeHint h (← mkAppM ``REP76.Sim #[n, s, whole, r, ← noVars, mkNatLit 0, mkNatLit k])
      mkEqSymm (← mkAppM ``congrArg #[← mkAppOptM ``Prod.fst #[Lean.mkConst ``KicsLean.Bool.L, Lean.mkConst ``Nat], h])
  let (h, k) ← proveCaller q p (fun n s => mkAppM ``called #[raw, n, s]) proofs
  instantiateMVars (← mkAppOptM ``called_of #[← programFun q, none, raw, p, mkNatLit k, h])

/-- The laid text of a query, whatever its layers, and the proof that the program stands for it. -/
def readLayers : Nat → Name → TermElabM (Expr × Expr)
  | 0, q => throwError "too many layers: `{q}`"
  | fuel + 1, q => do
    let v ← skeletonOf q
    let cs ← calleesOf v
    if cs.isEmpty then
      let r ← leafText q
      return (← mkAppM ``Laid.leaf #[r], ← proveLeaf q r)
    let parts ← cs.mapM fun c => do readLayers fuel (← userName c)
    let e ← readOpen v cs
    let defs ← mkListLit (Lean.mkConst ``Laid) (parts.map (·.1)).toList
    let get ← mkAppM ``List.get #[defs]
    let o ← mkAppM ``bodyOf #[← withLocalDeclD `f (← mkAppM ``Fin #[← mkAppM ``List.length #[defs]]) fun f => do
      mkLambdaFVars #[f] (← mkAppM ``Raw.labels #[← mkAppM ``Laid.text #[mkApp get f]]), e, mkNatLit 0]
    some! q o
    let p ← mkAppM ``bodyFrom #[o]
    let (h, k) ← proveCaller q p (fun n s => mkAppM ``calls #[get, n, s]) (parts.map (·.2))
    return (← mkAppM ``laidOf #[defs, e],
      ← mkAppOptM ``stands_of #[← programFun q, none, get, p, mkNatLit k, h])

/-- **`layers% q`**: the text of `q` with all calls written out, and the place of each number. -/
elab "layers% " id:ident : term => do instantiateMVars (← readLayers 100 (← queryName id)).1

/-- **`stands% q`**: the generated program of `q` stands for `layers% q`. -/
elab "stands% " id:ident : term => do instantiateMVars (← readLayers 100 (← queryName id)).2

end Cleap.REP125
