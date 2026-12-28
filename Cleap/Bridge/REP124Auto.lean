import Cleap.Bridge.REP115Rules

/-!
# Cleap.Bridge.REP124Auto: the agreement in the generator's order, found by a program (step REP124, an experiment)

doc/TASK-LEAN-AFTER-1147.md, "REP124"; doc/reports/REPORT-REP124.md. Step REP115 has the rules for a query that draws in a branch,
applied by hand. **`late_agreement% q`** applies them. It proves `LateFollows q.L (textOf (source% q))`: the generated program of
`q` is the translation of its own text, with the generator's labels. `late_agreement% q for o` takes the text `o`.

* `proveLate` goes through the text and the program together. The construct of the text picks the rule, so nothing is searched. It
  hands on the next free label: through the operands before the operator, and through the branch for `false` before the other one.
* **It is not trusted.** What it returns is a term that the kernel checks. It can only fail to find a proof, and then it says
  where the two differ. A construct without a rule has a message of its own.
* `LateSim.share`: a shared expression is proved once, and the rest for any value in its place.

`agreement%` of step REP76 is unchanged. **No command, rule or table reads this module.**
-/

namespace Cleap.REP124

open KicsLean Cleap.REP31 Cleap.REP35 Cleap.REP76
open Cleap.REP101 (LateFollows textOf)
open Cleap.REP115 (LateSim follows_of_sim)

/-- **A shared expression** is proved once. The body is proved for any value in its place. -/
theorem share {n : Nat} {s : Supply} {Γ : Nat} {env : Fin Γ → Ref} {k k₁ k₂ : Nat} {e : Own} {body : Own → Own} {re : Raw Γ}
    {rb : Raw (Γ + 1)} (he : LateSim n s e re env k k₁) (hb : ∀ x : Own, LateSim n s (body x) rb (push x.toRef env) k₁ k₂) :
    LateSim n s (body e) (.bind re rb) env k k₂ := .bind he (hb e)

/-- A value of the text, or a bit from outside. -/
theorem value {n : Nat} {s : Supply} {Γ : Nat} {env : Fin Γ → Ref} {k : Nat} (b : Bool) :
    LateSim n s («public» b) (.lit b) env k k := by cases b <;> rfl

open Lean Meta Elab Term

/-- Why there is no proof. -/
def refuse {α : Type} (what : MessageData) : MetaM α := throwError "late_agreement%: {what}"

/-- The text and the program differ. -/
def differ {α : Type} (what : String) (t r : Expr) : MetaM α :=
  refuse m!"the text has {what} here:{indentExpr r}\nand the generated program has{indentExpr t}"

/-- **The proof of `LateSim n s t r env k k'`** by recursion on the text `r`, with `k'`. -/
def proveLate (σ : REP76.Site) : Nat → Expr → Expr → Expr → Nat → TermElabM (Expr × Nat)
  | 0, _, _, _, _ => refuse "the text is too deep"
  | fuel + 1, t, r, env, k => do
    let r ← whnf r
    let t := t.headBeta
    let (rule, args) := r.getAppFnArgs
    let N := mkNatLit
    let sim (t r env : Expr) (k k' : Nat) := mkAppM ``LateSim #[σ.fuel, σ.supply, t, r, env, N k, N k']
    let fits (what : String) (k' : Nat) (proof : Expr) : TermElabM (Expr × Nat) := do
      let goal ← sim t r env k k'
      unless ← isDefEq (← inferType proof) goal do differ what t r
      return (← mkExpectedTypeHint proof goal, k')
    if rule == ``Raw.bind then
      let .letE x ty e body _ := t | differ "a `let`" t r
      let (he, k₁) ← proveLate σ fuel e args[1]! env k
      let (hb, k₂) ← withLocalDeclD x ty fun v => do
        let env' ← mkAppM ``push #[← mkAppM ``_root_.Bool.L.toRef #[v], env]
        let (h, k₂) ← proveLate σ fuel (body.instantiate1 v) args[2]! env' k₁
        return (← mkLambdaFVars #[v] h, k₂)
      let p ← mkAppOptM ``share #[none, none, none, none, none, none, none, some e, some (.lam x ty body .default), none, none,
        some he, some hb]
      return (← mkExpectedTypeHint p (← sim t r env k k₂), k₂)
    -- The generator names the bit of some matches first.
    if let .letE _ _ e body _ := t then return ← proveLate σ fuel (body.instantiate1 e) r env k
    let (g, xs) := t.getAppFnArgs
    let one (f : Expr) := (mkApp f (Lean.mkConst ``Unit.unit)).headBeta
    let known := #[some σ.fuel, some σ.supply]
    match rule with
    | ``Raw.lit =>
      fits "a value" k (← mkAppOptM ``value (known ++ #[none, some env, some (N k), some args[1]!]))
    | ``Raw.var =>
      let bit ← mkAppM ``_root_.Bool.L.toRef #[t]
      unless ← isDefEq (mkApp env args[1]!) bit do differ "a variable" t r
      fits "a variable" k (← mkAppOptM ``LateSim.var (known ++ #[none, some env, some (N k), some args[1]!, some t,
        some (← mkEqRefl bit)]))
    | ``Raw.free =>
      fits s!"an unknown with the label {k}" (k + 1) (← mkAppOptM ``LateSim.free (known ++ #[none, some env, some (N k)]))
    | ``Raw.or =>
      unless g == ``Cleap.choice2 && xs.size == 5 do differ "`<|>`" t r
      let (ha, k₁) ← proveLate σ fuel (one xs[3]!) args[1]! env k
      let (hb, k₂) ← proveLate σ fuel (one xs[4]!) args[2]! env k₁
      fits s!"`<|>` with the label {k₂}" (k₂ + 1) (← mkAppM ``LateSim.or #[ha, hb])
    | ``Raw.test =>
      unless xs.size == 4 && g matches .str _ "L" && g != ``ensure.L do differ "a match" t r
      let hM ← matchProof t.getAppFn
      let (he, k₁) ← proveLate σ fuel xs[3]! args[1]! env k
      let (hf, k₂) ← proveLate σ fuel (one xs[1]!) args[3]! env k₁
      let (ht, k₃) ← proveLate σ fuel (one xs[2]!) args[2]! env k₂
      fits "a match" k₃ (← mkAppOptM ``LateSim.test (known ++ #[none, some env, some (N k), some (N k₁), some (N k₂), some (N k₃),
        some t.getAppFn, some hM, some xs[3]!, some xs[2]!, some xs[1]!, some args[1]!, some args[2]!, some args[3]!, some he,
        some hf, some ht]))
    | ``Raw.eq =>
      unless g == ``_root_.Bool.L.ofRef && xs.size == 1 do differ "`=:=`" t r
      let (u, ys) := xs[0]!.getAppFnArgs
      unless u == ``unify && ys.size == 5 do differ "`=:=`" t r
      let (ha, k₁) ← proveLate σ fuel ys[3]! args[1]! env k
      let (hb, k₂) ← proveLate σ fuel ys[4]! args[2]! env k₁
      fits s!"`=:=` with the label {k₂}" (k₂ + 1) (← mkAppM ``LateSim.eq #[ha, hb])
    | ``Raw.post =>
      unless g == ``ensure.L && xs.size ≥ 2 do differ "`&>`" t r
      let (_, #[c]) := xs[xs.size - 2]!.getAppFnArgs | differ "`&>`" t r
      let (ha, k₁) ← proveLate σ fuel c args[1]! env k
      let (hb, k₂) ← proveLate σ fuel xs.back! args[2]! env k₁
      fits "`&>`" k₂ (← mkAppM ``LateSim.post #[ha, hb])
    | _ => refuse m!"there is no rule for the text{indentExpr r}"

/-- The proof of `LateFollows q o` for a program `q : fun n s => …`. An input is read as in step REP76. -/
def proveFollows (q o : Expr) (input : Option Expr := none) : TermElabM Expr := do
  let (c, args) := (← whnf o).getAppFnArgs
  unless c == ``Option.some do refuse m!"the query has no text in the fragment:{indentExpr o}"
  let r := args[1]!
  let given ← mkAppM ``Raw.given #[r]
  let none' ← elabTermEnsuringType (← `(nobody)) (← mkArrow (← mkAppM ``Fin #[mkNatLit 0]) (Lean.mkConst ``KicsLean.Bool.L))
  withLocalDeclD `n (Lean.mkConst ``Nat) fun n => withLocalDeclD `s (Lean.mkConst ``Supply) fun s => do
    let own := Lean.mkConst ``_root_.Bool.L
    let whole := mkAppN q (#[n, s] ++ input.toArray)
    let opened (e : Expr) : MetaM Expr := do
      let some t ← delta? e | refuse m!"no program{indentExpr q}"
      return t.headBeta
    let t ← match input with
      | none => opened whole
      | some b => withLocalDeclD `x own fun x => do
        return .letE `x own b ((← opened (mkAppN q #[n, s, x])).abstract #[x]) false
    let (h, k) ← proveLate ⟨n, s⟩ 1000 t given none' 0
    let h ← mkExpectedTypeHint h (← mkAppM ``LateSim #[n, s, whole, given, none', mkNatLit 0, mkNatLit k])
    let h ← mkLambdaFVars #[n, s] h
    let q ← mkLambdaFVars #[n, s] whole
    let ho ← mkExpectedTypeHint (← mkEqRefl o) (← mkEq o (← mkAppOptM ``Option.some #[none, r]))
    instantiateMVars (← mkAppOptM ``follows_of_sim #[q, o, r, ho, mkNatLit k, h])

/-- **`late_agreement% q`**: the generated program of `q` follows its own text, with the generator's labels.
**`late_agreement% q for o`**: it follows the text `o`. -/
syntax (name := lateStx) "late_agreement% " ident (" for " term)? : term

@[term_elab lateStx] def elabLate : TermElab := fun stx _ => do
  let id : Ident := ⟨stx[1]⟩
  let q ← elabTermAndSynthesize (mkIdentFrom id (id.getId ++ `L)) none
  let arity ← forallTelescope (← whnf (← inferType q)) fun xs ty => do
    unless ← isDefEq ty (Lean.mkConst ``_root_.Bool.L) do refuse m!"the result isn't a bit:{indentExpr ty}"
    return xs.size
  if stx[2].getNumArgs == 2 then
    let o ← elabTermEnsuringType stx[2][1] (← mkAppM ``Option #[← mkAppM ``Raw #[mkNatLit 0]])
    synthesizeSyntheticMVarsNoPostponing
    unless arity == 2 do refuse m!"`{id.getId}` has an input, so a text can't be given"
    return ← proveFollows q (← instantiateMVars o)
  let p ← elabTermAndSynthesize (← `(textOf (source% $id))) none
  match arity with
  | 2 => proveFollows q p
  | 3 => withLocalDeclD `b (Lean.mkConst ``Bool) fun b => do
    mkLambdaFVars #[b] (← proveFollows q (← mkAppM ``at1 #[b, p]) (some (← mkAppM ``«public» #[b])))
  | _ => refuse m!"`{id.getId}` has more than one input"

end Cleap.REP124
