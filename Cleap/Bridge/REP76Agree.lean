import Cleap.Bridge.REP76Text
import Cleap.Bridge.Extract

/-!
# Cleap.Bridge.REP76Agree: the proof that a generated query agrees with its source, made by a program (step REP76, an experiment)

doc/TASK-LEAN-AFTER-867.md, "REP76"; `Cleap/Bridge/REP76Text.lean`; doc/reports/REPORT-REP76.md.

* `Sim n s t r env k k'`: the generated term `t` is the translation of the text `r`, which numbers its draws from `k` up to `k'`.
  There is one rule for each construct of the language. A `let` has a rule under a binder (`Sim.bind`), so a shared expression is
  proved once, whatever its uses.
* `isTest`: one induction for every match on a bit that the generator makes (from step REP31, whose copy is among the tests).
* **`agreement% q`** applies the rules along the text and the generated term, and proves `Follows q.L (ofTm (source% q))`.
  For a query with one bit from outside: `∀ b, Follows (fun n s => q.L n s (public b)) (at1 b (ofTm (source% q)))`.
  **`agreement% q for o`** tries another text `o` of type `Option (Raw 0)`, for a query without inputs.

The elaborator isn't trusted. The kernel checks its proof against the statement, and where the two differ it says at which
construct. **No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP76

open KicsLean Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP67

/-- The library's reference bits, and those of the generated programs. -/
abbrev Ref := KicsLean.Bool.L
abbrev Own := _root_.Bool.L

/-! ## The generated operations -/

/-- `&>` at the generated type is that of the reference. -/
theorem ensure_ref (t : Own) (n : Nat) (b : Ref) : (ensure.L n b t).toRef = ensure.L n b t.toRef := by
  have body : ∀ (k : Ref → Own) (k' : Ref → Ref), (∀ b, (k b).toRef = k' b) →
      ∀ b, (ensure.G t k b).toRef = ensure.G t.toRef k' b := by
    intro k k' h b
    induction b with
    | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
    | hole i => exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun
      | 0 => h _
      | 1 => h _
      | _ + 2 => rfl)
    | guard g c b ih => exact congrArg (KicsLean.Bool.L.guard g c) ih
    | _ => rfl
  induction n generalizing b with
  | zero => exact body _ _ (fun _ => rfl) b
  | succ n ih => exact body _ _ ih b

/-- The type of a match that the generator makes: fuel, the branches for `false` and `true`, and the bit. -/
abbrev Match := Nat → (Unit → Own) → (Unit → Own) → Own → Own

/-- Such a match is the match of the translation. -/
def IsTest (M : Match) : Prop := ∀ n f t b, (M n f t b).toRef = test (t ()).toRef (f ()).toRef n b.toRef

/-- One induction for all of them. `G` is the generator's body, and each premise is one of its equations. -/
theorem isTest {M : Match}
    (G : (Own → Own) → Match)
    (h₀ : ∀ f t b, M 0 f t b = G cutK 0 f t b := by intros; rfl)
    (h₁ : ∀ n f t b, M (n + 1) f t b = G (M n f t) (n + 1) f t b := by intros; rfl)
    (hf : ∀ k n f t, G k n f t .false = f () := by intros; rfl) (ht : ∀ k n f t, G k n f t .true = t () := by intros; rfl)
    (hc : ∀ k n f t i ars alts, G k n f t (.choice i ars alts) = .choice i ars fun q => G k n f t (alts q) := by intros; rfl)
    (hx : ∀ k n f t, G k n f t .fail = .fail := by intros; rfl)
    (hh : ∀ k n f t i, G k n f t (.hole i) = choice2 i (fun _ => k .false) (fun _ => k .true) := by intros; rfl)
    (hg : ∀ k n f t g c b, G k n f t (.guard g c b) = .guard g c (G k n f t b) := by intros; rfl)
    (hz : ∀ k n f t, G k n f t .cut = .cut := by intros; rfl) : IsTest M := by
  have body : ∀ n f t (k : Own → Own) (k' : Ref → Ref), (∀ b, (k b).toRef = k' b.toRef) →
      ∀ b, (G k n f t b).toRef = test.G (t ()).toRef (f ()).toRef k' b.toRef := by
    intro n f t k k' h b
    induction b with
    | false => rw [hf]; rfl
    | true => rw [ht]; rfl
    | choice i ars alts ih => rw [hc]; exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
    | fail => rw [hx]; rfl
    | hole i =>
      rw [hh]
      exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun
        | 0 => h _
        | 1 => h _
        | _ + 2 => rfl)
    | guard g c b ih => rw [hg]; exact congrArg (KicsLean.Bool.L.guard g c) ih
    | cut => rw [hz]; rfl
  intro n f t b
  induction n generalizing b with
  | zero => rw [h₀]; exact body _ _ _ _ _ (fun _ => rfl) b
  | succ n ih => rw [h₁]; exact body _ _ _ _ _ ih b

/-! ## The rules -/

/-- **The generated term `t` is the translation of `r`**, with the numbers from `k` up to `k'`. -/
def Sim (n : Nat) (s : Supply) (t : Own) {Γ : Nat} (r : Raw Γ) (env : Fin Γ → Ref) (k k' : Nat) : Prop :=
  r.trans (.at s) n env k = (t.toRef, k')

/-- A bit from outside, as a generated program takes it. -/
def «public» (b : Bool) : Own := _root_.Bool.L.ofRef (.ofBool b)

namespace Sim

variable {n : Nat} {s : Supply} {Γ : Nat} {env : Fin Γ → Ref} {k k₁ k₂ k₃ : Nat}

theorem false : Sim n s .false (.lit false) env k k := rfl
theorem true : Sim n s .true (.lit true) env k k := rfl
theorem «public» (b : Bool) : Sim n s («public» b) (.lit b) env k k := by cases b <;> rfl
theorem var (x : Fin Γ) (t : Own) (h : env x = t.toRef) : Sim n s t (.var x) env k k := congrArg (·, k) h
theorem free (k : Nat) : Sim n s (NonDet.hole (Supply.idAt k s)) .free env k (k + 1) := rfl

theorem or (k : Nat) {a b : Own} {ra rb : Raw Γ} (ha : Sim n s a ra env (k + 1) (k + 1))
    (hb : Sim n s b rb env (k + 1) (k + 1)) :
    Sim n s (choice2 (Supply.idAt k s) (fun _ => a) fun _ => b) (.or ra rb) env k (k + 1) := by
  unfold Sim at *
  simp only [Raw.trans, ha, hb]
  refine Prod.ext (congrArg (KicsLean.Bool.L.choice _ [0, 0]) (funext fun
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl)) rfl

/-- **A shared expression** is proved once. The body is proved for any value in its place. -/
theorem bind {e : Own} {body : Own → Own} {re : Raw Γ} {rb : Raw (Γ + 1)} (he : Sim n s e re env k k₁)
    (hb : ∀ x : Own, Sim n s (body x) rb (push x.toRef env) k₁ k₂) : Sim n s (body e) (.bind re rb) env k k₂ := by
  unfold Sim at *
  simp only [Raw.trans, he]; exact hb e

theorem test {M : Match} (hM : IsTest M) {e : Own} {t f : Unit → Own} {re rt rf : Raw Γ}
    (he : Sim n s e re env k k₁) (ht : Sim n s (t ()) rt env k₁ k₂) (hf : Sim n s (f ()) rf env k₂ k₃) :
    Sim n s (M n f t e) (.test re rt rf) env k k₃ := by
  unfold Sim at *
  simp only [Raw.trans, he, ht, hf, hM n f t e]

theorem eq (k : Nat) {a b : Own} {ra rb : Raw Γ} (ha : Sim n s a ra env (k + 1) (k + 1))
    (hb : Sim n s b rb env (k + 1) (k + 1)) :
    Sim n s (_root_.Bool.L.ofRef (unify (Supply.site k s) a b)) (.eq ra rb) env k (k + 1) := by
  unfold Sim at *
  simp only [Raw.trans, ha, hb, _root_.Bool.L.toRef_ofRef]; rfl

theorem post {a b : Own} {ra rb : Raw Γ} (ha : Sim n s a ra env k k₁) (hb : Sim n s b rb env k₁ k₂) :
    Sim n s (ensure.L n a.toRef b) (.post ra rb) env k k₂ := by
  unfold Sim at *
  simp only [Raw.trans, ha, hb, ensure_ref]

end Sim

/-- A proof along the rules is a proof of agreement. -/
theorem Follows.of_sim {q : Program Own} {o : Option (Raw 0)} {r : Raw 0} (ho : o = some r) {k : Nat}
    (h : ∀ (n : Nat) (s : Supply), Sim n s (q n s) r.given nobody 0 k) : Follows q o :=
  ⟨r, ho, fun n s => (congrArg Prod.fst (h n s)).symm⟩

/-! ## The program that applies the rules -/

open Lean Meta Elab Term

/-- What stays the same along the term: the fuel, the place, and the proofs about the matches of this query. -/
structure Site where
  fuel : Expr
  supply : Expr

/-- `IsTest M` for a match `q.Mi.L` of the generator, from its body `q.Mi.G`. -/
def matchProof (M : Expr) : TermElabM Expr := do
  let some c := M.constName? | throwError "agreement%: a match that isn't a constant:{indentExpr M}"
  let G := mkIdent (c.getPrefix ++ `G)
  let ty ← mkAppM ``IsTest #[M]
  elabTermEnsuringType (← `(isTest $G)) ty

def differ {α : Type} (what : String) (t r : Expr) : MetaM α :=
  throwError "agreement%: the text has {what} here:{indentExpr r}\nand the generated program has{indentExpr t}"

/-- **The proof of `Sim n s t r env k k'`** by recursion on the text `r`, with `k'`. Rules are chosen by the constructor of `r`.
The lets that only the generator has are opened, and a `let` of the text has to be a `let` of the program. -/
def prove (σ : Site) : Nat → Expr → Expr → Expr → Nat → TermElabM (Expr × Nat)
  | 0, _, _, _, _ => throwError "agreement%: the text is too deep"
  | fuel + 1, t, r, env, k => do
    let r ← whnf r
    let t := t.headBeta
    let (rule, args) := r.getAppFnArgs
    let N := mkNatLit
    let fits (what : String) (goal : Expr) (proof : Expr) : TermElabM Expr := do
      unless ← isDefEq (← inferType proof) goal do differ what t r
      return proof
    let sim (t r env : Expr) (k k' : Nat) := mkAppM ``Sim #[σ.fuel, σ.supply, t, r, env, N k, N k']
    let common := #[some σ.fuel, some σ.supply]
    if rule == ``Raw.bind then
      let .letE x ty e body _ := t | differ "a `let`" t r
      let (he, k₁) ← prove σ fuel e args[1]! env k
      let (hb, k₂) ← withLocalDeclD x ty fun v => do
        let env' ← mkAppM ``push #[← mkAppM ``_root_.Bool.L.toRef #[v], env]
        let (h, k₂) ← prove σ fuel (body.instantiate1 v) args[2]! env' k₁
        -- Stated with the text's own part, so that the kernel sees one term.
        let h ← mkExpectedTypeHint h (← sim (body.instantiate1 v) args[2]! env' k₁ k₂)
        return (← mkLambdaFVars #[v] h, k₂)
      let he ← mkExpectedTypeHint he (← sim e args[1]! env k k₁)
      return (← mkAppOptM ``Sim.bind (common ++ #[none, none, none, none, none, some e, some (.lam x ty body .default),
        none, none, some he, some hb]), k₂)
    -- The generator names the bit of some matches first.
    if let .letE _ _ e body _ := t then return ← prove σ fuel (body.instantiate1 e) r env k
    if rule == ``Raw.lit then
      let goal ← sim t r env k k
      for c in [``Sim.false, ``Sim.true] do
        let p ← mkAppOptM c (common ++ #[none, some env, some (N k)])
        if ← isDefEq (← inferType p) goal then return (p, k)
      let p ← mkAppOptM ``Sim.public (common ++ #[none, some env, some (N k), some args[1]!])
      return (← fits "a value" goal p, k)
    if rule == ``Raw.var then
      let h ← mkEqRefl (← mkAppM ``_root_.Bool.L.toRef #[t])
      let want ← mkEq (mkApp env args[1]!) (← mkAppM ``_root_.Bool.L.toRef #[t])
      unless ← isDefEq (← inferType h) want do differ "a variable" t r
      return (← mkAppOptM ``Sim.var (common ++ #[none, some env, some (N k), some args[1]!, some t, some h]), k)
    if rule == ``Raw.free then
      let p ← mkAppOptM ``Sim.free (common ++ #[none, some env, some (N k)])
      return (← fits s!"an unknown with the number {k}" (← sim t r env k (k + 1)) p, k + 1)
    let (g, xs) := t.getAppFnArgs
    if rule == ``Raw.or then
      unless g == ``Cleap.choice2 && xs.size == 5 do differ "`<|>`" t r
      let a := (mkApp xs[3]! (Lean.mkConst ``Unit.unit)).headBeta
      let b := (mkApp xs[4]! (Lean.mkConst ``Unit.unit)).headBeta
      let (ha, _) ← prove σ fuel a args[1]! env (k + 1)
      let (hb, _) ← prove σ fuel b args[2]! env (k + 1)
      let p ← mkAppOptM ``Sim.or (common ++ #[none, none, some (N k), some a, some b, some args[1]!, some args[2]!,
        some ha, some hb])
      return (← fits s!"`<|>` with the number {k}" (← sim t r env k (k + 1)) p, k + 1)
    if rule == ``Raw.test then
      unless xs.size == 4 && (g.getString! == "L") && !(g == ``ensure.L) do differ "a match" t r
      let hM ← matchProof t.getAppFn
      let one (f : Expr) := (mkApp f (Lean.mkConst ``Unit.unit)).headBeta
      let (he, k₁) ← prove σ fuel xs[3]! args[1]! env k
      let (ht, k₂) ← prove σ fuel (one xs[2]!) args[2]! env k₁
      let (hf, k₃) ← prove σ fuel (one xs[1]!) args[3]! env k₂
      let p ← mkAppOptM ``Sim.test (common ++ #[none, some env, some (N k), some (N k₁), some (N k₂), some (N k₃),
        some t.getAppFn, some hM, some xs[3]!, some xs[2]!, some xs[1]!, some args[1]!, some args[2]!, some args[3]!,
        some he, some ht, some hf])
      return (← fits "a match" (← sim t r env k k₃) p, k₃)
    if rule == ``Raw.eq then
      unless g == ``_root_.Bool.L.ofRef && xs.size == 1 do differ "`=:=`" t r
      let (u, ys) := xs[0]!.getAppFnArgs
      unless u == ``unify && ys.size == 5 do differ "`=:=`" t r
      let (ha, _) ← prove σ fuel ys[3]! args[1]! env (k + 1)
      let (hb, _) ← prove σ fuel ys[4]! args[2]! env (k + 1)
      let p ← mkAppOptM ``Sim.eq (common ++ #[none, none, some (N k), some ys[3]!, some ys[4]!, some args[1]!, some args[2]!,
        some ha, some hb])
      return (← fits s!"`=:=` with the number {k}" (← sim t r env k (k + 1)) p, k + 1)
    if rule == ``Raw.post then
      unless g == ``ensure.L do differ "`&>`" t r
      let some (_, #[c]) := (some xs.back! >>= fun _ => some (xs[xs.size - 2]!.getAppFnArgs)) | differ "`&>`" t r
      let (ha, k₁) ← prove σ fuel c args[1]! env k
      let (hb, k₂) ← prove σ fuel xs.back! args[2]! env k₁
      let p ← mkAppOptM ``Sim.post (common ++ #[none, some env, some (N k), some (N k₁), some (N k₂), some c, some xs.back!,
        some args[1]!, some args[2]!, some ha, some hb])
      return (← fits "`&>`" (← sim t r env k k₂) p, k₂)
    throwError "agreement%: no rule for the text{indentExpr r}"

/-- The proof of `Follows q o` for a program `q : fun n s => …`. With an input, `q` takes a further bit and `input` is that bit:
the text binds it first, so the program is read as `let x := input; q n s x`. -/
def proveFollows (q o : Expr) (input : Option Expr := none) : TermElabM Expr := do
  let v ← whnf o
  let (c, args) := v.getAppFnArgs
  unless c == ``Option.some do throwError "agreement%: the text is outside the fragment:{indentExpr o}"
  let r := args[1]!
  let given ← mkAppM ``Raw.given #[r]
  let nat := Lean.mkConst ``Nat
  let supply := Lean.mkConst ``Supply
  let none' ← elabTermEnsuringType (← `(nobody)) (← mkArrow (← mkAppM ``Fin #[mkNatLit 0]) (Lean.mkConst ``KicsLean.Bool.L))
  withLocalDeclD `n nat fun n => withLocalDeclD `s supply fun s => do
    let own := Lean.mkConst ``_root_.Bool.L
    let opened (e : Expr) : MetaM Expr := do
      let some t ← delta? e | throwError "agreement%: no program{indentExpr q}"
      return t.headBeta
    let t ← match input with
      | none => opened (mkAppN q #[n, s])
      | some b => withLocalDeclD `x own fun x => do
        return .letE `x own b ((← opened (mkAppN q #[n, s, x])).abstract #[x]) false
    let (h, k) ← prove ⟨n, s⟩ 1000 t given none' 0
    let whole := mkAppN q (#[n, s] ++ input.toArray)
    let h ← mkExpectedTypeHint h (← mkAppM ``Sim #[n, s, whole, given, none', mkNatLit 0, mkNatLit k])
    let h ← mkLambdaFVars #[n, s] h
    let q ← mkLambdaFVars #[n, s] whole
    let ho ← mkExpectedTypeHint (← mkEqRefl o) (← mkEq o (← mkAppOptM ``Option.some #[none, r]))
    let p ← mkAppOptM ``Follows.of_sim #[q, o, r, ho, mkNatLit k, h]
    instantiateMVars p

/-- **`agreement% q`**: the generated program of `q` follows its own source. **`agreement% q for o`**: it follows the text `o`. -/
syntax (name := agreementStx) "agreement% " ident (" for " term)? : term

@[term_elab agreementStx] def elabAgreement : TermElab := fun stx _ => do
  let id : Ident := ⟨stx[1]⟩
  let L := mkIdentFrom id (id.getId ++ `L)
  let q ← elabTermAndSynthesize L none
  let raw ← mkAppM ``Raw #[mkNatLit 0]
  if stx[2].getNumArgs == 2 then
    let o ← elabTermEnsuringType stx[2][1] (← mkAppM ``Option #[raw])
    synthesizeSyntheticMVarsNoPostponing
    return ← proveFollows q (← instantiateMVars o)
  let p ← elabTermAndSynthesize (← `(ofTm (source% $id))) none
  let ty ← whnf (← inferType q)
  let arity ← forallTelescope ty fun xs _ => pure xs.size
  match arity with
  | 2 => proveFollows q p
  | 3 => withLocalDeclD `b (Lean.mkConst ``Bool) fun b => do
    mkLambdaFVars #[b] (← proveFollows q (← mkAppM ``at1 #[b, p]) (some (← mkAppM ``«public» #[b])))
  | _ => throwError "agreement%: `{id.getId}` has more than one input"

end Cleap.REP76
