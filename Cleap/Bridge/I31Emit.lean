import Cleap.Bridge.I26Emit
import Cleap.Bridge.I31Walk

/-!
# Cleap.Bridge.I31Emit: the proof of `Cleap.Bridge.I31Walk`, written for a generated function (step I31)

doc/TASK-LEAN-PARALLEL-501.md, I31; results in doc/reports/REPORT-I31.md. **No generator uses this module.** It follows the compiled
match of `q.ctxR` and writes one step of the proof for each test. The kernel compares the result with the function itself, so nothing here is
trusted. Only contexts without calls are covered.

`decideFlat` keeps five answers apart. Two are proofs: flat, and not flat. The other three say that there is no proof: a form that this
module can't read, a refusal by the kernel, and work that was stopped by a limit.
-/

open Lean Meta Elab Command
open KicsLean (Site FlatCtx)
open Cleap.Bridge.I26Emit
open Cleap.Bridge.I31Walk

namespace Cleap.Bridge.I31Emit

/-! ## Writing the proof -/

private def path : Expr := mkApp (mkConst ``List [0]) (mkConst ``Nat)
private def flat (r : Expr) : Expr := mkApp (mkConst ``Flat) r

/-- The proof that a site's value is flat, for the path that ends there and for one that goes on: the kernel evaluates both. -/
private def leafProof (g : Expr) : Expr :=
  mkApp3 (mkConst ``walk_rest) g holds (.lam `x (mkConst ``Nat) (.lam `r path holds .default) .default)

/-- The values met on the way, each as a function of the rest of the path. Sites with the same value share one proof. -/
abbrev Leaves := Array Expr

/-- The proof for the chain `e`, for the rest `r` of the path. The leaves are found first, and the answer is a function of their number,
since their proofs are bound outside the chain (`depth` tests further out). -/
def walkChain (r : Expr) (e : Expr) (depth : Nat) : StateT Leaves MetaM (Nat → Expr) := do
  match e with
  | .app (.app (.app (.app (.app (.const ``dite _) _) c) d) yes) (.lam name no rest info) =>
    let some (_, m, k) := c.eq? | throwError "a test that is no equation: {c}"
    let (``Eq.ndrec_symm, #[_, _, _, value, _]) := yes.getAppFnArgs | throwError "a site of another form: {yes}"
    if rest.hasLooseBVars then throwError "the chain depends on the outcome of a test"
    let g ← mkLambdaFVars #[r] (← Core.betaReduce value)
    let leaf ← match (← get).findIdx? (· == g) with
      | some i => pure i
      | none => modifyGet fun leaves => (leaves.size, leaves.push g)
    let tail ← walkChain r rest (depth + 1)
    return fun leaves =>
      let site := mkAppN (mkConst ``walk_site) #[m, k, value, mkApp (.bvar (depth + leaves - 1 - leaf)) r]
      mkAppN (mkConst ``walk_test) #[c, d, yes, .lam name no rest info, site, .lam name no (tail leaves) info]
  | .app (.const ``dite _) _ => throwError "a test of another form: {e}"
  -- The default.
  | _ => return fun _ => holds

/-- **The proof of `FlatCtx (fun p => f p.reverse)`**, by one walk along the compiled match of `f`. -/
def proofByWalk (f : Name) : MetaM Expr := do
  let cons ← withLocalDeclD `m (mkConst ``Nat) fun m => withLocalDeclD `r path fun r => do
    let call := mkApp (mkConst f) (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) m r)
    let some body ← withTransparency .all (delta? call) | throwError "`{f}` has no body to read"
    let body ← whnfCore body.headBeta
    -- The match on the number is stuck, since the number is unknown. What it is compiled to is the chain. Without a site there is none.
    let chain ← if ← isMatcherApp body then withTransparency .all (delta? body) else pure body
    let some chain := chain | throwError "`{f}`: the match has no body"
    let (proof, leaves) ← (walkChain r chain.headBeta 0).run #[]
    let mut proof := proof leaves.size
    for g in leaves.reverse do
      proof := .lam `leaf (.forallE `r path (flat (g.beta #[.bvar 0])) .default) proof .default
    mkLambdaFVars #[m, r] (mkAppN proof (leaves.map leafProof))
  return mkApp3 (mkConst ``flat_of_walk) (mkConst f) holds cons

/-- The proof that `q.ctx` isn't flat, by its site `n`. -/
def proofOfProduct (ctx : Name) (n : Nat) (a b : Expr) : MetaM Expr := do
  let p ← mkListLit (mkConst ``Nat) [mkRawNatLit n]
  let site ← mkAppM ``some #[← mkAppM ``Site.data #[← mkAppM ``KicsLean.TypeCode.prod #[a, b]]]
  return mkAppN (mkConst ``not_flat_of_site) #[mkConst ctx, p, a, b, ← mkEqRefl site]

/-! ## The answer -/

/-- What came of a request. Only the first two are about the context. -/
inductive Answer where
  /-- A proof of `FlatCtx q.ctx` that the kernel accepts. -/
  | flat (proof : Expr)
  /-- A proof of `¬ FlatCtx q.ctx` that the kernel accepts, by the site `n`. -/
  | notFlat (n : Nat) (proof : Expr)
  /-- The function isn't of the form that is read here, for instance because it calls another. -/
  | unread (why : String)
  /-- The kernel refuses the proof. This is no proof of the opposite. -/
  | refused (why : String)
  /-- A limit on time, depth or memory was met. -/
  | stopped

def Answer.kind : Answer → String
  | .flat _ => "flat, proved"
  | .notFlat n _ => s!"not flat, proved by site {n}"
  | .unread why => s!"no proof, not read: {why}"
  | .refused _ => "no proof, refused by the kernel"
  | .stopped => "no proof, stopped by a limit"

/-- The kernel on a proof, under Lean's limits and without a trace in the environment. -/
def askKernel (type proof : Expr) : CoreM (Except Answer Unit) := do
  let decl := Declaration.thmDecl { name := `Cleap.Bridge.I31Emit.asked, levelParams := [], type, value := proof }
  let options ← getOptions
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats options).toUSize (maxRecDepth.get options).toUSize decl none with
  | .ok _ => return .ok ()
  | .error .deterministicTimeout | .error .deepRecursion | .error .excessiveMemory => return .error .stopped
  | .error e => return .error (.refused (← (e.toMessageData options).toString))

/-- **Is the context `ctx`, made from `f`, flat?** The reader decides which proof is tried. The kernel decides whether it is one. -/
def decideFlat (f ctx : Name) : MetaM Answer := do
  let type := mkApp (mkConst ``FlatCtx) (mkConst ctx)
  try go type (← readTable f) catch e => return .unread (← e.toMessageData.toString)
where
  go (type : Expr) (t : Table) : MetaM Answer := do
    for (n, s) in t.sites do
      if let some (a, b) ← product? s then
        let proof ← proofOfProduct ctx n a b
        return ← answer (mkNot type) proof (.notFlat n proof)
    let proof ← proofByWalk f
    answer type proof (.flat proof)
  product? (s : Expr) : MetaM (Option (Expr × Expr)) := do
    let .app (.const ``Site.data _) c ← whnf s | return none
    let .app (.app (.const ``KicsLean.TypeCode.prod _) a) b ← whnf c | return none
    return some (a, b)
  answer (type proof : Expr) (yes : Answer) : MetaM Answer := do
    match ← askKernel type proof with
    | .ok () => return yes
    | .error no => return no

/-! ## The theorem -/

/-- `flat_by_walk% f`: the proof for the context made from `f`. -/
syntax (name := flatByWalk) "flat_by_walk% " ident : term

@[term_elab flatByWalk] def elabFlatByWalk : Term.TermElab := fun stx _ => do
  proofByWalk (← realizeGlobalConstNoOverload stx[1])

/-- `q.ctx_flat` by the walk: production's statement, declared as production declares it, or the reason and nothing left. -/
def emitFlatByWalk (q : Name) : CommandElabM (Option String) := do
  declare (← `(command| theorem $(mkIdent (q ++ `ctx_flat)):ident : KicsLean.FlatCtx $(mkCIdent (q ++ `ctx)) :=
    flat_by_walk% $(mkCIdent (q ++ `ctxR))))

end Cleap.Bridge.I31Emit
