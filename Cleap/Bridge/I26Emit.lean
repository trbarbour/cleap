import Cleap.Bridge.I26Flat
import Cleap.Meta.Typing

/-!
# Cleap.Bridge.I26Emit: the trial's proof of `q.ctx_flat`, written for a generated query (step I26)

doc/TASK-LEAN-AFTER-476.md, I26; results in doc/reports/REPORT-I26.md. **No generator uses this module.** It reads the list
of sites from the generated function `q.ctxR` and writes the proof of `Cleap.Bridge.I26Flat`; the theorem's statement and the
way it is declared are production's. `emitTypingBy` is production's `emitTyping` for a typed query, with the route as an argument,
so that the routes can be compared from the same state.

Refusals come in this order: the function can't be read, a site is a call, a number occurs twice, a site has a product type,
and last the kernel, which finds a list that isn't the function's. Each says which site.
-/

open Lean Meta Elab Command
open KicsLean (Site)
open Cleap.Bridge.I26Flat

namespace Cleap.Bridge.I26Emit

/-! ## Reading the table

Nothing here is trusted. -/

/-- An alternative of a generated `ctxR`: the number of its site, with the site, or with the function whose context goes on there. -/
inductive Alternative where
  | site (n : Nat) (s : Expr)
  | call (n : Nat) (callee : Expr)

/-- The match on a number and the rest of the path, at most `depth` steps into `e`: a step enters a function or the branches of
another match. -/
def siteMatchWithin (depth : Nat) (e : Expr) : MetaM (Option MatcherApp) :=
  match depth with
  | 0 => return none
  | depth + 1 => lambdaTelescope e.consumeMData fun _ b => do
    let some m ← matchMatcherApp? b | return none
    if m.discrs.size == 2 then return some m
    m.alts.findSomeM? (siteMatchWithin depth)

/-- In the generated shape there is one match around it, on the path. -/
def siteMatch? : Expr → MetaM (Option MatcherApp) := siteMatchWithin 3

/-- The alternatives of `ctxR`, in order, without the default. A function without a site has no such match: the answer is the empty
array, and the kernel finds out whether it is right. -/
def alternatives (ctxR : Name) : MetaM (Array Alternative) := do
  let .value v := Cleap.Meta.bodyOf (← getEnv) ctxR | throwError "`{ctxR}` has no body to read"
  -- A definition that calls itself: Lean compiles the recursion of its table to `brecOn`.
  if (v.find? (·.isConstOf ``List.brecOn)).isSome then throwError "`{ctxR}` calls itself, so its sites are not a table"
  let some m ← siteMatch? v | return #[]
  let ty ← instantiateForall (← inferType (mkConst m.matcherName m.matcherLevels.toList)) m.params
  -- The patterns are in the types of the matcher's branches: `motive 3 []`, or `motive 4 r` for a call.
  forallBoundedTelescope ty (some (3 + m.alts.size)) fun xs _ => do
    let mut out := #[]
    for h : i in [:m.alts.size] do
      let read ← forallTelescope (← inferType xs[3 + i]!) fun vars pattern => do
        let some n := pattern.appFn!.appArg!.nat? | return none
        let value := (m.alts[i].beta vars).headBeta
        if pattern.appArg!.isAppOf ``List.nil then
          let some (_, s) := value.app2? ``some | throwError "`{ctxR}`: site {n} has no value that can be read"
          return some (.site n s)
        return some (.call n value.getAppFn)
      if let some a := read then out := out.push a
    return out

/-- A table as it was read: numbers and sites, in order, and a bound on the numbers. -/
structure Table where
  sites : Array (Nat × Expr)
  bound : Nat

/-- A bound that is as small as it can be. -/
def Table.ofSites (sites : Array (Nat × Expr)) : Table :=
  { sites, bound := sites.foldl (fun b e => max b (e.1 + 1)) 0 }

/-- **The table of a generated function.** A call is refused by name: the callee's sites aren't in the caller's table. Production's
proof fails there too. -/
def readTable (ctxR : Name) : MetaM Table := do
  let sites ← (← alternatives ctxR).mapM fun
    | .site n s => return (n, s)
    | .call n f => throwError "site {n} calls `{f}`, whose sites are not in this table"
  return .ofSites sites

/-- The table as a term of type `Sites`. -/
def Table.toExpr (t : Table) : MetaM Expr := do
  let entries ← t.sites.toList.mapM fun (n, s) => mkAppM ``Prod.mk #[mkRawNatLit n, s]
  mkListLit (← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Site]) entries

/-! ## The proof -/

/-- `Eq.refl true`, for any test that the kernel evaluates to `true`. `Meta` isn't asked. -/
def holds : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Whether the kernel finds `a` and `b` equal by computation. -/
def kernelEq (a b : Expr) : MetaM Bool := do
  ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) a b)

/-- **The two separate tests on the list**, before any proof is made: no number twice, and no product. Each names its site. -/
def Table.require (t : Table) : MetaM Unit := do
  for h : i in [:t.sites.size] do
    if (t.sites.extract 0 i).any (·.1 == t.sites[i].1) then throwError "site {t.sites[i].1} is listed twice"
  for (n, s) in t.sites do
    unless ← kernelEq (mkApp (mkConst ``flatSite) s) (mkConst ``Bool.true) do
      throwError "site {n} has a product type: {s}"

private def path : Expr := mkApp (mkConst ``List [0]) (mkConst ``Nat)
private def noSite : Expr := mkApp (mkConst ``none [0]) (mkConst ``Site)
private def noSiteRefl : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``Site)) noSite
private def forNatPath (e : Expr) : Expr := .lam `k (mkConst ``Nat) (.lam `r path e .default) .default

/-- The proof by the list: `flatCtx_of_sites`, every premise by computation. -/
def proofBySites (ctxR : Name) (t : Table) : MetaM Expr := do
  let f := mkConst ctxR
  let sites ← t.toExpr
  let bound := mkRawNatLit t.bound
  let reads := mkAppN (mkConst ``Reads.mk) #[f, sites, bound, holds, noSiteRefl, holds, forNatPath holds, forNatPath noSiteRefl]
  return mkAppN (mkConst ``flatCtx_of_sites) #[f, sites, bound, reads, holds]

/-- The proof without the list: `flatCtx_of_values`. -/
def proofByValues (ctxR : Name) (bound : Nat) : Expr :=
  mkAppN (mkConst ``flatCtx_of_values) #[mkConst ctxR, mkRawNatLit bound, holds, holds, forNatPath holds, forNatPath holds]

/-- After the kernel's refusal: the first statement about the list that isn't so. -/
def Table.explain (t : Table) (ctxR : Name) : MetaM MessageData := do
  let f := mkConst ctxR
  let sites ← t.toExpr
  if let some (n, _) := t.sites.find? (·.1 ≥ t.bound) then return m!"site {n} is not below the bound {t.bound}"
  let one (m : Expr) : MetaM Expr := mkListLit (mkConst ``Nat) [m]
  for m in [:t.bound] do
    unless ← kernelEq (mkApp f (← one (mkRawNatLit m))) (mkApp2 (mkConst ``Sites.lookup) sites (mkRawNatLit m)) do
      return m!"the list and `{ctxR}` differ at site {m}"
  withLocalDeclD `k (mkConst ``Nat) fun k => withLocalDeclD `r path fun r => do
    for m in [:t.bound] do
      unless ← kernelEq (mkApp f (← mkAppM ``List.cons #[mkRawNatLit m, ← mkAppM ``List.cons #[k, r]])) noSite do
        return m!"`{ctxR}` goes on below site {m}"
    unless ← kernelEq (mkApp f (← mkAppM ``List.cons #[← mkAppM ``HAdd.hAdd #[k, mkRawNatLit t.bound], r])) noSite do
      return m!"`{ctxR}` has a site from {t.bound} on, and the list has none"
    if ← kernelEq (mkApp (mkConst ``Sites.flat) sites) (mkConst ``Bool.true) then return m!"the list agrees with `{ctxR}`, and is flat"
    return m!"the list agrees with `{ctxR}`, and is not flat"

/-! ## The theorem, by either route -/

/-- How `q.ctx_flat` is proved. -/
inductive Route where
  /-- Production: cases on the generated match. -/
  | cases
  /-- The test on the list of sites. -/
  | sites
  /-- The same test on the function's values. -/
  | values
  deriving DecidableEq, Repr

/-- `flat_by_sites% f`: the proof by the list, read from `f`. -/
syntax (name := flatBySites) "flat_by_sites% " ident : term
/-- `flat_by_values% f`: the proof by `f`'s values. The list is read all the same, for the bound and the refusals. -/
syntax (name := flatByValues) "flat_by_values% " ident : term

@[term_elab flatBySites] def elabFlatBySites : Term.TermElab := fun stx _ => do
  let ctxR ← realizeGlobalConstNoOverload stx[1]
  let t ← readTable ctxR
  t.require
  proofBySites ctxR t

@[term_elab flatByValues] def elabFlatByValues : Term.TermElab := fun stx _ => do
  let ctxR ← realizeGlobalConstNoOverload stx[1]
  let t ← readTable ctxR
  t.require
  return proofByValues ctxR t.bound

/-- The command that declares `q.ctx_flat`. The first is production's (`Cleap.Meta.emitTyping`). -/
def flatCommand (route : Route) (q : Name) : CommandElabM (TSyntax `command) := do
  let flat := mkIdent (q ++ `ctx_flat)
  let ctx := mkCIdent (q ++ `ctx)
  let ctxR := mkCIdent (q ++ `ctxR)
  match route with
  | .cases => `(command|
      theorem $flat:ident : KicsLean.FlatCtx $ctx := by
        intro p a b h
        simp only [$ctx:ident, $ctxR:ident] at h
        repeat (first | (split at h) | cases h))
  | .sites => `(command| theorem $flat:ident : KicsLean.FlatCtx $ctx := flat_by_sites% $ctxR)
  | .values => `(command| theorem $flat:ident : KicsLean.FlatCtx $ctx := flat_by_values% $ctxR)

/-- Declares a theorem as `emitTyping` does: at the root, one attempt, undone if it fails. -/
def declare (cmd : TSyntax `command) : CommandElabM (Option String) :=
  Cleap.Meta.attempt (Cleap.Meta.atRoot <| withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand cmd)

/-- `q.ctx_flat` by a route: declared, or the reason and nothing left. Not recorded: `emitTyping` records it with the others. -/
def emitFlat (route : Route) (q : Name) : CommandElabM (Option String) := do declare (← flatCommand route q)

/-- Nanoseconds in each part of the typing phase. The parts don't overlap. -/
structure Parts where
  /-- `q.typed`. -/
  typed : Nat
  /-- `q.ctx_flat`, or the attempt at it. -/
  flat : Nat
  /-- Why there is no `q.ctx_flat`. -/
  notFlat : Option String
  /-- `q.wellTyped_iff_raw`, and the records. -/
  rest : Nat

/-- **Production's `emitTyping` for a typed query**, with a choice of route and a clock on each part. It leaves what production
leaves, but for the splitter that production's route makes. Without `q.ctx_flat` it goes on as production does, by the theorem that
takes scope from `q.good`. A failure before or after that is an error here, and a recorded reason in production. -/
def emitTypingBy (route : Route) (lift : Name) : CommandElabM Parts := do
  let env ← getEnv
  let q := lift.getPrefix
  let ctx := mkCIdent (q ++ `ctx)
  let typed := mkIdent (q ++ `typed)
  let succeed (cmd : TSyntax `command) : CommandElabM Unit := do
    if let some why ← declare cmd then throwError "{lift}: {why}"
  let start ← IO.monoNanosNow
  let withSupply ← liftTermElabM do
    forallTelescopeReducing (← inferType (← mkConstWithLevelParams lift)) fun xs _ => return xs.size == 2
  let l := mkCIdent lift
  let lemmas := Cleap.Meta.typedLemmaIdents env ++ (← Cleap.Meta.typedCallees lift)
  let unf ← Cleap.Meta.liftUnfold env lift
  succeed (← `(command|
    theorem $typed:ident : ∀ n, KicsLean.TermTyping.Typed $ctx $(← if withSupply then `($l n KicsLean.Supply.root) else `($l n)) := by
      intro n; simp only [$unf,*]; cleap_typed [$lemmas,*]))
  Cleap.Meta.commitTyped lift (.single .query none)
  modifyEnv fun env => Cleap.Meta.typedExt.addEntry env (lift, q ++ `typed)
  let afterTyped ← IO.monoNanosNow
  let notFlat ← emitFlat route q
  let afterFlat ← IO.monoNanosNow
  let iff := q ++ `wellTyped_iff_raw
  let prog : Term ← if !withSupply then `(fun n _ => $l n)
    else if env.contains (q ++ `R) then `($(mkCIdent (q ++ `R)).run) else `($l)
  let v := mkIdent `v
  let proof : Term ← if notFlat.isNone then
      `(fun $v => KicsLean.answers_iff_raw $(mkCIdent (q ++ `ctx_flat)) $(mkCIdent (q ++ `typed)) $v)
    else do
      let result ← liftTermElabM do forallTelescopeReducing (← inferType (← mkConstWithLevelParams lift)) fun _ r => whnf r
      let some c := Cleap.Meta.goodConnection? (← getEnv) result | throwError "{lift}: no goodness bridge"
      `(fun $v => KicsLean.answers_iff_raw_scoped (fun n => ⟨$(mkCIdent (q ++ `typed)) n,
        KicsLean.Completes.good_scoped (($(mkCIdent (c.toRef.getPrefix ++ `good_untyped)) _).1 ($(mkCIdent (q ++ `good)) n))⟩) $v)
  succeed (← `(command| theorem $(mkIdent iff):ident : ∀ $v:ident,
    KicsLean.answers $ctx $prog $v ↔ KicsLean.answersRaw $prog $v := $proof))
  Cleap.Meta.commitTyped iff (.single .conservation none)
  Cleap.Meta.recordGeneratedProofs (#[q ++ `typed] ++ (if notFlat.isNone then #[q ++ `ctx_flat] else #[]) ++ #[iff])
  return { typed := afterTyped - start, flat := afterFlat - afterTyped, notFlat, rest := (← IO.monoNanosNow) - afterFlat }

end Cleap.Bridge.I26Emit
