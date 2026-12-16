import Lean

/-!
# Cleap.Meta.MonoTac: syntax-directed monotonicity proofs (step E1, E1.2; decision K4)

Metaprogram module. doc/TASK-E1.md.

`cleap_mono [l₁, …]` proves a goal `R a b`, where `R` is an approximation order (or `≤` on
fuel), by walking `a`: it applies exactly one congruence lemma for the head symbol of `a`, and
recurses on the subgoals. Candidates for a head are the local hypotheses and the given lemmas
whose conclusion's left side has that head; the first that applies and whose subgoals all close
wins. Lemmas whose left side is a variable (reflexivity, `cut ⊑ _`) are tried after them. A goal
`∀ x, …` is introduced first.

The generator used `solve_by_elim (maxDepth := 40)` over every lemma at every node, which
backtracks across the whole lemma set and exhausted the default heartbeats on `e2b` and,
once tier 2 lemmas were added, on `c5`. Here the search is indexed by the head symbol, so a
node tries the few lemmas that can match, and the depth bound only guards against loops.
-/

open Lean Meta Elab Tactic

namespace Cleap.Meta.MonoTac

/-- The key of a term's head: a constant or a local. `none` for anything else (a variable of
a lemma, a literal, a lambda). -/
def headKey? (e : Expr) : Option Name :=
  match e.getAppFn.consumeMData with
  | .const c _ => some c
  | .fvar f => some f.name
  | _ => none

/-- The keys of a term: its head, and its head after `whnfR`. -/
def keysOf (e : Expr) : MetaM (Array Name) := do
  let k₁ := headKey? e
  let k₂ := headKey? (← whnfR e)
  return (#[k₁, k₂].filterMap id).toList.eraseDups.toArray

/-- The left side of a relation `R … a b`: the second-to-last explicit argument. -/
def lhs? (e : Expr) : Option Expr :=
  let args := e.getAppArgs
  if args.size ≥ 2 then some args[args.size - 2]! else none

/-- A candidate: the term to apply and the key of its conclusion's left side (`none` for a
lemma whose left side is a variable: tried as a fallback). -/
structure Cand where
  term : Expr
  /-- The keys of the left side: its head, and the head after unfolding reducible instances
  (`NonDet.choice` at a lifted type is that type's `choice`). Empty: matches anything. -/
  keys : Array Name

/-- The candidate of a lemma or hypothesis of type `ty`. -/
def candOf (term ty : Expr) : MetaM Cand := do
  forallTelescopeReducing ty fun xs concl => do
    let some l := lhs? (← whnfR concl) | return { term, keys := #[] }
    -- A left side headed by one of the lemma's own variables matches anything.
    if l.getAppFn.isFVar && xs.contains l.getAppFn then return { term, keys := #[] }
    return { term, keys := ← keysOf l }

/-- One step of the walk on `g`, within the depth bound `fuel`. Returns `true` if `g` closed. -/
partial def walk (lemmas : Array Cand) (fuel : Nat) (g : MVarId) : MetaM Bool := do
  if fuel == 0 then return false
  if ← g.isAssigned then return true
  let g ← (do let (_, g') ← g.intros; pure g')
  let ty ← whnfR (← instantiateMVars (← g.getType))
  -- Fuel side conditions.
  if ty.isAppOfArity ``LE.le 4 then
    for c in [``Nat.le_refl, ``Nat.zero_le] do
      if ← tryClose g (mkConst c) then return true
  -- Hypotheses first: they are the arguments' own monotonicity.
  let hyps ← g.withContext do
    let mut out := #[]
    for d in (← getLCtx) do
      unless d.isImplementationDetail do out := out.push (← candOf d.toExpr d.type)
    return out
  let keys ← g.withContext do match lhs? ty with
    | some l => keysOf l
    | none => pure #[]
  let matching := (hyps ++ lemmas).filter fun c => c.keys.any keys.contains
  let fallback := (hyps ++ lemmas).filter fun c => c.keys.isEmpty
  for c in matching ++ fallback do
    let s ← saveState
    try
      let subgoals ← g.apply c.term { synthAssignedInstances := true, allowSynthFailures := false }
      let mut ok := true
      for sg in subgoals do
        unless ← walk lemmas (fuel - 1) sg do ok := false; break
      if ok then return true
      s.restore
    catch _ => s.restore
  return false
where
  tryClose (g : MVarId) (e : Expr) : MetaM Bool := do
    let s ← saveState
    try
      let gs ← g.apply e
      if gs.isEmpty then return true
      s.restore; return false
    catch _ => s.restore; return false

/-- `cleap_mono [l₁, …]`: see the module doc. -/
elab "cleap_mono " "[" ls:ident,* "]" : tactic => do
  let lemmas ← ls.getElems.mapM fun l => do
    let c ← realizeGlobalConstNoOverloadWithInfo l
    let e ← mkConstWithFreshMVarLevels c
    candOf e (← inferType e)
  let g ← getMainGoal
  unless ← walk lemmas 400 g do
    throwError "cleap_mono: no congruence lemma closes the goal{indentExpr (← g.getType)}"
  replaceMainGoal []

end Cleap.Meta.MonoTac
