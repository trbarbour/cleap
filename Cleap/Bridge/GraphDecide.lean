import Cleap.Bridge.GraphGenPair

/-!
# Cleap.Bridge.GraphDecide: a point of a graph decided by request (step G10.2, Y4)

doc/TASK-G10.md Y4, H2, T1. `#logic_graph_decide q [n₁, …, nₖ] v as name` decides whether the
result `v` is in the graph of `q` at the public input `n₁ … nₖ` (the binders of `q.graph_iff`, in its
order), from the readable theorem `q.graph_iff` alone: the existential of each shared choice is peeled
into the disjunction of its two alternatives (`Cleap.Bridge.GraphRead.exists_choice_iff`), and the
closed proposition left is decided by `decide`. It emits `q.name : selGraph … v` (a member) or
`q.name : ¬ selGraph … v` (excluded), with the reason.

Refused, with the reason: a query with no readable theorem, an existing name, and a private unknown
that ranges over all numbers (a `free` binder: no finite case split decides it).
-/

namespace Cleap.Bridge.GraphDecide

open Lean Meta Elab
open Cleap.Bridge.GraphGen
open Cleap.Meta.Messages (Report)

/-- The command's name in messages. -/
def decideCmd : Name := .mkSimple "#logic_graph_decide"

/-- **The private binders of a readable right side, as data** (Y7): for each existential, outermost
first, its name and whether it is bounded by a shared choice (`(z = A ∨ z = B) ∧ _`). The walk goes
through conjunctions and existentials only; fuel bounds it (E10's rule). -/
def privatesF : Nat → Expr → MetaM (Except String (List (Name × Bool)))
  | 0, _ => return .error "a readable theorem too deep to read"
  | n + 1, e => do
    if e.isAppOfArity ``Exists 2 then
      let .lam z ty body bi := e.appArg! | return .ok []
      withLocalDecl z bi ty fun x => do
        let b := body.instantiate1 x
        let bounded := b.isAppOfArity ``And 2 && b.appFn!.appArg!.isAppOfArity ``Or 2
        match ← privatesF n b with
        | .ok rest => return .ok ((z, bounded) :: rest)
        | .error err => return .error err
    else if e.isAppOfArity ``And 2 then
      privatesF n e.appArg!
    else return .ok []

/-- **`#logic_graph_decide q [n₁, …] v as name`.** -/
def runDecide (q : Name) (ins : Array Term) (v : Term) (nm : Name) : TermElabM Report := do
  let gi := q ++ `graph_iff
  unless (← getEnv).contains gi do
    refuseG decideCmd m!"`{q}` has no readable theorem `{gi}`: run `#logic_graph {q} public …` first"
  let name := q ++ nm
  if (← getEnv).contains name then
    refuseG decideCmd m!"`{name}` already exists; the generator does not overwrite or reuse it"
  let giS := mkCIdent gi
  let inst ← `($giS $ins* $v)
  let e ← Term.withoutErrToSorry do
    let e ← Term.elabTerm inst none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let ty ← instantiateMVars (← whnfR (← inferType e))
  unless ty.isAppOfArity ``Iff 2 do
    refuseG decideCmd m!"internal: `{gi}` at the input is not an equivalence:{indentExpr ty}"
  let lhs := ty.appFn!.appArg!
  let rhs := ty.appArg!
  let privs ← match ← privatesF 100000 rhs with
    | .ok ps => pure ps
    | .error err => refuseG decideCmd m!"{err}"
  if let some (z, _) := privs.find? (!·.2) then
    refuseG decideCmd m!"the private unknown `{z.eraseMacroScopes}` of `{q}` ranges over all numbers \
      (it is not bounded by a shared choice): no finite case split decides the point"
  let lhsS ← Term.exprToSyntax lhs
  let peel ← `(tactic| (simp only [Cleap.Bridge.GraphRead.exists_choice_iff]; decide))
  let cases : Nat := 2 ^ privs.length
  let zs := privs.map (·.1.eraseMacroScopes)
  let tryClaim (stmt pf : Term) : TermElabM Bool := do
    let s ← saveState
    try
      addGenClaim decideCmd name stmt pf
      return true
    catch _ =>
      s.restore
      return false
  if ← tryClaim lhsS (← `(($giS $ins* $v).mpr (by $peel:tactic))) then
    let short := m!"{decideCmd} {q}: {name}: the result is in the graph at the input \
        (a witness among the {cases} decision(s) of the shared choice(s) {zs}, by `decide`)"
    return { short, long := m!"{decideCmd} {q}: {name}: member, from `{gi}`: each shared choice's existential \
        peeled into its two alternatives (`exists_choice_iff`), the closed condition decided \
        ({cases} case(s), choices {zs})\nadded: {[name]}" }
  if ← tryClaim (← `(¬ $lhsS)) (← `(fun h => absurd (($giS $ins* $v).mp h) (by $peel:tactic))) then
    let short := m!"{decideCmd} {q}: {name}: the result is not in the graph at the input: \
        excluded under each of the {cases} decision(s) of the shared choice(s) {zs} (by `decide`)"
    return { short, long := m!"{decideCmd} {q}: {name}: excluded, from `{gi}`: each shared choice's existential \
        peeled into its two alternatives (`exists_choice_iff`), the closed condition decided false \
        in every one of the {cases} case(s) (choices {zs})\nadded: {[name]}" }
  refuseG decideCmd m!"the point is not decided: after peeling the shared choices {zs}, the \
    condition of `{gi}` is not decided by `decide`"

/-- `#logic_graph_decide q [n₁, …, nₖ] v as name`: whether `v` is in the graph of `q` at the input. -/
syntax (name := logicGraphDecide)
  "#logic_graph_decide " ident " [" term,* "] " term:max " as " ident : command

@[command_elab logicGraphDecide]
def elabLogicGraphDecide : Command.CommandElab := fun stx => do
  let q ← Command.liftTermElabM (Cleap.Meta.PairGen.queryOf stx[1])
  let ins : Array Term := (stx[3].getSepArgs).map (⟨·⟩)
  let v : Term := ⟨stx[5]⟩
  let nm := stx[7].getId
  atomically (runDecide q ins v nm)

end Cleap.Bridge.GraphDecide
