import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.G13Solve
library_module bridge

/-!
# Cleap.Bridge.GraphDecide: a point of a graph decided by request (step G10.2, Y4)

doc/TASK-G10.md Y4, H2, T1. `#logic_graph_decide q [n₁, …, nₖ] v as name` decides whether the
result `v` is in the graph of `q` at the public input `n₁ … nₖ` (the binders of the readable theorem,
in its order), from the readable theorem recorded for `q` alone (`readRecord?`: `q.graph_iff` as
`#logic_graph` generates it, or a theorem registered with `@[logic_graph_read q]`, whose shape the
registration checks; a declaration that merely has the name `q.graph_iff` is not used): the existential of each shared choice is peeled
into the disjunction of its alternatives (`Cleap.Bridge.GraphRead.exists_choice_iff`, `exists_alt_iff`:
one disjunct for each alternative that is a number, in the tree's shape; step G11.4), and the
closed proposition left is decided by `decide`. It emits `q.name : selGraph … v` (a member) or
`q.name : ¬ selGraph … v` (excluded), with the reason.

**A private unknown that ranges over all numbers** (a `free` binder; step G13.2, Y4 to Y7 of
doc/TASK-G13.md) is decided where an equation of the graph fixes it at the point: a field of the result that
reads `y + k` makes `y` that field less `k`. `Cleap.Bridge.Solve.solve` finds the numbers, checks every
guard and every other field there, and gives the proof; the report shows the numbers, or names what failed.

Refused, with the reason: a query with no readable theorem, an existing name, and a private unknown that
no field fixes and no shared choice bounds.
-/

namespace Cleap.Bridge.GraphDecide

open Lean Meta Elab
open Cleap.Bridge.GraphGen
open Cleap.Meta.Messages (Report)

/-- The command's name in messages. -/
def decideCmd : Name := .mkSimple "#logic_graph_decide"

/-- **The number of alternatives of a bound on a private binder** (Y7, step G11.4): `z = A` is one, a
disjunction those of both sides, anything else is not a shared choice's bound. -/
def altsCountF : Nat → Expr → Option Nat
  | 0, _ => none
  | n + 1, e =>
    if e.isAppOfArity ``Or 2 then do
      return (← altsCountF n e.appFn!.appArg!) + (← altsCountF n e.appArg!)
    else if e.isAppOfArity ``Eq 3 then some 1 else none

/-- **The private binders of a readable right side, as data** (Y7): for each existential, outermost
first, its name and, when it is bounded by a shared choice (`(z = A ∨ z = B ∨ …) ∧ _`), the number of
alternatives. The walk goes through conjunctions and existentials only; fuel bounds it (E10's rule). -/
def privatesF : Nat → Expr → MetaM (Except String (List (Name × Option Nat)))
  | 0, _ => return .error "a readable theorem too deep to read"
  | n + 1, e => do
    if e.isAppOfArity ``Exists 2 then
      let .lam z ty body bi := e.appArg! | return .ok []
      withLocalDecl z bi ty fun x => do
        let b := body.instantiate1 x
        let bounded := if b.isAppOfArity ``And 2 then altsCountF n b.appFn!.appArg! else none
        match ← privatesF n b with
        | .ok rest => return .ok ((z, bounded) :: rest)
        | .error err => return .error err
    else if e.isAppOfArity ``And 2 then
      privatesF n e.appArg!
    else return .ok []

/-- **A point decided through the numbers its fields fix** (step G13.2): `e : lhs ↔ rhs` is the readable
theorem `gi` at the point. -/
def byFields (q gi name : Name) (e lhs rhs : Expr) (closed : Bool) : TermElabM Report := do
  let at_ := if closed then "" else " at the input"
  let add (stmt pf : Expr) (what : MessageData) : TermElabM Unit := do
    let stmtS ← Term.exprToSyntax stmt
    let pfS ← Term.exprToSyntax pf
    if Cleap.Bridge.Solve.logic.graph.mutantUncheckedGuard.get (← getOptions) then
      try addGenClaim decideCmd name stmtS pfS
      catch _ => refuseG decideCmd m!"the mutant that doesn't check the guards finds {what}, and its proof is refused"
    else addGenClaim decideCmd name stmtS pfS
  match ← Cleap.Bridge.Solve.solve rhs with
  | .member pf unknowns =>
    let us := MessageData.joinSep (unknowns.map fun (z, n, from?) => match from? with
      | some s => m!"{z} = {n} (from {s.text})"
      | none => m!"{z} = {n} (any number: this alternative doesn't read it)") m!", "
    add lhs (mkApp4 (mkConst ``Iff.mpr) lhs rhs e pf) m!"a member with {us}"
    return { short := m!"{decideCmd} {q}: {name}: the result is in the graph{at_}, with {us}",
             long := m!"{decideCmd} {q}: {name}: member, from `{gi}`: each private unknown is the number that \
               an equation of the graph gives it, and every condition and field is checked there: {us}\nadded: {[name]}" }
  | .excluded pf why =>
    let whys := match why.map (toMessageData ·.text) with
      | [w] => w
      | ws => m!"{ws.length} alternatives, and each fails:" ++
          MessageData.joinSep (ws.map (m!"\n  " ++ ·)) m!""
    add (mkNot lhs) (← mkLambdaFVars #[] (← withLocalDeclD `h lhs fun h => do
      mkLambdaFVars #[h] (mkApp pf (mkApp4 (mkConst ``Iff.mp) lhs rhs e h)))) m!"it excluded"
    return { short := m!"{decideCmd} {q}: {name}: the result is not in the graph{at_}: {whys}",
             long := m!"{decideCmd} {q}: {name}: excluded, from `{gi}`: each private unknown is the number that \
               an equation of the graph gives it, and a condition or a field fails there: {whys}\nadded: {[name]}" }
  | .unfixed z =>
    refuseG decideCmd m!"the private unknown `{z.eraseMacroScopes}` of `{q}` ranges over all numbers \
      (it is not bounded by a shared choice, and no field of the result fixes it): no finite case split decides the point"
  | .undecided p =>
    refuseG decideCmd m!"the point is not decided: the condition{indentExpr p}\nof `{gi}` is not decided by evaluation"

/-- **`#logic_graph_decide q [n₁, …] v as name`.** -/
def runDecide (q : Name) (ins : Array Term) (v : Term) (nm : Name) : TermElabM Report := do
  -- The readable theorem is the one recorded for `q` (generated by `#logic_graph`, or registered
  -- with `@[logic_graph_read q]`, which checks its shape), never a declaration found by its name.
  let some r ← Cleap.Bridge.GraphGen.readRecord? q
    | refuseG decideCmd m!"`{q}` has no readable theorem: run `#logic_graph {q} public …` first, or \
        register one with `@[logic_graph_read {q}]`"
  let gi := r.thm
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
  if privs.any (·.2.isNone) then return ← byFields q gi name e lhs rhs ins.isEmpty
  let lhsS ← Term.exprToSyntax lhs
  -- Without a shared choice there is nothing to peel (step G12.1: a closed condition, or no result).
  let peel ← `(tactic| first
    | (simp only [Cleap.Bridge.GraphRead.exists_choice_iff, Cleap.Bridge.GraphRead.exists_alt_iff]; decide)
    | decide)
  -- One case for each way to take one alternative of every shared choice.
  let cases : Nat := (privs.map (·.2.getD 1)).foldl (· * ·) 1
  let two := if privs.all (·.2 == some 2) then "two " else ""
  let zs := privs.map (·.1.eraseMacroScopes)
  let at_ := if ins.isEmpty then "" else " at the input"
  let tryClaim (stmt pf : Term) : TermElabM Bool := do
    let s ← saveState
    try
      addGenClaim decideCmd name stmt pf
      return true
    catch _ =>
      s.restore
      return false
  if ← tryClaim lhsS (← `(($giS $ins* $v).mpr (by $peel:tactic))) then
    let short := m!"{decideCmd} {q}: {name}: the result is in the graph{at_} \
        ({if zs.isEmpty then m!"its condition holds" else
          m!"a witness among the {cases} case(s) of the shared choice(s) {zs}"}, by `decide`)"
    return { short, long := m!"{decideCmd} {q}: {name}: member, from `{gi}`: each shared choice's existential \
        peeled into its {two}alternatives (`exists_choice_iff`), the closed condition decided \
        ({cases} case(s), choices {zs})\nadded: {[name]}" }
  if ← tryClaim (← `(¬ $lhsS)) (← `(fun h => absurd (($giS $ins* $v).mp h) (by $peel:tactic))) then
    let short := m!"{decideCmd} {q}: {name}: the result is not in the graph{at_}: \
        {if zs.isEmpty then m!"its condition does not hold" else
          m!"excluded in each of the {cases} case(s) of the shared choice(s) {zs}"} (by `decide`)"
    return { short, long := m!"{decideCmd} {q}: {name}: excluded, from `{gi}`: each shared choice's existential \
        peeled into its {two}alternatives (`exists_choice_iff`), the closed condition decided false \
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
