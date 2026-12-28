import Cleap.Bridge.M143Sums
import Cleap.Bridge.M144Stops
import Cleap.Bridge.M163Any
import Cleap.Bridge.NegFindChange

/-!
# Cleap.Bridge.NegFind: `#logic_neg_find`, the fast way to ask whether a query has a result (step LU4)

doc/trace/LU4.md, doc/trace/M143A.md, doc/trace/M163A.md; doc/reports/REPORT-M143A.md, doc/reports/REPORT-M163A.md. For an answer `ans` of a generated table (`q.reply …` or `q.replyAny …`):

```
#logic_neg_find ans
```

It says that the query has a result, with the private numbers, or that it has none, with the guards that can't hold together. **It asks about the query, and its table isn't
used.** So it can answer where the table, as `#logic_neg_show` displays it, has no rule that applies.

* **The request** is read in rows (`problem`). A requested value of a result that is a sum, a total for instance, has rows too (step M143). For any result, a query may give names to sums, also between
  its guards, and use them again (step M163).
* **The search** is an untrusted program with limits of its own (`commandLimits`). **Lean's kernel checks what the message says**, on the query's own term and input.
* **How one input has to change** is added where the user names it (step M167A), and only there:

```
#logic_neg_find (changing := budget) ans
```

* **Otherwise the table is asked**, as `#logic_neg_show` does, and the message begins with the reason. If the table stops at one of Lean's limits, the message has both reasons (step M144).

The fast way has a quarter of Lean's heartbeat limit, and the search has limits of its own. So what they can cost is bounded, and most of the limit is kept for the table.

The step from what was checked to words is, as in `#logic_neg_show`, outside the kernel: the names, and how a guard is written out. The parts are in `Cleap.Bridge.NegFindParts`.
-/

namespace Cleap.Bridge.NegFind

open Lean Meta Elab
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.NegTableGen (operandNames)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M144Stops (Watch First Stage within over look after)

/-- **What the search is asked.** -/
structure Problem where
  known : Known
  /-- The query, with its result as one plain sum where the requested value needs that. -/
  body : Expr
  /-- What computes the result from the private numbers, the inputs and `body`. -/
  number : Name
  names : List String
  rows : List Con

/-- What an answer of the search means: the statement for the kernel, with its proof. -/
abbrev Meaning := Direct → MetaM Claim

/-- The request in rows, or why the search isn't for it. **A requested value whose equation isn't read as it stands, or whose result is no sum, is read once more with the result as one plain sum.**
For any result, a query that isn't a plain list of guards is read once more with its names for sums (step M163). -/
def problem (a : Asked) : MetaM (Except Why (Problem × Meaning)) := do
  let t ← Target.of a
  let k ← t.known
  let some w ← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
  let finish (body rows : Expr) (claim : Meaning) : MetaM (Except Why (Problem × Meaning)) := do
    let some (n, gs) ← read? (Nat × List Con) rows | return .error (.unread "guards")
    return .ok (⟨k, body, ``numberOf, privateNames n (← operandNames a.type.getAppArgs), gs⟩, claim)
  match w with
  | none => finish t.body (← mkAppM ``rows #[k.nums, t.body, k.value]) fun d => d.claim t k
  | some w =>
    if !a.isValue && w == .form then
      let some rows ← read? (Option (Nat × List Con)) (← mkAppM ``M163Any.anyRows #[k.nums, t.body]) | return .error (.unread "guards")
      let some (n, gs) := rows | return .error (.outside w)
      return .ok (⟨k, t.body, ``M163Any.numberOf, ← allNames n a.type.getAppArgs, gs⟩, M163Any.claim t k)
    unless a.isValue && (w == .value || w == .form) do return .error (.outside w)
    let body ← mkAppM ``M143Flat.flat #[t.body]
    let some isSum ← read? Bool (← mkAppM ``AnyWitness.sumBody #[body]) | return .error (.unread "query")
    unless isSum do return .error (.outside w)
    finish body (← mkAppM ``M143Sums.sumRows #[k.nums, body, k.value]) (M143Sums.claim t k)

/-- **The fast way**, with the stage of each end. -/
def answer (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM Direct := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List M135Miss.Barrier := []) : ExceptT First MetaM α := throwThe First ⟨w, s, bs⟩
  let (p, claim) ← match ← stage .request (problem a) with
    | .ok p => pure p
    | .error w => ended .request w
  let ((found, barriers), spent) ← stage .search do
    let r := look p.names.length p.rows lim ()
    return (r, ← over)
  -- What the search used up is noticed only here.
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  let found ← match found with
    | .stopped why => ended .search (.stopped why) barriers
    | .no D =>
      check (watch .check)
      let some m ← check (read? (Option Nat) p.known.value) | ended .check (.unread "requested value")
      pure (Direct.no p.names p.rows m D)
    | .yes y =>
      check (watch .check)
      let us := y.reverse
      let some (some r) ← check do read? (Option Nat) (← mkAppM p.number #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
      pure (Direct.yes p.names us r)
  match ← check do confirms? (← claim found) with
  | none => return found
  | some w => ended .check w

/-- **The reply.** The fast way has one part in `part` of the heartbeat limit, and the rest is kept for the table. -/
def respond (a : Asked) (lim : M92Joint.Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM M144Stops.Reply := do
  after watch a (← withShare part (answer watch a lim).run)

/-- `#logic_neg_find e`, for an answer `e`: whether the query has a result at the request's input, or whether the requested value is one. It has the recursion depth of
`#logic_neg_show`, for itself only, and declares nothing. `(changing := x)` before `e` names a public input. Where a request for any result has none, the reply then also says how far the nearest number of `x` with a result is, or that
no number helps, while the other inputs stay as they are. -/
syntax (name := logicNegFind) "#logic_neg_find " (atomic("(" &"changing" " := ") ident ") ")? term : command

@[command_elab logicNegFind] def elabLogicNegFind : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask ⟨stx[2]⟩ findCmd
      let input ← match stx[1].getArgs with
        | #[_, _, _, x, _] => some <$> withRef x (return (x.getId.eraseMacroScopes.toString, ← Change.named a x.getId))
        | _ => pure none
      match ← respond a, input with
      | .done r, some (name, i) => logInfo (← Change.replyText a name i r commandLimits)
      | r, _ => r.say findCmd

end Cleap.Bridge.NegFind
