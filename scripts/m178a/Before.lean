import Cleap.Bridge.NegFind
import Named
import Names

/-!
# Step M178A: `#logic_neg_find` as it was, and step M143A's recorded requests asked in both ways

- `#m178a_before e`: the command of PR 1435 (88ef1048). `problem`, `answer` and `respond` are its own, word for word but for one `.direct`.
- `trial KEY TURN HOW "SIDES" e` has the form of `scripts/m143a/Trial.lean`, so that step's program writes the files. The sides are `before` and `now`.
-/

namespace M178A

open Lean Meta Elab
open Cleap.Bridge
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.NegTableGen (operandNames)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind hiding Problem Meaning problem answer respond
open Cleap.Bridge.M144Stops (Watch First Stage within over after)
open Cleap.Bridge.M174Divide (look)

/-- **What the search is asked.** -/
structure Problem where
  known : Known
  /-- The query as it was written. -/
  body : Expr
  /-- What computes the result from the private numbers, the inputs and `body`. -/
  number : Name
  names : List String
  rows : List Con

/-- What an answer of the search means: the statement for the kernel, with its proof. -/
abbrev Meaning := Direct → MetaM Claim

/-- **The request in rows**, or why the search isn't for it. A plain list of guards is read as it stands where any result will do. A requested value is always read by coefficients (step M170), and so is any result of a query that
gives names to sums (step M163). -/
def problem (a : Asked) : MetaM (Except Why (Problem × Meaning)) := do
  let t ← Target.of a
  let k ← t.known
  let some w ← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
  let coefficients (rows : Expr) (claim : Target → Known → Meaning) : MetaM (Except Why (Problem × Meaning)) := do
    let some rows ← read? (Option (Nat × List Con)) rows | return .error (.unread "guards")
    let some (n, gs) := rows | return .error (.outside .form)
    return .ok (⟨k, t.body, ``M163Any.numberOf, ← allNames n a.type.getAppArgs, gs⟩, claim t k)
  if let some w := w then if w matches .supplied | .listing | .input then return .error (.outside w)
  if a.isValue then return ← coefficients (← mkAppM ``M170Value.valueRows #[k.nums, t.body, k.value]) M170Value.claim
  if w.isSome then return ← coefficients (← mkAppM ``M163Any.anyRows #[k.nums, t.body]) M163Any.claim
  let some (n, gs) ← read? (Nat × List Con) (← mkAppM ``rows #[k.nums, t.body, k.value]) | return .error (.unread "guards")
  return .ok (⟨k, t.body, ``numberOf, privateNames n (← operandNames a.type.getAppArgs), gs⟩, fun d => d.claim t k)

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
  -- `after` takes a reply of the fast way since this step.
  after watch a (← withShare part (.direct <$> answer watch a lim).run)

elab "#m178a_before " e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do Command.liftTermElabM do (← respond (← NegShow.ask e findCmd)).say findCmd

def side (s : String) (e : Term) : Command.CommandElabM Unit := do
  match s with
  | "now" => Command.elabCommand (← `(command| #logic_neg_find $e))
  | "before" => Command.elabCommand (← `(command| #m178a_before $e))
  | _ => throwError "no side {s}"

/-- What a side says and costs. The state is as before. -/
def said (s : String) (e : Term) : Command.CommandElabM (M146.Cost × List (Bool × String)) := do
  let before ← get
  modify fun s => { s with messages := {} }
  let (_, cost) ← M146.timed (try side s e catch x => logException x)
  let texts ← (← get).messages.toList.mapM fun m => return (m.severity matches .error, ← m.data.toString)
  set before
  return (cost, texts)

end M178A

open Lean in
elab "trial " key:str turn:num _how:ident sides:str e:term : command => do
  let sides := sides.getString.splitOn ","
  let k := turn.getNat % sides.length
  for s in sides.drop k ++ sides.take k do
    let (cost, texts) ← M146.alone (M178A.said s e)
    let texts := texts.map fun (error, text) => Json.mkObj [("error", error), ("text", text)]
    IO.println s!"TRIAL\t{(Json.mkObj [("key", key.getString), ("side", s), ("us", toJson cost.micros), ("beats", toJson cost.beats), ("said", Json.arr texts.toArray)]).compress}"
