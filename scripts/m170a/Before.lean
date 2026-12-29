import Cleap.Bridge.M143Sums
import Cleap.Bridge.NegFind
import Named
import Names

/-!
# Step M170A: `#logic_neg_find` as it was, and step M143A's recorded requests asked in both ways

- `#m170a_before e`: the command of main 63e52f28 (#1395). `problem`, `answer` and `respond` are its own, word for word. The search is `M144Stops.look`, without a division of the rows.
- `trial KEY TURN HOW "SIDES" e` has the form of `scripts/m143a/Trial.lean`, so that step's program writes the files. The sides are `before` and `now`.
-/

namespace M170A

open Lean Meta Elab
open Cleap.Bridge
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.NegTableGen (operandNames)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind
open Cleap.Bridge.M144Stops (Watch First Stage within over look after)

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

elab "#m170a_before " e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do Command.liftTermElabM do (← respond (← NegShow.ask e findCmd)).say findCmd

def side (s : String) (e : Term) : Command.CommandElabM Unit := do
  match s with
  | "now" => Command.elabCommand (← `(command| #logic_neg_find $e))
  | "before" => Command.elabCommand (← `(command| #m170a_before $e))
  | _ => throwError "no side {s}"

/-- What a side says and costs. The state is as before. -/
def said (s : String) (e : Term) : Command.CommandElabM (M146.Cost × List (Bool × String)) := do
  let before ← get
  modify fun s => { s with messages := {} }
  let (_, cost) ← M146.timed (try side s e catch x => logException x)
  let texts ← (← get).messages.toList.mapM fun m => return (m.severity matches .error, ← m.data.toString)
  set before
  return (cost, texts)

end M170A

open Lean in
elab "trial " key:str turn:num _how:ident sides:str e:term : command => do
  let sides := sides.getString.splitOn ","
  let k := turn.getNat % sides.length
  for s in sides.drop k ++ sides.take k do
    let (cost, texts) ← M146.alone (M170A.said s e)
    let texts := texts.map fun (error, text) => Json.mkObj [("error", error), ("text", text)]
    IO.println s!"TRIAL\t{(Json.mkObj [("key", key.getString), ("side", s), ("us", toJson cost.micros), ("beats", toJson cost.beats), ("said", Json.arr texts.toArray)]).compress}"
