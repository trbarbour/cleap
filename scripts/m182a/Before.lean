import Cleap.Bridge.NegFind
import Named
import Names

/-!
# Step M182A: `#logic_neg_find` as it was, and requests asked in both ways

- `#m182a_before e`: the command of PR 1481 (589e81e0). `withPart`, `one`, `search`, `answer` and `respond` are its own, word for word. They are here because they call the search, and the command's now has a second one.
- `trial KEY TURN HOW "SIDES" e` has the form of `scripts/m143a/Trial.lean`, so that step's program writes the files. The sides are `before` and `now`. `trial_under LIMIT KEY TURN "SIDES" e` does so with a heartbeat limit.
-/

namespace M182A

open Lean Meta Elab
open Cleap.Bridge
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind hiding answer respond
open Cleap.Bridge.M144Stops (Watch First Stage within over after)
open Cleap.Bridge.M174Divide (look)
open Cleap.Bridge.M178Find (Way Part Question)

/-- `x` with one part in `k` of the heartbeats that the context allows, counted from now. -/
def withPart {α : Type} (k : Nat) (x : MetaM α) : MetaM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := if c.maxHeartbeats = 0 then 0 else max 1 (c.maxHeartbeats / k) }) x

/-- One alternative, by itself: a contradiction that the kernel hasn't seen, or numbers with their result. -/
def one (watch : Watch) (q : Question MetaM) (lim : M92Joint.Limits) (i : Nat) (w : Way) : ExceptT First MetaM (Lacking ⊕ List Nat × Nat) := do
  let ((found, barriers), spent) ← within (fun r => return ⟨.spent r, .search, []⟩) do
    watch .search
    let r := look w.names.length w.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  match found with
  | .stopped why => throwThe First ⟨.stopped why, .search, barriers⟩
  | .no D => return .inl ⟨w.names, w.rows, D⟩
  | .yes y =>
    let us := y.reverse
    let some r ← check do watch .check; q.result us i
      | throwThe First ⟨.unread "result", .check, []⟩
    if let some w ← check do confirms? (← q.claimYes i us r) then throwThe First ⟨w, .check, []⟩
    return .inr (us, r)

/-- **The alternatives in their order**, up to the first one that has what is asked for. -/
def search (watch : Watch) (q : Question MetaM) (lim : M92Joint.Limits) (ws : List Way) : ExceptT First MetaM Choice := do
  let mut parts : List Part := []
  for (w, i) in ws.zipIdx do
    let tried : MetaM (Except First (Lacking ⊕ List Nat × Nat)) := withPart ws.length (one watch q lim i w).run
    match ← (liftM tried : ExceptT First MetaM _) with
    | .ok (.inr (us, r)) => return .yes i ws.length w.names us r
    | .ok (.inl l) => parts := parts ++ [.no l]
    | .error f => parts := parts ++ [.open f]
  let checked (c : MetaM Claim) : MetaM (Option First) := do
    match ← (within (ε := First) (fun r => return ⟨.spent r, .check, []⟩) do watch .check; confirms? (← c)).run with
    | .ok w => return w.map (⟨·, .check, []⟩)
    | .error f => return some f
  -- Contradictions are checked together if there is one for each alternative, and one by one otherwise.
  let nos := parts.filterMap fun | .no l => some l | .open _ => none
  if nos.length = ws.length then
    if let some f ← checked (q.claimNo nos) then throwThe First f
    return q.no nos
  let told ← parts.zipIdx.mapM fun (p, i) => do
    let .no l := p | return p.text q i ws.length
    return ((← checked (q.claimPart i l)).elim p .open).text q i ws.length
  throwThe First ⟨.alternatives told, .search, []⟩

/-- **The fast way**, with the stage of each end. -/
def answer (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM Reply := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List M135Miss.Barrier := []) : ExceptT First MetaM α := throwThe First ⟨w, s, bs⟩
  let (p, claim) ← match ← stage .request (problem a) with
    | .ok (.plain p claim) => pure (p, claim)
    | .ok (.choice t k m ws _) => return .choice (← search watch (m.elim (M178Find.anyResult t k) (M179Find.oneValue t k)) lim ws)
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
  | none => return .direct found
  | some w => ended .check w

/-- **The reply.** The fast way has one part in `part` of the heartbeat limit, and the rest is kept for the table. -/
def respond (a : Asked) (lim : M92Joint.Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM M144Stops.Reply := do
  after watch a (← withShare part (answer watch a lim).run)

elab "#m182a_before " e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do Command.liftTermElabM do (← respond (← NegShow.ask e findCmd)).say findCmd

def side (s : String) (e : Term) : Command.CommandElabM Unit := do
  match s with
  | "now" => Command.elabCommand (← `(command| #logic_neg_find $e))
  | "before" => Command.elabCommand (← `(command| #m182a_before $e))
  | _ => throwError "no side {s}"

/-- What a side says and costs. The state is as before. -/
def said (limit : Option Nat) (s : String) (e : Term) : Command.CommandElabM (M146.Cost × List (Bool × String)) := do
  let before ← get
  modify fun s => { s with messages := {} }
  let run : Command.CommandElabM Unit := try side s e catch x => logException x
  let (_, cost) ← M146.timed (match limit with
    | none => run
    | some k => Command.withScope (fun s => { s with opts := maxHeartbeats.set s.opts k }) run)
  let texts ← (← get).messages.toList.mapM fun m => return (m.severity matches .error, ← m.data.toString)
  set before
  return (cost, texts)

def trial (limit : Option Nat) (key : String) (turn : Nat) (sides : String) (e : Term) : Command.CommandElabM Unit := do
  let sides := sides.splitOn ","
  let k := turn % sides.length
  for s in sides.drop k ++ sides.take k do
    let (cost, texts) ← M146.alone (said limit s e)
    let texts := texts.map fun (error, text) => Json.mkObj [("error", error), ("text", text)]
    IO.println s!"TRIAL\t{(Json.mkObj [("key", key), ("side", s), ("limit", toJson limit), ("us", toJson cost.micros), ("beats", toJson cost.beats), ("said", Json.arr texts.toArray)]).compress}"

end M182A

elab "trial " key:str turn:num _how:ident sides:str e:term : command => M182A.trial none key.getString turn.getNat sides.getString e
elab "trial_under " limit:num key:str turn:num sides:str e:term : command => M182A.trial (some limit.getNat) key.getString turn.getNat sides.getString e
