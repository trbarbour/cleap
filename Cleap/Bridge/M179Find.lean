import Cleap.Bridge.M179Ways
import Cleap.Bridge.NegFind

/-!
# Cleap.Bridge.M179Find: asking a query with choices for one value (step M179)

doc/TASK-LEAN-AFTER-1379.md M179; doc/reports/REPORT-M179.md. `#m179_find e` is `#logic_neg_find e`, but where a value is requested of a query with a choice between sums. For that request the command has the table only.

* **Each alternative is searched by itself**, as step M178A does for any result: its guards' rows, and the two rows of the value (step M170). The limits are the command's, and each alternative has an equal part of the heartbeats.
* The first alternative with the value is the reply, and the kernel checks it on the whole query (`M179Ways.shows`).
* **"This value is excluded" is said only with evidence against every alternative** (`M179Ways.excludes`).
* Otherwise the message has what became of each alternative, and the query's table is asked.

Every other request goes to `NegFind.answer`, as it is. Experimental: the public command doesn't use this.
-/

namespace Cleap.Bridge.M179Find

open Lean Meta Elab
open Cleap.Source (Ctx Ty Tm)
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.NegFind (Target Known Why Lacking alternativeText conflictText read? confirms?)
open Cleap.Bridge.M144Stops (First Watch within over)
open Cleap.Bridge.M174Divide (look)
open Cleap.Bridge.M178Ways (ways count)
open Cleap.Bridge.M178Find (Way maxWays names withPart)

/-! ## The request -/

/-- The unknowns of each alternative, with the rows of its guards and of the value. `none` for one that step M170 doesn't read. -/
def rows {Γ : Ctx} {a : Ty} (ns : Nums Γ) (e : Tm Γ a) (m : Option Nat) : List (Option (Nat × List Con)) := (ways e).map fun b => M170Value.valueRows ns b m

/-- **The alternatives of a query with choices and the requested number**, or why they aren't searched. -/
def alternatives (k : Known) (body : Expr) (args : Array Expr) : MetaM (Except Why (Nat × List Way)) := do
  let some n ← read? Nat (← mkAppM ``count #[body]) | return .error (.unread "query")
  if n ≤ 1 then return .error (.outside .form)
  if n > maxWays then return .error (.many n)
  let some (some m) ← read? (Option Nat) k.value | return .error (.unread "requested value")
  let some rs ← read? (List (Option (Nat × List Con))) (← mkAppM ``rows #[k.nums, body, k.value]) | return .error (.unread "guards")
  let some rs := rs.mapM id | return .error (.outside .form)
  return .ok (m, (← names (rs.map (·.1)) args).zipWith (fun xs (_, gs) => ⟨xs, gs⟩) rs)

/-! ## What the kernel is asked -/

def claimYes (t : Target) (k : Known) (i : Nat) (us : List Nat) (r : Nat) : MetaM Claim := do
  let args := #[mkRawNatLit i, toExpr us, mkRawNatLit r]
  M178Find.prove k ``M179Ways.shows_sound (← mkAppM ``M179Ways.shows (#[k.nums, t.body, k.value] ++ args)) (← mkAppM ``M179Ways.Shown (#[t.input, t.body, t.ask] ++ args))

/-- About alternative `i` only. -/
def claimPart (t : Target) (k : Known) (r i : Nat) (l : Lacking) : MetaM Claim := do
  let args := #[mkRawNatLit r, mkRawNatLit i, mkRawNatLit l.names.length, toExpr l.rows]
  M178Find.prove k ``M179Ways.lacks_sound (← mkAppM ``M179Ways.lacks (#[k.nums, t.body, k.value] ++ args.push (toExpr l.why))) (← mkAppM ``M179Ways.Without (#[t.input, t.body, t.ask] ++ args))

def claimNo (t : Target) (k : Known) (r : Nat) (ls : List Lacking) : MetaM Claim := do
  let args := #[mkRawNatLit r, toExpr (ls.map fun l => (l.names.length, l.rows))]
  M178Find.prove k ``M179Ways.excludes_sound (← mkAppM ``M179Ways.excludes (#[k.nums, t.body, k.value] ++ args.push (toExpr (ls.map (·.why))))) (← mkAppM ``M179Ways.Excluded (#[t.input, t.body, t.ask] ++ args))

/-! ## The reply -/

/-- **An answer that the kernel accepted**, about the requested number `m`. -/
inductive Answer where
  /-- Alternative `i` in `k`, counted from 0, has it. -/
  | yes (i k : Nat) (names : List String) (us : List Nat) (m : Nat)
  /-- None has it, in the order of the query. -/
  | no (m : Nat) (all : List Lacking)

/-- The guards that can't hold together, and the parts of the value's equation. -/
def lackingText (m : Nat) (l : Lacking) : String := conflictText l.names l.rows (some m) l.why

def Answer.text : Answer → String
  | .yes i k names us m => (NegFind.Choice.yes i k names us m).text
  | .no m ls =>
    let each := ls.zipIdx.map fun (l, i) => s!"{alternativeText i ls.length}, since these can't hold together:\n{lackingText m l}"
    s!"this value is excluded, since no alternative has it:\n{"\n".intercalate each}\n{NegFind.checkedText}"

/-- What became of an alternative that hasn't shown the value. `open` is one of which nothing is known. -/
inductive Part where
  | no (l : Lacking)
  | open (why : First)

def Part.text (m i k : Nat) : Part → String
  | .no l => s!"{alternativeText i k} hasn't this value, since these can't hold together (checked by the kernel):\n{lackingText m l}"
  | .open f => s!"{alternativeText i k} is open, since {f.text}"

/-! ## The search -/

/-- One alternative, by itself: a contradiction that the kernel hasn't seen, or numbers at which the kernel accepts the value. -/
def one (watch : Watch) (t : Target) (k : Known) (lim : M92Joint.Limits) (m i : Nat) (w : Way) : ExceptT First MetaM (Lacking ⊕ List Nat) := do
  let ((found, barriers), spent) ← within (fun r => return ⟨.spent r, .search, []⟩) do
    watch .search
    let r := look w.names.length w.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  match found with
  | .stopped why => throwThe First ⟨.stopped why, .search, barriers⟩
  | .no D => return .inl ⟨w.names, w.rows, D⟩
  | .yes y =>
    -- The value's two rows hold at `y`, so the result there is `m`. The kernel computes it again.
    let us := y.reverse
    if let some w ← check do watch .check; confirms? (← claimYes t k i us m) then throwThe First ⟨w, .check, []⟩
    return .inr us

/-- **The alternatives in their order**, up to the first one that has the value. -/
def search (watch : Watch) (t : Target) (k : Known) (lim : M92Joint.Limits) (m : Nat) (ws : List Way) : ExceptT First MetaM Answer := do
  let mut parts : List Part := []
  for (w, i) in ws.zipIdx do
    let tried : MetaM (Except First (Lacking ⊕ List Nat)) := withPart ws.length (one watch t k lim m i w).run
    match ← (liftM tried : ExceptT First MetaM _) with
    | .ok (.inr us) => return .yes i ws.length w.names us m
    | .ok (.inl l) => parts := parts ++ [.no l]
    | .error f => parts := parts ++ [.open f]
  let checked (c : MetaM Claim) : MetaM (Option First) := do
    match ← (within (ε := First) (fun r => return ⟨.spent r, .check, []⟩) do watch .check; confirms? (← c)).run with
    | .ok w => return w.map (⟨·, .check, []⟩)
    | .error f => return some f
  let nos := parts.filterMap fun | .no l => some l | .open _ => none
  if nos.length = ws.length then
    if let some f ← checked (claimNo t k m nos) then throwThe First f
    return .no m nos
  let told ← parts.zipIdx.mapM fun (p, i) => do
    let .no l := p | return p.text m i ws.length
    return ((← checked (claimPart t k m i l)).elim p .open).text m i ws.length
  throwThe First ⟨.alternatives told, .search, []⟩

/-- **The fast way**: the command's own, and after it the alternatives where a value is requested of a query that the command doesn't read. The request is read a second time then, so an adoption can only be faster. -/
def answer (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM (NegFind.Reply ⊕ Answer) := do
  let first : MetaM (Except First NegFind.Reply) := (NegFind.answer watch a lim).run
  match ← (liftM first : ExceptT First MetaM _) with
  | .ok r => return .inl r
  | .error f =>
    unless a.isValue && f.why matches .outside .form do throwThe First f
    let (t, k, r) ← within (fun r => return ⟨.spent r, .request, []⟩) do
      watch .request
      let t ← Target.of a
      let k ← t.known
      return (t, k, ← alternatives k t.body a.type.getAppArgs)
    match r with
    | .ok (m, ws) => return .inr (← search watch t k lim m ws)
    | .error w => throwThe First ⟨w, .request, []⟩

/-- The command's reply, or an answer of this step. -/
inductive Reply where
  | value (c : Answer)
  | other (r : M144Stops.Reply)

def Reply.text : Reply → String
  | .value c => c.text
  | .other r => r.text

/-- **The reply.** As in `#logic_neg_find`, the fast way has one part in `part` of the heartbeat limit, and the rest is kept for the table. -/
def respond (a : Asked) (lim : M92Joint.Limits := NegFind.commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM Reply := do
  match ← NegFind.withShare part (answer watch a lim).run with
  | .ok (.inr c) => return .value c
  | .ok (.inl r) => return .other (.done r)
  | .error f => return .other (← M144Stops.after watch a (.error f))

def findCmd : Name := .mkSimple "#m179_find"

/-- `#m179_find e`: `#logic_neg_find e`, which also searches the alternatives of a query with choices for a requested value. Experimental (step M179). -/
syntax (name := m179Find) "#m179_find " term : command

@[command_elab m179Find] def elabM179Find : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      match ← respond (← NegShow.ask ⟨stx[1]⟩ findCmd) with
      | .value c => logInfo c.text
      | .other r => r.say findCmd

end Cleap.Bridge.M179Find
