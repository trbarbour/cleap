import Cleap.Bridge.M143Sums
import Cleap.Bridge.M144Stops

/-! # `#logic_neg_find` with sums (M143), equal limits (M145) and both reasons (M144): a trial, not adopted -/

namespace Cleap.Bridge.NegFindAll

open Lean Meta Elab
open Cleap.Bridge.NegFind (Why Direct Target Known)
open Cleap.Bridge.NegShow (Asked Claim)
open Cleap.Bridge.NegTableGen (operandNames)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M144Stops (Watch First Stage Reply within over look after)

/-- One limit for every number: a table, a sum of the rounds, and the last sum. -/
def limits : M92Joint.Limits := { caps := { table := 1024, rounds := 1024, final := 1024 } }

/-- **What the search is asked, and what its answer means.** -/
structure Problem where
  known : Known
  /-- The query, with its result as one plain sum where the requested value needs that. -/
  body : Expr
  names : List String
  rows : List Con
  /-- The statement for the kernel. -/
  claim : Direct → MetaM Claim

/-- The request in rows, or why the search isn't for it. **A requested value whose equation isn't read as it stands, or whose result is no sum, is read once more with the result as one plain sum.** -/
def problem (a : Asked) : MetaM (Except Why Problem) := do
  let t ← Target.of a
  let k ← t.known
  let some w ← NegFind.read? (Option NegFind.Outside) (← mkAppM ``NegFind.outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
  let finish (body rows : Expr) (claim : Direct → MetaM Claim) : MetaM (Except Why Problem) := do
    let some (n, gs) ← NegFind.read? (Nat × List Con) rows | return .error (.unread "guards")
    return .ok ⟨k, body, NegFind.privateNames n (← operandNames a.type.getAppArgs), gs, claim⟩
  match w with
  | none => finish t.body (← mkAppM ``NegFind.rows #[k.nums, t.body, k.value]) fun d => d.claim t k
  | some w =>
    unless a.isValue && (w == .value || w == .form) do return .error (.outside w)
    let body ← mkAppM ``M143Flat.flat #[t.body]
    let some isSum ← NegFind.read? Bool (← mkAppM ``AnyWitness.sumBody #[body]) | return .error (.unread "query")
    unless isSum do return .error (.outside w)
    finish body (← mkAppM ``M143Sums.sumRows #[k.nums, body, k.value]) (M143Sums.claim t k)

/-- **The fast way**, with the stage of each end. -/
def direct (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM Direct := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List M135Miss.Barrier := []) : ExceptT First MetaM α := throwThe First ⟨w, s, bs⟩
  let p ← match ← stage .request (problem a) with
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
      let some m ← check (NegFind.read? (Option Nat) p.known.value) | ended .check (.unread "requested value")
      pure (Direct.no p.names p.rows m D)
    | .yes y =>
      check (watch .check)
      let us := y.reverse
      let some (some r) ← check do NegFind.read? (Option Nat) (← mkAppM ``NegFind.numberOf #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
      pure (Direct.yes p.names us r)
  match ← check do NegFind.confirms? (← p.claim found) with
  | none => return found
  | some w => ended .check w

def reply (a : Asked) (lim : M92Joint.Limits := limits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM Reply := do
  after watch a (← NegFind.withShare part (direct watch a lim).run)

elab "#all_find " e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do (← reply (← NegShow.ask e NegFind.findCmd)).say

end Cleap.Bridge.NegFindAll
