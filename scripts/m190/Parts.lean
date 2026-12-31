import Cleap.Bridge.M190Find
import Names

/-! Step M190: where the time goes when the table is asked in the end. `parts KEY e` does the parts of `#m190_find e` once, in their order, and prints the microseconds. What an earlier part left in Lean's caches is there for the later ones, as in the command. Added after the freeze. -/

namespace M190

open Lean Meta Elab
open Cleap.Bridge

def micros {α : Type} (x : MetaM α) : MetaM (Nat × α) := do
  let start ← IO.monoNanosNow
  let r ← x
  return ((← IO.monoNanosNow) / 1000 - start / 1000, r)

elab "parts " key:str e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Command.liftTermElabM do
    let a ← NegShow.ask e NegFind.findCmd
    let (first, _) ← micros (NegFind.problem a)
    let (again, r) ← micros (M190Find.request a)
    let .ok (asked, ws) := r | throwError "nothing is searched"
    let found ← ws.zipIdx.filterMapM fun (w, i) => w.mapM fun w => return (i, ← micros (M178Find.one (fun _ => pure ()) asked NegFind.commandLimits 1 0 i w).run)
    let checks ← found.filterMapM fun
      | (i, _, .ok (.inl l)) => return some (← micros do NegFind.confirms? (← asked.claimPart i l)).1
      | _ => return none
    let (table, _) ← micros (M144Stops.after (fun _ => pure ()) a (.error ⟨.outside .form, .request, []⟩))
    let sum (xs : List Nat) : Nat := xs.foldl (· + ·) 0
    IO.println s!"PARTS\t{(Json.mkObj [("key", key.getString), ("read", toJson first), ("again", toJson again), ("search", toJson (sum (found.map (·.2.1)))), ("check", toJson (sum checks)), ("table", toJson table)]).compress}"

end M190
