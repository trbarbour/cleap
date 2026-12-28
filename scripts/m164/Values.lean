import Cleap.Bridge.M164Value
import Named

/-!
# Step M164: the variant as a command, its answers as data, and what the kernel says of evidence

`measure.py` writes the files that use these commands. The evidence as JSON, its changes and the clock are step M143's, and the reply as data is step M154's.

- `#m164_find e`: `#logic_neg_find`, with step M154's reader for a requested value where the command takes step M143's.
- `m164_typed KEY e`: what the command and the variant say of the request `e`, as data with the evidence.
- `m164_judge KEY [e, …]`: the evidence of each request put to each of them, and changed evidence, with the kernel's verdict.
-/

namespace M164

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind
open M143 (asCommand line direct row fresh changed)

elab "#m164_find " e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do liftTermElabM do (← M164Value.respond (← NegShow.ask e findCmd)).say findCmd

elab "m164_typed " key:str e:term : command => asCommand do
  let a ← NegShow.ask e
  line "TYPED" [("key", key.getString), ("find", ← M154.replied (respond a)), ("plain", ← M154.replied (M164Value.respond a))]

def verdict (s : M154.Subject) (d : Direct) : MetaM String := do
  return match ← confirms? (← M164Value.claim s.target s.known d) with
    | none => "accepted"
    | some .refused => "refused"
    | some w => reprStr w

elab "m164_judge " key:str "[" es:term,* "]" : command => asCommand do
  let mut subjects : Array M154.Subject := #[]
  for e in es.getElems do
    let a ← NegShow.ask e
    let target ← Target.of a
    let known ← target.known
    let some (some (_, rows)) ← read? (Option (Nat × List Con)) (← mkAppM ``M164Value.valueRows #[known.nums, target.body, known.value]) | throwError "no rows: {e}"
    let .ok found ← fresh 1 (M164Value.answer (fun _ => pure ()) a limits).run | throwError "no answer: {e}"
    subjects := subjects.push { target, known, rows, found }
  for s in subjects, i in [0:subjects.size] do
    line "SUBJECT" [("key", key.getString), ("i", toJson i), ("rows", .arr (s.rows.map row).toArray)]
    let others := subjects.toList.zipIdx.filterMap fun (o, j) => if i = j then none else some (s!"from {j}", o.found)
    for (what, d) in ("as found", s.found) :: changed s.found ++ others do
      line "JUDGED" [("key", key.getString), ("i", toJson i), ("what", what), ("evidence", direct d), ("verdict", ← fresh 1 (verdict s d))]

end M164
