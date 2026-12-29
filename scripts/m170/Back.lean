import Cleap.Bridge.M170Value
import Named

/-!
# Step M170: the variants as commands, their answers as data, and what the kernel says of evidence

`measure.py` writes the files that use these commands. The evidence as JSON, its changes and the clock are step M143's, and the reply as data is step M154's.

- `#m170_fallback e`, `#m170_second e`, `#m170_every e`: `#logic_neg_find`, with step M170's reader in the place of that name.
- `m170_typed KEY e`: what the command and the three variants say of the request `e`, as data with the evidence.
- `m170_judge KEY [e, …]`: the evidence of each request put to each of them, and changed evidence, with the kernel's verdict.
-/

namespace M170

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind
open Cleap.Bridge.M170Value (Place)
open M143 (asCommand line direct row fresh changed)

def run (place : Place) (e : Term) : CommandElabM Unit :=
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do liftTermElabM do (← M170Value.respond place (← NegShow.ask e findCmd)).say findCmd

elab "#m170_fallback " e:term : command => run .fallback e
elab "#m170_second " e:term : command => run .second e
elab "#m170_every " e:term : command => run .every e

elab "m170_typed " key:str e:term : command => asCommand do
  let a ← NegShow.ask e
  line "TYPED" [("key", key.getString), ("find", ← M154.replied (respond a)), ("fallback", ← M154.replied (M170Value.respond .fallback a)), ("second", ← M154.replied (M170Value.respond .second a)),
    ("every", ← M154.replied (M170Value.respond .every a))]

def verdict (s : M154.Subject) (d : Direct) : MetaM String := do
  return match ← confirms? (← M170Value.claim s.target s.known d) with
    | none => "accepted"
    | some .refused => "refused"
    | some w => reprStr w

elab "m170_judge " key:str "[" es:term,* "]" : command => asCommand do
  let mut subjects : Array M154.Subject := #[]
  for e in es.getElems do
    let a ← NegShow.ask e
    let target ← Target.of a
    let known ← target.known
    let some (some (_, rows)) ← read? (Option (Nat × List Con)) (← mkAppM ``M170Value.valueRows #[known.nums, target.body, known.value]) | throwError "no rows: {e}"
    let .ok found ← fresh 1 (M170Value.answer .every (fun _ => pure ()) a commandLimits).run | throwError "no answer: {e}"
    subjects := subjects.push { target, known, rows, found }
  for s in subjects, i in [0:subjects.size] do
    line "SUBJECT" [("key", key.getString), ("i", toJson i), ("rows", .arr (s.rows.map row).toArray)]
    let others := subjects.toList.zipIdx.filterMap fun (o, j) => if i = j then none else some (s!"from {j}", o.found)
    for (what, d) in ("as found", s.found) :: changed s.found ++ others do
      line "JUDGED" [("key", key.getString), ("i", toJson i), ("what", what), ("evidence", direct d), ("verdict", ← fresh 1 (verdict s d))]

end M170
