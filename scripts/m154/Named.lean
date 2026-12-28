import Cleap.Bridge.M154Any
import Sums

/-!
# Step M154: the variant as a command, its answers as data, and what the kernel says of evidence

`measure.py` writes the files that use these commands. The evidence as JSON, its changes and the clock are step M143's (`scripts/m143/Sums.lean`).

- `#m154_find e`: `#logic_neg_find`, and step M154's reading where that gives up on "any result" because of the query's form.
- `m154_typed KEY e`: what the table, `#logic_neg_find` and the variant say of the request `e`, as data with the evidence.
- `m154_judge KEY [e, …]`: the evidence of each request put to each of them, and changed evidence, with the kernel's verdict. `measure.py` works out by itself what the verdict should be.
-/

namespace M154

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind
open M143 (asCommand line direct row orLimit fresh table recorded replied changed)

elab "#m154_find " e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do logInfo (← liftTermElabM do return (← M154Any.reply (← NegShow.ask e))
    |>.text)

elab "m154_typed " key:str e:term : command => asCommand do
  let a ← NegShow.ask e
  let slow ← match ← orLimit (fresh 1 (table a)) with
    | .ok r => pure (toJson (recorded r))
    | .error w => pure (toJson ("limit", w))
  line "TYPED" [("key", key.getString), ("show", slow), ("find", ← replied (reply a)), ("any", ← replied (M154Any.reply a))]

structure Subject where
  target : Target
  known : Known
  rows : List Con
  found : Direct

def verdict (s : Subject) (d : Direct) : MetaM String := do
  return match ← confirms? (← M154Any.claim s.target s.known d) with
    | none => "accepted"
    | some .refused => "refused"
    | some w => reprStr w

elab "m154_judge " key:str "[" es:term,* "]" : command => asCommand do
  let mut subjects : Array Subject := #[]
  for e in es.getElems do
    let a ← NegShow.ask e
    let target ← Target.of a
    let known ← target.known
    let some (some (_, rows)) ← read? (Option (Nat × List Con)) (← mkAppM ``M154Any.anyRows #[known.nums, target.body]) | throwError "no rows: {e}"
    let .ok found ← fresh 1 (M154Any.any a (.outside .form)) | throwError "no answer: {e}"
    subjects := subjects.push { target, known, rows, found }
  for s in subjects, i in [0:subjects.size] do
    line "SUBJECT" [("key", key.getString), ("i", toJson i), ("rows", .arr (s.rows.map row).toArray)]
    let others := subjects.toList.zipIdx.filterMap fun (o, j) => if i = j then none else some (s!"from {j}", o.found)
    for (what, d) in ("as found", s.found) :: changed s.found ++ others do
      line "JUDGED" [("key", key.getString), ("i", toJson i), ("what", what), ("evidence", direct d), ("verdict", ← fresh 1 (verdict s d))]

end M154
