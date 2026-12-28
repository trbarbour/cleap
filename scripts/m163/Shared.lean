import Cleap.Bridge.M163Any
import Named

/-!
# Step M163: the variant as a command, its answers as data, and what the kernel says of evidence

`measure.py` writes the files that use these commands. `#m154_find`, the evidence as JSON, its changes and the clock are step M154's and M143's.

- `#m163_find e`: `#logic_neg_find`, and step M163's reading where that gives up on "any result" because of the query's form.
- `m163_typed KEY e`: what `#logic_neg_find`, step M154's variant and this one say of the request `e`, as data with the evidence.
- `m163_judge KEY [e, …]`: the evidence of each request put to each of them, and changed evidence, with the kernel's verdict.
-/

namespace M163

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind
open M143 (asCommand line direct row fresh changed)

elab "#m163_find " e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do liftTermElabM do (← M163Any.respond (← NegShow.ask e findCmd)).say findCmd

/-- What the fast way finds. -/
def found (a : NegShow.Asked) : MetaM Direct := do
  let .ok d ← fresh 1 (M163Any.answer (fun _ => pure ()) a limits).run | throwError "no answer"
  return d

elab "m163_typed " key:str e:term : command => asCommand do
  let a ← NegShow.ask e
  line "TYPED" [("key", key.getString), ("find", ← M154.replied (respond a)), ("any", ← M154.replied (M154Any.respond a)), ("plan", ← M154.replied (M163Any.respond a))]

def verdict (s : M154.Subject) (d : Direct) : MetaM String := do
  return match ← confirms? (← M163Any.claim s.target s.known d) with
    | none => "accepted"
    | some .refused => "refused"
    | some w => reprStr w

elab "m163_judge " key:str "[" es:term,* "]" : command => asCommand do
  let mut subjects : Array M154.Subject := #[]
  for e in es.getElems do
    let a ← NegShow.ask e
    let target ← Target.of a
    let known ← target.known
    let some (some (_, rows)) ← read? (Option (Nat × List Con)) (← mkAppM ``M163Any.anyRows #[known.nums, target.body]) | throwError "no rows: {e}"
    subjects := subjects.push { target, known, rows, found := ← found a }
  for s in subjects, i in [0:subjects.size] do
    line "SUBJECT" [("key", key.getString), ("i", toJson i), ("rows", .arr (s.rows.map row).toArray)]
    let others := subjects.toList.zipIdx.filterMap fun (o, j) => if i = j then none else some (s!"from {j}", o.found)
    for (what, d) in ("as found", s.found) :: changed s.found ++ others do
      line "JUDGED" [("key", key.getString), ("i", toJson i), ("what", what), ("evidence", direct d), ("verdict", ← fresh 1 (verdict s d))]

end M163
