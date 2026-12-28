import Named

/-!
# Step M163A: `#logic_neg_find` as it was before it read named sums

`#m163a_before e` is the command, but any result of a query that isn't a plain list of guards goes to the table at once, as before. `measure.py` writes the files that use it.
-/

namespace M163A

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegFind

/-- Whether the request is one that only the new reading is for. -/
def isNew (a : NegShow.Asked) : MetaM Bool := do
  if a.isValue then return false
  let t ← Target.of a
  let k ← t.known
  return (← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value])) == some (some .form)

/-- The reply without the new reading. For a request that isn't new, the test above is made twice. -/
def before (a : NegShow.Asked) : MetaM M144Stops.Reply := do
  if ← withShare 4 (isNew a) then M144Stops.after (fun _ => pure ()) a (.error ⟨.outside .form, .request, []⟩) else respond a

elab "#m163a_before " e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do liftTermElabM do (← before (← NegShow.ask e findCmd)).say findCmd

end M163A
