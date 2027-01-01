import Cleap.Bridge.AddRefRec
import Cleap.Bridge.NegFind

/-!
# One request, as `#logic_neg_find` answers it (step M211A; PROTOCOL.md)

`m211_ask KEY [x] ROUNDS e` runs the command itself, and prints one line of JSON: what it says, and the microseconds of each round. `check.py` puts this file in front of the requests.
-/

open Lean Elab Command
open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M211A

/-- The command's messages, on a new thread with a heartbeat count of its own, and the time. -/
def alone (x : Option Ident) (e : Term) : CommandElabM (String × Nat) := do
  let c ← match x with
    | some x => `(command| #logic_neg_find (changing := $x) $e)
    | none => `(command| #logic_neg_find $e)
  let (ctx, s) := (← read, { ← get with messages := {} })
  let run : CommandElabM (List Message) := do elabCommand c; return (← get).messages.toList
  let t0 ← IO.monoNanosNow
  let got ← IO.ofExcept (← IO.wait (← IO.asTask (((run ctx).run' s).toIO fun e => .userError s!"error at {e.getRef}") (prio := .dedicated)))
  let us := ((← IO.monoNanosNow) - t0) / 1000
  let texts ← got.mapM fun m => m.data.toString
  return ("\n".intercalate texts, us)

elab "m211_ask " key:str x:(ident)? rounds:num e:term : command => do
  let mut said : Option String := none
  let mut times : List Nat := []
  for _ in List.range rounds.getNat do
    let (text, us) ← alone x e
    if let some was := said then unless was = text do throwError "two texts: {was}\n{text}"
    said := some text
    times := us :: times
  IO.println s!"M211\t{(Json.mkObj [("key", key.getString), ("now", toJson said), ("us", toJson times.reverse)]).compress}"

end M211A
