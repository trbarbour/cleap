import Cleap.Bridge.NegFind

/-! # A command's time and what it says, for `measure.py` (step LU4). The commands are the library's own. -/

open Lean Elab Command

/-- `lu4_time KEY COMMAND`: one line with the command's microseconds and messages. -/
elab "lu4_time " key:str c:command : command => do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let t0 ← IO.monoNanosNow
  elabCommand c
  let t1 ← IO.monoNanosNow
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  modify fun s => { s with messages := before }
  IO.println s!"TIME\t{(Json.mkObj [("key", key.getString), ("us", toJson ((t1 - t0) / 1000)), ("said", Json.arr texts.toArray)]).compress}"
