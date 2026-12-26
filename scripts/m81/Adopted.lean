import Compare

/-!
# The command as step M81A left it, beside the command before (private to this directory)

`m81_adopted REPEAT KEY ANSWER` runs `#logic_neg_show ANSWER` as it stands, and step M65's copy of the command as it was (`today`), in an order that turns with the repeat. A line has the key,
which of the two, and microseconds for the whole. The two messages must be the same.
-/

open Lean Elab Command

namespace M81

def adopted (e : Term) : CommandElabM (String × Nat) := do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let ((), t) ← M65.clocked fun _ => do elabCommand (← `(#logic_neg_show $e))
  let ms := (← get).messages.toList
  modify fun s => { s with messages := before }
  let some m := ms.head? | throwError "no message"
  if ms.any (·.severity == .error) then throwError "{← m.data.toString}"
  return ((← m.data.toString), t)

syntax "m81_adopted " num str term : command
elab_rules : command
  | `(m81_adopted $i:num $key:str $e:term) => do
    let new : CommandElabM String := do
      let (text, t) ← adopted e
      IO.println s!"RUN\t{i.getNat}\t{key.getString}\tadopted\t{t}"; return text
    let old : CommandElabM String := do
      let ((how, text, _), t) ← M65.clocked fun _ => M65.runArm .today e
      unless how == "shown" do throwError "{key.getString}: {text}"
      IO.println s!"RUN\t{i.getNat}\t{key.getString}\ttoday\t{t}"; return text
    let first ← if i.getNat % 2 == 0 then new else old
    let second ← if i.getNat % 2 == 0 then old else new
    unless first == second do throwError "{key.getString}: two messages:\n{first}\n---\n{second}"

end M81
