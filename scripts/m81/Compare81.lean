import Shown
import Compare

/-!
# The comparison of step M81, private to this directory

The arms `today`, `exact` and `core` are step M65's. `shown` is this step's (`Shown.lean`). A line has the key, the arm, what came of it, microseconds for the whole and for each step, the
message as a hash, and for `shown` how the record was confirmed.

* `m81_client REPEAT KEY ANSWER`: a checked-in request by each arm, in an order that turns with the repeat.
* `m81_system FILE KEY ARM`: a generated system by one arm.
* `m81_spoil KEY ANSWER`: the same request with one part of the record changed, each with the evidence that the right record gets.
-/

open Lean Meta Elab Command
open Cleap.Bridge.NegTable

namespace M81

def arms : List String := ["today", "exact", "core", "shown"]

def runArm (arm : String) (e : Term) : CommandElabM (String × String × String × String) := do
  match M65.Arm.named arm with
  | some a => let (how, text, times) ← M65.runArm a e; return (how, text, times, "-")
  | none =>
    let ((r, path, t), all) ← M65.clocked fun _ => liftTermElabM (execute e)
    let (how, text) ← match r with
      | .shown text => pure ("shown", text)
      | .unread why => pure ("unread", ← why.toString)
      | .refused ps why => pure ("refused", s!"{", ".intercalate ps}: {← why.toString}")
    return (how, text, s!"{all}\t{t.text}", path.name)

def say (i : Nat) (key arm : String) (e : Term) : CommandElabM (String × String) := do
  let (how, text, times, path) ← runArm arm e
  IO.println s!"RUN\t{i}\t{M65.line key arm how text times}\t{path}"
  if how != "shown" then IO.println s!"WHY\t{key}\t{arm}\t{(text.replace "\n" " ").take 300}"
  return (how, text)

syntax "m81_client " num str term : command
syntax "m81_system " str str str : command
syntax "m81_spoil " str term : command
elab_rules : command
  | `(m81_client $i:num $key:str $e:term) => do
    let k := i.getNat % 4
    let mut texts := #[]
    for arm in arms.drop k ++ arms.take k do
      let (how, text) ← say i.getNat key.getString arm e
      if how == "shown" then texts := texts.push text
    unless texts.all (· == texts[0]!) do throwError "{key.getString}: the arms show different messages:\n{"\n---\n".intercalate texts.toList}"
  | `(m81_system $file:str $key:str $arm:str) => do
    let some w := (← M33.readLines file.getString).find? (fun w => w.case.key == key.getString) | throwError "no such request"
    discard <| say 0 key.getString arm.getString (← liftTermElabM (M65.systemAnswer w))
  | `(m81_spoil $key:str $e:term) => do
    let lines ← liftTermElabM <| M65.reading do
      let (a, ty, isValue) ← M65.answer e
      let (_, _, r, _) ← M65.readRecord a isValue
      let (_, q, req) := asked ty
      let (w, _) ← fractions (← mkAppM ``Inp.env #[← mkAppM (if isValue then ``Request.input else ``AnyRequest.input) #[req]]) (← mkAppM ``NegQuery.body #[q])
      let made := (M65.Spoil.all.map fun s => let (lit, changed) := r.spoiled s; (s.name, lit, changed)) ++
        ((← M65.others a r).map fun (k, lit) => (s!"true: {k}", lit, true)) ++ [("no", (r.spoiled .no).1, false)]
      made.filterMapM fun (part, lit, changed) => do
        if !changed && part != "no" then return none
        let named := !(lit.getAppArgs.back!.isAppOf ``Option.none)
        -- a record that names a rule left out is confirmed by the whole equation only
        let (p, h) ← if named then M65.confirmation .exact a lit isValue else confirmation a ty lit isValue w
        let ok := (← M65.kernelAccepts p h) matches .ok _
        if ok == changed then throwError "{key.getString}: {part}: {if ok then "accepted" else "refused"}"
        return some s!"SPOIL\t{key.getString}\t{part}\t{if named then "whole" else "evidence"}\t{if ok then "accepted" else "refused"}"
    for x in lines do IO.println x

end M81
