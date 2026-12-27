import Adopted
import Compare81

/-! `#logic_neg_show` with a clock and a counter of small objects (step M102). Private to this directory. -/

open Lean Elab Command

namespace M102

/-- "tree" for a tree of cases, or else the message's words before the first colon. -/
def kind (text : String) : String :=
  if (text.splitOn "every case is refuted").length > 1 then "tree" else (text.splitOn ":").head!

/-- `m102_client REPEAT KEY ANSWER`: two lines. `command` is `#logic_neg_show` as it stands: microseconds for the whole, thousands of small objects, the message as a hash and its kind.
`parts` is step M81's copy of the same route: microseconds for the whole, then elaborating, reading, finding evidence, building the statement, the kernel, and reading all again. -/
syntax "m102_client " num str term : command
elab_rules : command
  | `(m102_client $i:num $key:str $e:term) => do
    let head := s!"RUN\t{i.getNat}\t{key.getString}"
    let command : CommandElabM String := do
      let h ← IO.getNumHeartbeats
      let (text, t) ← M81.adopted e
      IO.println s!"{head}\tcommand\t{t}\t{((← IO.getNumHeartbeats) - h) / 1000}\t{text.hash}\t{kind text}"; return text
    let parts : CommandElabM String := do
      let (how, text, times, _) ← M81.runArm "shown" e
      unless how == "shown" do throwError "{key.getString}: {text}"
      IO.println s!"{head}\tparts\t{times}\t{text.hash}"; return text
    let first ← if i.getNat % 2 == 0 then command else parts
    let second ← if i.getNat % 2 == 0 then parts else command
    unless first == second do throwError "{key.getString}: two messages"

end M102
