import Parent
import Compare

/-!
# The comparison of step M72, private to this directory

An **arm** is one way to show an answer: `today` and `core` as in step M65, both in this process, and `worker`, the search in a process of its own.
A line has the key, the arm, what came of it, microseconds for the whole and for each step, and the message as a hash.

* `m72_client REPEAT KEY ANSWER`: a checked-in request by each arm, in an order that turns with the repeat.
* `m72_system FILE KEY ARM`: a generated system by one arm. Its definitions are made in this very file, so the worker gets them with the job.
* `m72_controls KEY ANSWER`: every fault on this request. Each must end as `expected` says. After it the parent's environment must be as before, no worker may be left, and the
  same request must give the message of `core`.
* `m72_one KEY ARM MILLISECONDS ANSWER`: any request by one arm.
-/

open Lean Meta Elab Command

namespace M72

def arms : List String := ["today", "core", "worker"]

/-- What came of a request, as a word, and the message or the reason. -/
def kind : Result → String × String
  | .shown text => ("shown", text)
  | .failed why => (match why with
      | .tooLarge .. => "tooLarge" | .timeout _ => "timeout" | .exit _ => "exit" | .unable _ => "unable" | .tooLong _ => "tooLong" | .malformed _ => "malformed"
      | .stale => "stale" | .truncated => "truncated" | .unread _ => "unread", why.text)
  | .refused ps => ("refused", ", ".intercalate ps)

def runArm (arm : String) (e : Term) (lim : Limits := {}) : CommandElabM (String × String × String) := do
  match M65.Arm.named arm with
  | some a => M65.runArm a e
  | none =>
    let ((r, t), all) ← M65.clocked fun _ => liftTermElabM (execute e lim)
    let (how, text) := kind r
    return (how, text, s!"{all}\t{t.text}")

def say (i : Nat) (key arm : String) (r : String × String × String) : CommandElabM Unit := do
  let (how, text, times) := r
  IO.println s!"RUN\t{i}\t{M65.line key arm how text times}"
  if how != "shown" then IO.println s!"WHY\t{key}\t{arm}\t{(text.replace "\n" " ").take 300}"

/-- How each fault must end, with a time limit in milliseconds. -/
def expected : List (String × Nat × String) :=
  [("garbage", 20000, "malformed"), ("empty", 20000, "malformed"), ("stale", 20000, "stale"), ("truncated", 20000, "truncated"), ("checksum", 20000, "malformed"),
   ("unlisted", 20000, "malformed"), ("long", 20000, "tooLong"), ("status", 20000, "refused"), ("source", 20000, "refused"), ("sleep", 3000, "timeout"), ("spin", 3000, "timeout"),
   ("memory", 20000, "exit"), ("exit", 20000, "exit"), ("abort", 20000, "exit"), ("overflow", 20000, "exit")]

/-- A worker that is still there. The brackets keep this very search from finding itself. -/
def left : IO Bool := return (← IO.Process.output { cmd := "pgrep", args := #["-f", "[W]ork.lean"] }).exitCode == 0

def controls (key : String) (e : Term) : CommandElabM Unit := do
  let (_, message, _) ← runArm "core" e
  let size := (← getEnv).constants.map₂.toList.length
  for (fault, ms, want) in expected do
    let ((r, _), t) ← M65.clocked fun _ => liftTermElabM (execute e { time := ms } fault)
    let (how, why) := kind r
    IO.println s!"CONTROL\t{key}\t{fault}\t{how}\t{t}\t{why}"
    -- a certificate's or a miss's record has no private numbers, so that this fault leaves another rule there, or nothing changed
    unless how == want || (fault == "source" && how == "shown" && why == message) do throwError "{key}, {fault}: {how}, and not {want}: {why}"
    if ← left then throwError "{fault}: a worker is left"
    unless (← getEnv).constants.map₂.toList.length == size do throwError "{fault}: the environment has changed"
    let ((r, _), t) ← M65.clocked fun _ => liftTermElabM (execute e)
    let (how, text) := kind r
    IO.println s!"AFTER\t{key}\t{fault}\t{how}\t{t}\t{text == message}"
    unless how == "shown" && text == message do throwError "{key}: after {fault} the same request gives: {text}"

syntax "m72_controls " str term : command
elab_rules : command
  | `(m72_controls $key:str $e:term) => controls key.getString e

syntax "m72_client " num str term : command
syntax "m72_system " str str str : command
syntax "m72_one " str str num term : command
elab_rules : command
  | `(m72_client $i:num $key:str $e:term) => do
    let k := i.getNat % 3
    let mut texts := #[]
    for arm in arms.drop k ++ arms.take k do
      let r ← runArm arm e
      say i.getNat key.getString arm r
      if r.1 == "shown" then texts := texts.push r.2.1
    unless texts.all (· == texts[0]!) do throwError "{key.getString}: the arms show different messages"
  | `(m72_system $file:str $key:str $arm:str) => do
    let some w := (← M33.readLines file.getString).find? (fun w => w.case.key == key.getString) | throwError "no such request"
    let e ← liftTermElabM (M65.systemAnswer w)
    say 0 key.getString arm.getString (← runArm arm.getString e { time := 100000 })
  | `(m72_one $key:str $arm:str $ms:num $e:term) => do say 0 key.getString arm.getString (← runArm arm.getString e { time := ms.getNat })

end M72
