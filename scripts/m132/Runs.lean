import Cleap.Bridge.M132Tests

/-!
Step M132: the 46 requests of `scripts/m116/Runs.lean`, by the command and by both policies. PROTOCOL.md says what is compared. A line for each request, setting and way. It fails if a claim does. The lines go to the file `$M132_OUT`, and summary.py reads them.
-/
open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Client Cleap.Bridge.M116Tests Cleap.Bridge.M132Policy

namespace Cleap.M132Runs

/-! ## The requests, as in step M116 -/

/-- The divided number at the public number `k`. -/
def part (k : Nat) : Int := ((k + 1999) / 2000 : Nat)
def right (k : Nat) : Derivation := by_ (part k)
def first (k : Nat) : Derivation := by_ (part k + 1)
def second (k : Nat) : Derivation := { right k with lines := (right k).lines.set 1 ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * part k - 1998)⟩ }
def ending (k : Nat) : Derivation := { right k with last := .line 0 }

/-- What is true of a request: the evidence is right, or how the text of the reason must start. -/
inductive Truth where
  | right
  | reason (text : String)

structure Case where
  tag : String
  ans : Term
  by_ : Term
  truth : Truth

def cases : CommandElabM (List Case) := do
  let boxes (k : Nat) : CommandElabM Term := `((boxes.replyAny (Request.any (boxes.input 5 $(quote k))) runBoxes))
  let mut out := []
  for k in [1, 401, 701, 1301, 2001, 3301, 5001, 7001] do
    let n : Term := quote k
    out := out ++ [⟨s!"right-{k}", ← boxes k, ← `(.guards (right $n)), .right⟩, ⟨s!"first-{k}", ← boxes k, ← `(.guards (first $n)), .reason "line 0 is the first"⟩,
      ⟨s!"second-{k}", ← boxes k, ← `(.guards (second $n)), .reason "line 1 is the first"⟩, ⟨s!"end-{k}", ← boxes k, ← `(.guards (ending $n)), .reason "every line follows, and the end"⟩,
      ⟨s!"absent-{k}", ← `((boxesBare.replyAny (Request.any (boxesBare.input 5 $n)) runBare)), ← `(.guards (right $n)), .reason "the table doesn't have the rule"⟩]
  for n in [100, 250, 400] do
    out := out ++ [⟨s!"chain-{n}", ← boxes 1, ← `(.guards (long $(quote n))), .right⟩,
      ⟨s!"chainbad-{n}", ← boxes 1, ← `(.guards (long $(quote n) (some $(quote (n - 1))))), .reason s!"line {n - 1} is the first"⟩]
  return out

/-! ## One run -/

/-- The group of an answer. `WRONG` is a claim that isn't true. -/
def group (t : Truth) : Answer Unit → String
  | .accepted _ => match t with | .right => "accepted" | _ => "WRONG"
  | .proved why => reason "proved" why.text
  | .read why => reason "read" why.text
  | .unexplained _ => match t with | .right => "WRONG" | _ => "unexplained"
  | .undecided _ => "undecided"
where reason (ok text : String) : String := match t with
  | .right => "WRONG"
  | .reason s => if s.isPrefixOf text then ok else "WRONG"

/-- What a run leaves: each new declaration with its type and value, and each extension's new entries. -/
def left (before : E8Rollback.Exported) : CommandElabM UInt64 := do
  let (ds, es) := E8Rollback.gained before (← E8Rollback.exported)
  let env ← getEnv
  return hash (ds.map fun n => (n, (env.find? n).map fun c => (c.type.hash, (Cleap.Meta.valueOrProof? c).elim 0 (·.hash))), es)

/-- One run in a state of its own: the group, the microseconds and what is left. -/
def once (before : E8Rollback.Exported) (x : CommandElabM String) : CommandElabM (String × Nat × UInt64) := fun ctx s => do
  let own ← ST.mkRef (← s.get)
  let start ← IO.monoNanosNow
  let g ← x ctx own
  let us := ((← IO.monoNanosNow) - start) / 1000
  return (g, us, ← left before ctx own)

/-- The command itself. -/
def command (c : Case) : CommandElabM String := do
  let cmd ← `(#logic_neg_confirm $(c.ans) by $(c.by_) as $(mkIdent `m132run))
  match ← caught (M19Confirm.elabLogicNegConfirm cmd) with
  | .ok () => return group c.truth (.accepted ())
  | .error e =>
    let said ← e.toMessageData.toString
    match said.splitOn "this evidence is refused: " with
    | [_, r] => return match c.truth with | .reason s => if s.isPrefixOf r then "reason" else "WRONG" | .right => "WRONG"
    | _ => return if (said.splitOn "maximum recursion depth").length > 1 || (said.splitOn "timeout").length > 1 then "limit" else "other"

/-- A policy, from the same syntax. -/
def policy (p : Policy) (l : M116Stops.Limits) (c : Case) : CommandElabM String :=
  Cleap.Meta.Atomic.atomically do liftTermElabM do
    let r ← M19Confirm.readAsked c.ans
    let w ← Term.elabTermEnsuringType c.by_ (mkConst ``Evidence)
    Term.synthesizeSyntheticMVarsNoPostponing
    return group c.truth (← confirm p { limits := l } r (← instantiateMVars w) (r.query ++ `m132run))

elab "#m132_runs" : command => do
  let settings : List (String × M116Stops.Limits) := [("usual", {}), ("read20", { read := ⟨20000, 200000⟩ }), ("both40", { read := ⟨40000, 200000⟩, reason := ⟨40000, 200000⟩ })]
  let ways : List (String × String × (Case → CommandElabM String)) := ("command", "usual", command) :: settings.flatMap fun (n, l) => [("every", n, policy .every l), ("recovered", n, policy .recovered l)]
  let before ← E8Rollback.exported
  -- Lean keeps what a command prints until it ends, so the lines go to a file of their own.
  let some path ← IO.getEnv "M132_OUT" | throwError "M132_OUT isn't set"
  let out ← IO.FS.Handle.mk path .write
  let mut bad := 0
  for c in ← cases do
    let mut seen : Array (List (String × Nat × UInt64)) := ways.toArray.map fun _ => []
    for round in [0:4] do
      for i in [0:ways.length] do
        let j := (i + round) % ways.length
        let r ← once before (ways[j]!.2.2 c)
        seen := seen.modify j (r :: ·)
    let model := (seen[0]!.head!).2.2
    for j in [0:ways.length] do
      let runs := seen[j]!.reverse
      let g := runs.head!.1
      -- The first run counts for the answer and not for the time.
      let ts := (runs.drop 1).map (·.2.1) |>.mergeSort
      let mut faults := []
      if runs.any (·.1 == "WRONG") then faults := faults ++ ["wrong claim"]
      if runs.any (·.1 != g) then faults := faults ++ ["answers differ"]
      if g == "accepted" && runs.any (·.2.2 != model) then faults := faults ++ ["leaves something else"]
      if g != "accepted" && j > 0 && runs.any (·.2.2 != hash (([] : List (Name × Option (UInt64 × UInt64))), ([] : List (Name × Nat × Nat)))) then faults := faults ++ ["a refusal leaves something"]
      bad := bad + faults.length
      let (way, setting, _) := ways[j]!
      out.putStrLn ("\t".intercalate (["run", c.tag, way, setting, g] ++ ts.map toString ++ [if faults.isEmpty then "ok" else ", ".intercalate faults]))
      out.flush
  if bad > 0 then throwError "{bad} claims failed"

#m132_runs

end Cleap.M132Runs
