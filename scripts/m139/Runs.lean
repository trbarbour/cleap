import Cleap.Bridge.M139Tests

/-!
Step M139: the 46 requests of step M116 and twelve whose check stops, by the command and by the three routes. PROTOCOL.md says what is compared. A line for each request and way. It fails if a claim does. The lines go to the file `$M139_OUT`, and summary.py reads them.
-/
open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegTable Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Client Cleap.Bridge.M116Tests Cleap.Bridge.M139Stop
open Cleap.Bridge.M132Policy (Answer)

namespace Cleap.M139Runs

/-! ## The requests, as in step M116 -/

/-- The divided number at the public number `k`. -/
def part (k : Nat) : Int := ((k + 1999) / 2000 : Nat)
def right (k : Nat) : Derivation := by_ (part k)
def first (k : Nat) : Derivation := by_ (part k + 1)
def second (k : Nat) : Derivation := { right k with lines := (right k).lines.set 1 ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * part k - 1998)⟩ }
/-- As `long`, for the public number `k`: `n` copies of the guard and the two lines of `by_`. Line `bad` is wrong, if there is one. -/
def longAt (n k : Nat) (bad : Option Nat := none) : Derivation :=
  ⟨((List.range n).map fun i => ⟨.sum [(1, if i = 0 then .row 1 else .line (i - 1))], ([2000, 2000, -2000], if bad = some i then k + 1 else k)⟩) ++
    [⟨.div 2000 (.line (n - 1)), ([1, 1, -1], part k)⟩, ⟨.sum [(2000, .line n), (1, .row 2)], ([0, 0, 0], 2000 * part k - 1999)⟩], .line (n + 1)⟩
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
  -- The check of these stops at the usual depth.
  for k in [20001, 1000000001] do
    let n : Term := quote k
    out := out ++ [⟨s!"right-{k}", ← boxes k, ← `(.guards (right $n)), .right⟩, ⟨s!"first-{k}", ← boxes k, ← `(.guards (first $n)), .reason "line 0 is the first"⟩,
      ⟨s!"second-{k}", ← boxes k, ← `(.guards (second $n)), .reason "line 1 is the first"⟩, ⟨s!"end-{k}", ← boxes k, ← `(.guards (ending $n)), .reason "every line follows, and the end"⟩]
  for n in [50, 100] do
    out := out ++ [⟨s!"stopbad-{n}", ← boxes 5001, ← `(.guards (longAt $(quote n) 5001 (some $(quote (n - 1))))), .reason s!"line {n - 1} is the first"⟩]
  let odd ← `((oddSame.reply (Request.make oddSame.input (.ofNat 20001) ((isTotal_iff _).mpr (.ofNat 20001))) runSame))
  out := out ++ [⟨"stop-chain-100", ← boxes 5001, ← `(.guards (longAt 100 5001)), .right⟩, ⟨"stop-value", odd, ← `(.value ⟨[⟨.sum [(1, .row 2)], ([0, 0, 0], 7)⟩], .line 0⟩), .reason "line 0 is the first"⟩]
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
  let cmd ← `(#logic_neg_confirm $(c.ans) by $(c.by_) as $(mkIdent `m139run))
  match ← caught (M19Confirm.elabLogicNegConfirm cmd) with
  | .ok () => return group c.truth (.accepted ())
  | .error e =>
    let said ← e.toMessageData.toString
    if let [_, r] := said.splitOn "this evidence is refused: " then
      return match c.truth with | .reason s => if s.isPrefixOf r then "read" else "WRONG" | .right => "WRONG"
    if (said.splitOn "refused, but the reason can't be read").length > 1 then return match c.truth with | .right => "WRONG" | _ => "unexplained"
    return if (said.splitOn "The check stopped at ").length > 1 then "undecided" else "other"

/-- A route, from the same syntax. -/
def route (x : Route) (c : Case) : CommandElabM String :=
  Cleap.Meta.Atomic.atomically do liftTermElabM do
    let r ← M19Confirm.readAsked c.ans
    let w ← Term.elabTermEnsuringType c.by_ (mkConst ``Evidence)
    Term.synthesizeSyntheticMVarsNoPostponing
    return group c.truth (← confirm x {} r (← instantiateMVars w) (r.query ++ `m139run))

elab "#m139_runs" : command => do
  let ways : List (String × (Case → CommandElabM String)) := [("command", command), ("raw", route .raw), ("whole", route .whole), ("linked", route .linked)]
  let before ← E8Rollback.exported
  -- Lean keeps what a command prints until it ends, so the lines go to a file of their own.
  let some path ← IO.getEnv "M139_OUT" | throwError "M139_OUT isn't set"
  let out ← IO.FS.Handle.mk path .write
  let mut bad := 0
  -- `ONLY` keeps the requests whose tag starts so.
  let only := (← IO.getEnv "ONLY").getD ""
  for c in (← cases).filter (only.isPrefixOf ·.tag) do
    let mut seen : Array (List (String × Nat × UInt64)) := ways.toArray.map fun _ => []
    for round in [0:4] do
      for i in [0:ways.length] do
        let j := (i + round) % ways.length
        let r ← once before (ways[j]!.2 c)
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
      let way := ways[j]!.1
      out.putStrLn ("\t".intercalate (["run", c.tag, way, g] ++ ts.map toString ++ [if faults.isEmpty then "ok" else ", ".intercalate faults]))
      out.flush
  if bad > 0 then throwError "{bad} claims failed"

#m139_runs

end Cleap.M139Runs
