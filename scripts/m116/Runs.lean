import Cleap.Bridge.M116Tests

/-!
# Step M116: the counted runs

PROTOCOL.md says what is compared. `run.sh` runs this file and summary.py reads the lines that it prints.
-/

open Lean Meta Elab Command
open Cleap.Source (Total)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Client Cleap.Bridge.M116Stops Cleap.Bridge.M116Tests

namespace M116Runs

/-- The divided number at the public number `k`. -/
def part (k : Nat) : Int := ((k + 1999) / 2000 : Nat)
def right (k : Nat) : Derivation := by_ (part k)
def first (k : Nat) : Derivation := by_ (part k + 1)
def second (k : Nat) : Derivation := { right k with lines := (right k).lines.set 1 ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * part k - 1998)⟩ }
def ending (k : Nat) : Derivation := { right k with last := .line 0 }

/-- What is true of a request: the evidence is right, or which reason must be given (the start of its text). -/
inductive Truth where
  | right
  | reason (text : String)

structure Case where
  tag : String
  k : Nat
  ans : Term
  by_ : Term
  truth : Truth

def cases : CommandElabM (List Case) := do
  let boxes (k : Nat) : CommandElabM Term := `((boxes.replyAny (Request.any (boxes.input 5 $(quote k))) runBoxes))
  let mut out := []
  for k in [1, 401, 701, 1301, 2001, 3301, 5001, 7001] do
    let n : Term := quote k
    let at_ (tag : String) (w : Term) (t : Truth) : CommandElabM Case := return ⟨s!"{tag}-{k}", k, ← boxes k, w, t⟩
    out := out ++ [← at_ "right" (← `(.guards (right $n))) .right, ← at_ "first" (← `(.guards (first $n))) (.reason "line 0 is the first"),
      ← at_ "second" (← `(.guards (second $n))) (.reason "line 1 is the first"), ← at_ "end" (← `(.guards (ending $n))) (.reason "every line follows, and the end"),
      ⟨s!"absent-{k}", k, ← `((boxesBare.replyAny (Request.any (boxesBare.input 5 $n)) runBare)), ← `(.guards (right $n)), .reason "the table doesn't have the rule"⟩]
  for n in [100, 250, 400] do
    out := out ++ [⟨s!"chain-{n}", 1, ← boxes 1, ← `(.guards (long $(quote n))), .right⟩,
      ⟨s!"chainbad-{n}", 1, ← boxes 1, ← `(.guards (long $(quote n) (some $(quote (n - 1))))), .reason s!"line {n - 1} is the first"⟩]
  return out

/-- The group of an answer, checked against the truth. -/
def group (t : Truth) (accepted : Bool) (reason? : Option String) (otherwise : String) : String :=
  match t, accepted, reason? with
  | .right, true, _ => "accepted"
  | .reason _, true, _ => "WRONG"
  | .right, false, some _ => "WRONG"
  | .reason s, false, some r => if s.isPrefixOf r then "reason" else "WRONG"
  | _, false, none => otherwise

def ofOutcome (t : Truth) : M116Stops.Outcome → String
  | .accepted => group t true none ""
  | .refused why => group t false (some why.text) ""
  | .unexplained _ => match t with | .right => "WRONG" | _ => "rejected"
  | .undecided _ => "undecided"

def say (l : List String) : CommandElabM Unit := do
  let out ← IO.getStdout
  out.putStrLn ("\t".intercalate l)
  out.flush

/-- Three runs after one that isn't counted: microseconds in order, and the answer. A wrong claim in any of the four stays, and so do two answers that differ. -/
def timed (x : CommandElabM String) : CommandElabM (List Nat × String) := do
  let mut answer ← x
  let mut ts := []
  for _ in [0:3] do
    let t ← IO.monoNanosNow
    let now ← x
    ts := ((← IO.monoNanosNow) - t) / 1000 :: ts
    if now != answer then answer := if now == "WRONG" || answer == "WRONG" then "WRONG" else s!"{answer}, then {now}"
  return (ts.mergeSort, answer)

/-- The command itself. What it adds is taken back. -/
def command (c : Case) : CommandElabM String := do
  let cmd ← `(#logic_neg_confirm $(c.ans) by $(c.by_) as m116run)
  Cleap.Meta.Atomic.dryRun do
    match ← caught (M19Confirm.elabLogicNegConfirm cmd) with
    | .ok () => return group c.truth true none ""
    | .error e =>
      let said ← e.toMessageData.toString
      match said.splitOn "this evidence is refused: " with
      | [_, r] => return group c.truth false (some r) ""
      | _ => return if ["maximum recursion depth", "deep recursion", "timeout"].any (fun w => (said.splitOn w).length > 1) then "limit" else "other"

def harness (c : Case) (l : Limits) : CommandElabM String :=
  Cleap.Meta.Atomic.dryRun <| liftTermElabM do return ofOutcome c.truth (← run c.ans c.by_ l none)

/-- One stage: microseconds and thousands of small allocations (what heartbeats count), on this thread. -/
def stage (x : MetaM String) : MetaM (List String) := do
  let (h, t) := (← IO.getNumHeartbeats, ← IO.monoNanosNow)
  let s ← x
  return [s, toString (((← IO.monoNanosNow) - t) / 1000), toString (((← IO.getNumHeartbeats) - h) / 1000)]

def deep : Budget := ⟨20000, 0⟩

def stages (c : Case) : CommandElabM (List String) := Cleap.Meta.Atomic.dryRun <| liftTermElabM do
  let r ← M19Confirm.readAsked c.ans
  let w ← Term.elabTermEnsuringType c.by_ (mkConst ``Evidence)
  Term.synthesizeSyntheticMVarsNoPostponing
  let w ← instantiateMVars w
  let env := (← getEnv).toKernelEnv
  let kernel (statement : Expr) : MetaM String := do
    let some (_, _, rhs) := statement.eq? | throwError "no equation"
    match ← checkHere env deep (.thmDecl { name := `m116stage, levelParams := [], type := statement, value := ← mkEqRefl rhs }) none with
    | .ok () => return "proved"
    | .error _ => return "rejected"
  let whole ← r.at_ ``refusal? ``refusalAny? w
  let a ← stage (kernel (← mkEq (← r.at_ ``confirm ``confirmAny w) (mkConst ``Bool.true)))
  let found ← IO.mkRef none
  let b ← stage do
    match ← within deep none (M19Confirm.readRefusal whole) with
    | .ok (some why) => found.set (some why); return "read"
    | .ok none => return "none"
    | .error _ => return "limit"
  let d ← match ← found.get with
    | some why => stage (kernel (← mkEq whole (← mkAppM ``Option.some #[toExpr why])))
    | none => pure ["-", "0", "0"]
  return a ++ b ++ d

elab "#all_runs" : command => do
  let all ← cases
  for c in all do
    for (name, x) in [("command", command c), ("harness", harness c {}), ("deeper", harness c { read := ⟨20000, 200000⟩ })] do
      let (ts, g) ← timed x
      say (["run", c.tag, name, g] ++ ts.map toString)
    say (["stage", c.tag] ++ (← stages c))
  for c in all do
    if c.k ≤ 3301 && !"chain".isPrefixOf c.tag then
      for cd in [100, 512] do for cb in [1, 200000] do for rd in [512, 20000] do for rb in [100, 200000] do for pd in [100, 512] do
        say ["grid", c.tag, s!"{cd}/{cb} {rd}/{rb} {pd}", ← harness c { check := ⟨cd, cb⟩, read := ⟨rd, rb⟩, reason := ⟨pd, 200000⟩ }]
  for tag in ["chain-400", "chainbad-400"] do
    let some c := all.find? (·.tag == tag) | throwError "no case"
    for ms in [50, 300, 900, 1500, 2500] do
      let cmd ← `(#logic_neg_confirm $(c.ans) by $(c.by_) as m116run)
      let before ← liftCoreM constants
      let token ← IO.CancelToken.new
      let start ← IO.monoMsNow
      discard <| IO.asTask (prio := .dedicated) do IO.sleep ms.toUInt32; token.set
      let x : CommandElabM Unit := M19Confirm.elabLogicNegConfirm cmd
      let o ← caught fun x' s => x { x' with cancelTk? := some token } s
      let took := (← IO.monoMsNow) - start
      let what := match o with | .ok () => "finished" | .error e => if e.isInterrupt then "interrupted" else "WRONG"
      say ["interrupt", tag, toString ms, what, toString took, toString ((← liftCoreM constants) - before)]

#all_runs

end M116Runs
