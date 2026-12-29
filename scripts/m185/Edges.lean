import Cleap.Bridge.M176Read

/-! Step M185: what `written%` costs where it gives up late, and with large numbers. `run.sh` says how to use it. One line per shape: name, whether both ways give the same, medians in ms of `lean` and `written%`, and each time. -/

open Cleap.Bridge.M19Cert
open Lean Meta Elab Command

set_option maxHeartbeats 0

/-- The term or the message, under Lean's ordinary limits, and the time. -/
def timed (w : Term) : CommandElabM (Except String Expr × Float) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let t0 ← IO.monoNanosNow
  let e ← withScope (fun s => { s with opts := s.opts.set `maxHeartbeats (200000 : Nat) }) <| liftTermElabM <| withCurrHeartbeats do
    tryCatchRuntimeEx (do
      let e ← Term.withoutErrToSorry do
        let e ← Term.elabTermEnsuringType w (mkConst ``Evidence)
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      return Except.ok e) fun x => return .error (← x.toMessageData.toString)
  let t1 ← IO.monoNanosNow
  set s
  return (e, (t1 - t0).toFloat / 1000000)

def median (xs : List Float) : Float := (xs.toArray.qsort (· < ·))[xs.length / 2]!
def shown (x : Float) : String := toString ((x * 100).round / 100) |>.dropEndWhile (· == '0') |>.toString

def shape (name text : String) : CommandElabM Unit := do
  let w : Term ← match Parser.runParserCategory (← getEnv) `term text with
    | .ok s => pure ⟨s⟩
    | .error e => throwError "{name}: {e}"
  let read ← `(written% $w)
  let mut lean := []
  let mut written := []
  let mut same := "same"
  for i in [0:6] do
    let (a, b) ← if i % 2 = 0 then do let a ← timed w; pure (a, ← timed read) else do let b ← timed read; pure (← timed w, b)
    match a.1, b.1 with
    | .ok x, .ok y => unless x == y do throwError "{name}: another term"
    | .error x, .error y => unless x == y do throwError "{name}: other messages\n{x}\n{y}"
                            same := "same message"
    | .ok _, .error y => throwError "{name}: only by Lean\n{y}"
    | .error _, .ok _ => same := "only by written%"
    if i > 0 then
      lean := lean ++ [a.2]
      written := written ++ [b.2]
  IO.println s!"{name}\t{same}\t{shown (median lean)}\t{shown (median written)}\t{" ".intercalate (lean.map shown)}\t{" ".intercalate (written.map shown)}"

def numbers (n : Nat) (last : String) : String := ", ".intercalate ((List.range (n - 1)).map (fun i => if i % 7 = 0 then toString i else "0") ++ [last])
def oneRow (n : Nat) (last : String) (constant := "1") : String := s!"(.guards ⟨[⟨.div 2 (.row 1), ([{numbers n last}], {constant})⟩], .line 0⟩)"
/-- `n` lines over `m` unknowns, as a table of days has them. -/
def lines (n m : Nat) (last : String) : String :=
  s!"(.guards ⟨[{", ".intercalate ((List.range n).map fun i => s!"⟨.div 12 (.row {i}), ([{numbers m "-1"}], {i})⟩")}], {last}⟩)"

run_cmd do
  for n in [32, 90, 200] do
    shape s!"written, a row of {n}" (oneRow n "-1")
    shape s!"late fallback, a row of {n}" (oneRow n "-1" "(1 + 1)")
  for (n, m) in [(32, 30), (91, 30), (91, 90)] do
    shape s!"written, {n} lines of {m}" (lines n m ".line 3")
    shape s!"late fallback, {n} lines of {m}" (lines n m ".line (1 + 2)")
  for d in [309, 3000, 10000, 20000] do
    shape s!"written, {d} digits" s!"(.guards ⟨[⟨.div 2 (.row 1), ([{10 ^ d + 7}], 1)⟩], .line 0⟩)"
attribute [-instance] Int.instNegInt Lean.Grind.Ring.toNeg Lean.Grind.AddCommGroup.toNeg
run_cmd do
  for n in [32, 90, 200] do
    shape s!"late failure, a row of {n}" (oneRow n "3" "-1")
