import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Split
import Cleap.Bridge.M58Triple

/-!
# The measurement of step M58 (doc/TASK-LEAN-AFTER-692.md, M58)

`m58 FILE CHOICE SUMS [ROUNDS PIVOTS]` runs the finder of `M58Triple` on each request of FILE, on the rows that Lean builds from the original term, with dominance, 60
active facts, 8 rounds and 2,000 simplex steps, or as many as are given. CHOICE is what is asked beside pairs: `pairs`, `all-MOST`, or `picked-EACH`. SUMS is the budget for the sums.
`m58 FILE m51 0` runs step M51's finder. The files have the form of `scripts/m30/cases.py`.

A line of the output: the name, the value, the reply, rounds, simplex steps, microseconds, then of the state at the end the active facts, the most there were,
the lines of the archive and the sums that were paid for (or `-`), which is at least what was asked: a round pays for its whole list first. Then the lines of the derivation and the rows named in them, and the evidence: a derivation in
the text of step M23, a point, or the reason of the stop. The state at the end is checked as the theorem `rounds_good` says, outside the time.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge

namespace M58Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showLine (l : Line) : String :=
  let how := match l.how with
    | .sum ps => "+".intercalate (ps.map fun (p : Int × Src) => s!"{p.1}{showSrc p.2}")
    | .div d s => s!"/{d}{showSrc s}"
  s!"{how}={",".intercalate (l.says.1.map toString)}:{l.says.2}"

def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

structure Request where
  name : String
  /-- Without a number, any value is asked for. -/
  value : Option Nat
  unknowns : Nat
  guards : Guards

def readRequest (s : String) : Except String Request := do
  let [name, value, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← if value == "any" then pure none else some <$> number value, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def requests (file : String) : IO (Array Request) := do
  (← IO.FS.lines file).mapM fun s => IO.ofExcept (readRequest s)

/-! ## The run -/

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

def showFinder : Cleap.Bridge.M30Bound.Stop → String
  | .closed => "closed"
  | .rounds => "rounds"
  | .pivots => "pivots"
  | .facts => "facts"
  | .refused w => s!"refused {reprStr w}"

/-- Step M51's finder, or this step's. -/
inductive Way where
  | m51 (lim : M51Retire.Limits)
  | m58 (lim : M58Triple.Limits)

def showReply {n : Nat} {gs : List Con} : M30Bound.Reply n gs → String × String × String
  | .excluded D _ => ("excluded", s!"{D.lines.length},{(M34Split.Tree.leaf D).size.uses}", showDerivation D)
  | .point y .. => ("point", "-", toString y)
  | .stopped w => ("stopped", "-", showFinder w)

def showOld {n : Nat} {gs : List Con} : M51Retire.Found n gs → String × String × String
  | .replied reply => showReply reply
  | .archive => ("stopped", "-", "archive")

def showState (st : M51Retire.State) (sums : Nat) : String := ",".intercalate ([st.facts.length, st.peak, st.lines.length, sums].map toString)

def run (way : Way) (r : Request) : IO Unit := do
  let e := query r.unknowns r.guards
  let (n, gs) := match r.value with
    | some v => valueSystem .nil e (.ofNat v)
    | none => system (numIx .nil) 0 e
  let text := match r.value with
    | some v => textRows r.unknowns r.guards v
    | none => r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  unless n = r.unknowns ∧ gs = text do throw (.userError s!"{r.name}: other rows")
  let check (st : M51Retire.State) : IO Unit := do
    unless firstWrong n gs st.lines 0 st.lines = none ∧
        st.facts.all (fun f => (M23Round.find n gs st.lines st.lines.length f.src).toOption = some f.row) do
      throw (.userError s!"{r.name}: the archive is not in order")
  let ((word, size, text), w, state, t) ← match way with
    | .m51 lim => do
      let ((found, w, last), t) ← timed fun _ => M51Retire.find lim n gs
      if let some st := last then check st
      pure (showOld found, w, (last.map (showState · 0)).getD "-", t)
    | .m58 lim => do
      let ((found, w, last), t) ← timed fun _ => M58Triple.find lim n gs
      if let some d := last then check d.last
      pure (match found with | .old f => showOld f | .objectives => ("stopped", "-", "sums"), w,
        (last.map fun d => showState d.last (lim.objectives - d.sums)).getD "-", t)
  IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", word, toString w.rounds, toString w.pivots, toString t, state, size, text])

end M58Measure

open M58Measure in
def main (args : List String) : IO Unit := do
  let file :: way :: sums :: more := args | throw (.userError "m58 FILE m51|pairs|all-MOST|picked-EACH SUMS [ROUNDS PIVOTS]")
  let objectives ← IO.ofExcept (number sums)
  let (rounds, pivots) ← match more with
    | [] => pure (8, 2000)
    | [a, b] => pure (← IO.ofExcept (number a), ← IO.ofExcept (number b))
    | _ => throw (.userError "not a limit")
  let way : Way ← match way.splitOn "-" with
    | ["m51"] => pure (.m51 { rounds, pivots, evict := false })
    | ["pairs"] => pure (.m58 { rounds, pivots, objectives, choice := .pairs })
    | ["all", k] => pure (.m58 { rounds, pivots, objectives, choice := .all (← IO.ofExcept (number k)) })
    | ["picked", k] => pure (.m58 { rounds, pivots, objectives, choice := .picked (← IO.ofExcept (number k)) })
    | _ => throw (.userError s!"not a way: {way}")
  for r in ← requests file do run way r
