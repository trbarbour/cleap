import Cleap.Bridge.M21Client
import Cleap.Bridge.M135Miss
import Cleap.Bridge.M145Equal

/-!
# The finder alone, both ways (step M145)

    m145 FILE

asks each request of FILE (the format of `scripts/m135/asked.py`) with the limits of `#logic_neg_find` and with 1,024 bits for every sum. One line for a request: its name, then for each side the reply, whether no sum of the rounds was refused, the steps,
divisors and rounds, the limits in the way, the microseconds and the thousands of heartbeats.
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con system)
open Cleap.Bridge.M23Round (Row)
open Cleap.Bridge.M135Miss (Barrier)

namespace M145Staged

def now : M92Joint.Limits := { caps := { table := 1024 } }

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

def letter : Barrier → Char
  | .divisor ⟨.exhausted, _⟩ => 'D' | .divisor ⟨.skipped, _⟩ => 'K'
  | .rounds => 'R' | .steps => 'S' | .facts => 'F' | .archive => 'A'
  | .table (.start _) => 'B' | .table (.objective _) => 'O' | .table (.step _) => 'T'
  | .sum _ => 'U' | .final _ => 'L' | .replay _ => 'P' | .error _ => 'E'

def said {n : Nat} {gs : List Con} : M92Joint.Found n gs → String
  | .sums (.told (.whole (.replied (.excluded ..)))) => "n"
  | .sums (.told (.whole (.replied (.point ..)))) => "y"
  | _ => "-"

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

structure Side where
  reply : String
  clear : Bool
  line : String

def side (n : Nat) (gs : List Con) (lim : M92Joint.Limits) : IO Side := do
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let x ← force fun _ => let r := M113Look.run n gs lim; (said r.found, r)
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let c := M135Miss.counted n gs lim
  unless said c.found = x.1 do throw (.userError "another reply with the count")
  let s := M135Miss.spent lim c
  let why := String.ofList (c.barriers.map letter).eraseDups
  let clear := M145Equal.clear x.2
  return ⟨x.1, clear, "\t".intercalate [x.1, if clear then "c" else "u", s!"{s.steps}", s!"{s.divisors}", s!"{s.rounds}", if why.isEmpty then "-" else why, s!"{(t1 - t0) / 1000}", s!"{(h1 - h0) / 1000}"]⟩

end M145Staged

open M145Staged in
def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "m145 FILE")
  for text in ← IO.FS.lines file do
    let [name, n, rows] := text.splitOn "\t" | throw (.userError text)
    let some n := n.toNat? | throw (.userError text)
    let guards ← IO.ofExcept ((rows.splitOn ";").mapM readRow)
    let gs := guards.zipIdx.map fun ((cs, k), i) => (⟨i + 1, cs, k⟩ : Con)
    unless system (SumFibre.numIx .nil) 0 (M21Client.query n guards) = (n, gs) do throw (.userError s!"{name}: other rows")
    let a ← side n gs now
    let b ← side n gs (M145Equal.wider now 1024 1024)
    -- `run_keeps`, and no contradiction between the two.
    if a.reply != "-" && a.reply != b.reply && (a.clear || b.reply != "-") then throw (.userError s!"{name}: against the theorem")
    IO.println s!"{name}\t{a.line}\t{b.line}"
