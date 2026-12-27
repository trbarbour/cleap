import Cleap.Bridge.M21Client
import Cleap.Bridge.M33First
import Cleap.Bridge.M113Look
import Cleap.Bridge.M135Miss

/-!
# The measurement of step M135 (doc/TASK-LEAN-AFTER-1033.md, M135)

    m135 WHAT FILE [LIMIT=NUMBER ...]

asks each request of FILE. WHAT is `finder`, the finder of step M113 as step LU2 calls it, or `table`, the search of today's command with the table of step M39's tests, which ignores the
limits. A LIMIT is `rounds`, `steps`, `facts`, `archive`, `divisors`, `table`, `sums` or `final`; the others are step LU2's. A line of the output: the name, the reply, steps, divisors and rounds, the
barriers, microseconds, thousands of heartbeats, and the evidence as in `scripts/m106`. It runs compiled, or in the interpreter by `lean --run`, as a command does.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round
open Cleap.Bridge.ValRule (libXV libXVChecker)
open Cleap.Bridge.M135Miss (Barrier Spent)
open Cleap.Bridge

namespace M135Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

/-- Step LU2's. -/
def usual : M92Joint.Limits := { caps := { table := 1024 } }

def limit (lim : M92Joint.Limits) (s : String) : Except String M92Joint.Limits := do
  let [name, k] := s.splitOn "=" | throw s
  let k ← number k
  match name with
  | "rounds" => return { lim with rounds := k }
  | "steps" => return { lim with pivots := k }
  | "facts" => return { lim with facts := k }
  | "archive" => return { lim with archive := k }
  | "divisors" => return { lim with divisors := k }
  | "table" => return { lim with caps := { lim.caps with table := k } }
  | "sums" => return { lim with caps := { lim.caps with rounds := k } }
  | "final" => return { lim with caps := { lim.caps with final := k } }
  | _ => throw s!"not a limit: {name}"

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

def showBarrier : Barrier → String
  | .divisor ⟨.exhausted, _⟩ => "divisors"
  | .divisor ⟨.skipped, _⟩ => "skipped"
  | .rounds => "rounds" | .steps => "steps" | .facts => "facts" | .archive => "archive"
  | .table (.start _) => "table-start" | .table (.objective _) => "table-row" | .table (.step _) => "table-step"
  | .sum _ => "sum" | .final _ => "final" | .replay _ => "replay" | .error _ => "ERROR"

def showFound {n : Nat} {gs : List Con} : M92Joint.Found n gs → String × String
  | .sums (.told (.whole (.replied (.excluded D _)))) => ("no", showDerivation D)
  | .sums (.told (.whole (.replied (.point y ..)))) => ("yes", toString y)
  | _ => ("open", "-")

/-- "Nothing new follows": the only miss that needs no barrier (`unnamed_closed`). -/
def closes {n : Nat} {gs : List Con} : M92Joint.Found n gs → Bool
  | .sums (.told (.whole (.replied (.stopped .closed)))) => true
  | _ => false

/-- Microseconds, and thousands of heartbeats. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat × Nat) := do
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  return (r, (t1 - t0) / 1000, (h1 - h0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

def rules : NegTable.Table libXV.Root := ⟨[.inl .guardAtom, .inl .letFree, .inr .guardsClash, .inl .freeN], by decide⟩

def line (name reply : String) (s : Option Spent) (bs : List Barrier) (t h : Nat) (evidence : String) : String :=
  let work := match s with
    | some s => [toString s.steps, toString s.divisors, toString s.rounds]
    | none => ["-", "-", "-"]
  "\t".intercalate ([name, reply] ++ work ++ [if bs.isEmpty then "-" else ",".intercalate (bs.map showBarrier), toString t, toString h, evidence])

def finder (lim : M92Joint.Limits) (name : String) (n : Nat) (guards : Guards) : IO Unit := do
  let (m, gs) := system (numIx .nil) 0 (query n guards)
  unless m = n ∧ gs = guards.zipIdx.map (fun ((cs, k), i) => ⟨i + 1, cs, k⟩) do throw (.userError s!"{name}: other rows")
  let (r, t, h) ← timed fun _ => let r := M113Look.run m gs lim; ((showFound r.found).1, r)
  let c := M135Miss.counted m gs lim
  unless showFound r.2.found = showFound c.found do throw (.userError s!"{name}: another reply with the count")
  let s := M135Miss.spent lim c
  unless s.steps ≤ 2 * lim.pivots ∧ s.divisors ≤ lim.divisors ∧ s.rounds ≤ 2 * lim.rounds do throw (.userError s!"{name}: over a proved bound")
  if c.found.answers && !c.barriers.isEmpty then throw (.userError s!"{name}: an answer with a barrier")
  if !c.found.answers && c.barriers.isEmpty && !closes c.found then throw (.userError s!"{name}: a miss without a barrier that isn't closed")
  IO.println (line name r.1 (some s) c.barriers t h (showFound c.found).2)

def table (name : String) (n : Nat) (guards : Guards) : IO Unit := do
  let (a, t, h) ← timed fun _ => match (M33First.table (Γ := []) libXVChecker rules Cleap.Source.Env.nil (query n guards) .any).answer with
    | some true => "yes" | some false => "no" | none => "open"
  IO.println (line name a none [] t h "-")

end M135Measure

def main (args : List String) : IO Unit := do
  let what :: file :: lims := args | throw (.userError "m135 WHAT FILE [LIMIT=NUMBER ...]")
  let lim ← IO.ofExcept (lims.foldlM M135Measure.limit M135Measure.usual)
  for s in ← IO.FS.lines file do
    let [name, n, rows] := s.splitOn "\t" | throw (.userError s)
    let n ← IO.ofExcept (M135Measure.number n)
    let guards ← IO.ofExcept ((rows.splitOn ";").mapM M135Measure.readRow)
    match what with
    | "finder" => M135Measure.finder lim name n guards
    | "table" => M135Measure.table name n guards
    | _ => throw (.userError s!"not a search: {what}")
    (← IO.getStdout).flush
