import Cleap.Bridge.M21Client
import Cleap.Bridge.M75Once

/-!
# The measurement of step M75 (doc/TASK-LEAN-AFTER-754.md, M75)

`m75 FILE WAY [ROUNDS PIVOTS FACTS ARCHIVE]` runs one finder on each request of FILE (the form of `scripts/m30/cases.py`, any value), on the rows that Lean
builds from the original term:

- `original` is step M51's,
- `once` is the one of `M75Once`,
- `named` is step M51's text with one name for the first half and the same projections of it,
- `m41` is step M41's finder,
- `first` is the first half alone.

A line of the output: the name, nanoseconds, the calls of step M30's finder (`-` without the counter), and all of the result: rounds, simplex steps and facts,
the state at the end, and the reply with its evidence. `m75count` has the counter and is not for times.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Work)
open Cleap.Bridge.M51Retire (Limits State Found first)
open Cleap.Bridge

namespace M75Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Request where
  name : String
  unknowns : Nat
  guards : Guards

def readRequest (s : String) : Except String Request := do
  let [name, "any", n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

inductive Way where
  | original | once | named | m41 | first

def Way.read : String → Except String Way
  | "original" => .ok .original
  | "once" => .ok .once
  | "named" => .ok .named
  | "m41" => .ok .m41
  | "first" => .ok .first
  | s => .error s!"not a way: {s}"

/-- **Projections and no second run**: the first half has a name here, and is read as often as in step M51. -/
def named (lim : Limits) (n : Nat) (gs : List Con) : M75Once.Result n gs :=
  let half := first lim n gs
  match half.1 with
  | .stopped _ => M75Once.closing lim n gs half.2 (M51Retire.rounds lim n gs lim.rounds (lim.pivots - half.2.pivots) (M51Retire.initial gs))
  | .excluded D ok => (.replied (.excluded D ok), half.2, none)
  | .point y hl hy => (.replied (.point y hl hy), half.2, none)

theorem named_same (lim : Limits) (n : Nat) (gs : List Con) : named lim n gs = M51Retire.find lim n gs := by
  rw [← M75Once.find_same]
  unfold named M75Once.find
  generalize first lim n gs = r
  obtain ⟨_ | _ | _, w⟩ := r <;> rfl

def Way.find (way : Way) (lim : Limits) (n : Nat) (gs : List Con) : M75Once.Result n gs := match way with
  | .original => M51Retire.find lim n gs
  | .once => M75Once.find lim n gs
  | .named => M75Measure.named lim n gs
  | .m41 => let (r, w) := M41Pair.find { rounds := lim.rounds, pivots := lim.pivots, facts := lim.facts } n gs; (.replied r, w, none)
  | .first => let (r, w) := M51Retire.first lim n gs; (.replied r, w, none)

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

def showReply {n : Nat} {gs : List Con} : Found n gs → String
  | .replied (.excluded D _) => s!"excluded {reprStr D}"
  | .replied (.point y ..) => s!"point {y}"
  | .replied (.stopped w) => s!"stopped {reprStr w}"
  | .archive => "stopped archive"

def oneLine (s : String) : String := " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (· ≠ ""))

def run (calls : Option (IO Nat)) (way : Way) (lim : Limits) (r : Request) : IO Unit := do
  let (n, gs) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let before ← calls.getD (pure 0)
  let ((found, w, last), t) ← timed fun _ => way.find lim n gs
  let after ← calls.getD (pure 0)
  let runs := if calls.isSome then toString (after - before) else "-"
  -- The whole state is compared, by a hash of its text.
  let state := match last with
    | some st => s!"{st.lines.length},{st.facts.length},{st.peak},{(reprStr st).hash}"
    | none => "-"
  IO.println ("\t".intercalate [r.name, toString t, runs, s!"{w.rounds},{w.pivots},{w.facts}", state, oneLine (showReply found)])

def go (calls : Option (IO Nat)) (args : List String) : IO Unit := do
  let file :: way :: more := args | throw (.userError "FILE original|once|named|m41|first [ROUNDS PIVOTS FACTS ARCHIVE]")
  let way ← IO.ofExcept (Way.read way)
  let lim : Limits ← match ← IO.ofExcept (more.mapM number) with
    | [] => pure { evict := false }
    | [rounds, pivots, facts, archive] => pure { rounds, pivots, facts, archive, evict := false }
    | _ => throw (.userError "four limits")
  for s in ← IO.FS.lines file do run calls way lim (← IO.ofExcept (readRequest s))

end M75Measure
