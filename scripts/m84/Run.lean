import Cleap.Bridge.M21Client
import Cleap.Bridge.M84Once

/-!
# The measurement of step M84 (doc/TASK-LEAN-AFTER-811.md, M84)

`m84 FILE QUESTION WAY` asks one question about each request of FILE (the form of `scripts/m30/cases.py`, any value), on the rows that Lean builds from the original term. The questions:

- `tree`: a tree of cases that refutes the guards (`refute?`),
- `verdict`: that, and whether its absence means something (`settled`), as a rule without a certificate asks,
- `search`: the whole search, with its trials (`searchFrom`),
- `explain`: the tree, and its rows for a message (`rows`).

WAY is `library` for the modules of steps M7 to M12, or `once` for `M84Once`. A line of the output: the name, nanoseconds, the calls of `solve` (`-` without the counter), and the whole
answer. `m84count` has the counter and is not for times.
-/

open Cleap.Bridge.LeastPoint
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge

namespace M84Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String (List Int × Int) := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Request where
  name : String
  unknowns : Nat
  guards : Guards

def readRequest (s : String) : Except String Request := do
  let [name, "any", n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

inductive Question where
  | tree | verdict | search | explain

def Question.read : String → Except String Question
  | "tree" => .ok .tree
  | "verdict" => .ok .verdict
  | "search" => .ok .search
  | "explain" => .ok .explain
  | s => .error s!"not a question: {s}"

def Question.Answer : Question → Type
  | .tree => Option (List Step)
  | .verdict => Option (List Step) × Bool
  | .search => Shared
  | .explain => Option (List Row)

/-- What the library does. -/
def Question.library : (q : Question) → Nat → List Con → q.Answer
  | .tree => refute?
  | .verdict => fun n gs => (refute? n gs, settled n gs)
  | .search => searchFrom
  | .explain => M84Once.explain

def Question.once : (q : Question) → Nat → List Con → q.Answer
  | .tree => M84Once.refuteOnce
  | .verdict => M84Once.verdict
  | .search => M84Once.searchFromOnce
  | .explain => M84Once.explainOnce

theorem Question.same : ∀ (q : Question) (n : Nat) (gs : List Con), q.once n gs = q.library n gs
  | .tree => M84Once.refuteOnce_same
  | .verdict => M84Once.verdict_same
  | .search => M84Once.searchFromOnce_same
  | .explain => M84Once.explainOnce_same

def Question.text : (q : Question) → q.Answer → String
  | .tree => fun a => reprStr (show Option (List Step) from a)
  | .verdict => fun a => reprStr (show Option (List Step) × Bool from a)
  | .search => fun a => reprStr (show Shared from a)
  | .explain => fun a => reprStr (show Option (List Row) from a)

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

def oneLine (s : String) : String := " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (· ≠ ""))

def run (calls : Option (IO Nat)) (q : Question) (answer : Nat → List Con → q.Answer) (r : Request) : IO Unit := do
  let (n, gs) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let before ← calls.getD (pure 0)
  let (a, t) ← timed fun _ => answer n gs
  let after ← calls.getD (pure 0)
  let count := if calls.isSome then toString (after - before) else "-"
  IO.println ("\t".intercalate [r.name, toString t, count, oneLine (q.text a)])

def go (calls : Option (IO Nat)) (args : List String) : IO Unit := do
  let [file, question, way] := args | throw (.userError "FILE tree|verdict|search|explain library|once")
  let q ← IO.ofExcept (Question.read question)
  let answer ← match way with
    | "library" => pure q.library
    | "once" => pure q.once
    | s => throw (.userError s!"not a way: {s}")
  for s in ← IO.FS.lines file do run calls q answer (← IO.ofExcept (readRequest s))

end M84Measure
