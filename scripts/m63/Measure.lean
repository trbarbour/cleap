import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Split
import Cleap.Bridge.M63Joined

/-!
# The measurement of step M63 (doc/TASK-LEAN-AFTER-692.md, M63)

`m63 FILE POLICY FACTS DIVISORS EARLY [PIVOTS]` runs the finder of `M63Joined` on each request of FILE, on the rows that Lean builds from the original term, with
8 rounds, 2,000 simplex steps and 1,000 lines of archive. POLICY is `append` (no fact ever leaves), `dominance`, or `both` (with eviction). EARLY is `never`,
`sound` or `copied`. DIVISORS is one allowance for both parts of the search, or one for each, as in `500+500`. `m63 FILE POLICY FACTS any` runs step M51's finder, which has no limit for divisors. The files have the form of `scripts/m30/cases.py`.

A line of the output: the name, the value, the reply, rounds, simplex steps, divisors (or `-`), microseconds, then of the state at the end the active facts, the most
there were, the lines of the archive, the facts that came, those that a new one pushed out and the evicted ones (or `-`), then why the first divisor of the second
part was left out (or `-`), the lines of the derivation and the rows named in them, and the evidence: a derivation in the text of step M23, a point, or the
reason of the stop. The state at the end is checked as the theorem `rounds_good` says, outside the time.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge

namespace M63Measure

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
  | m63 (lim : M63Joined.Limits)

def showReply {n : Nat} {gs : List Con} : M51Retire.Found n gs → String × String × String
  | .replied (.excluded D _) => ("excluded", s!"{D.lines.length},{(M34Split.Tree.leaf D).size.uses}", showDerivation D)
  | .replied (.point y ..) => ("point", "-", toString y)
  | .replied (.stopped w) => ("stopped", "-", showFinder w)
  | .archive => ("stopped", "-", "archive")

def showFound {n : Nat} {gs : List Con} : M63Joined.Found n gs → String × String × String
  | .whole f => showReply f
  | .short l w => ("stopped", "-", s!"{showCause l.cause} {w.elim "archive" showFinder}")
where
  showCause : M63Joined.Cause → String
    | .exhausted => "exhausted"
    | .skipped => "skipped"

def showLeft : Option M63Joined.Left → String
  | none => "-"
  | some l => s!"{showFound.showCause l.cause} {showSrc l.first.fact}/{l.first.divisor}"

def showState (st : M51Retire.State) : String :=
  ",".intercalate ([st.facts.length, st.peak, st.lines.length, st.added, st.dominated, st.evicted].map toString)

def checked (name : String) (n : Nat) (gs : List Con) (st : M51Retire.State) : IO Unit :=
  unless firstWrong n gs st.lines 0 st.lines = none ∧
      st.facts.all (fun f => (M23Round.find n gs st.lines st.lines.length f.src).toOption = some f.row) do
    throw (.userError s!"{name}: the archive is not in order")

def run (way : Way) (r : Request) : IO Unit := do
  let e := query r.unknowns r.guards
  let (n, gs) := match r.value with
    | some v => valueSystem .nil e (.ofNat v)
    | none => system (numIx .nil) 0 e
  let text := match r.value with
    | some v => textRows r.unknowns r.guards v
    | none => r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  unless n = r.unknowns ∧ gs = text do throw (.userError s!"{r.name}: other rows")
  let ((word, size, text), w, divisors, state, left, t) ← match way with
    | .m51 lim => do
      let ((found, w, last), t) ← timed fun _ => M51Retire.find lim n gs
      if let some st := last then checked r.name n gs st
      pure (showReply found, w, "-", (last.map showState).getD "-", "-", t)
    | .m63 lim => do
      let ((found, w, last), t) ← timed fun _ => M63Joined.find n gs lim
      if let some d := last then checked r.name n gs d.last
      pure (showFound found, w.toWork, toString w.divisors, (last.map (showState ·.last)).getD "-", (last.map (showLeft ·.left)).getD "-", t)
  IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", word, toString w.rounds, toString w.pivots, divisors, toString t, state, left, size, text])

end M63Measure

def main (args : List String) : IO Unit := do
  let file :: policy :: facts :: divisors :: more := args | throw (.userError "m63 FILE append|dominance|both FACTS DIVISORS|DIVISORS+DIVISORS|any EARLY [PIVOTS]")
  let facts ← IO.ofExcept (M63Measure.number facts)
  let pivots ← match more with
    | [_, p] => IO.ofExcept (M63Measure.number p)
    | _ => pure 2000
  let base : M51Retire.Limits ← match policy with
    | "append" => pure { facts, pivots, dominance := false, evict := false }
    | "dominance" => pure { facts, pivots, evict := false }
    | "both" => pure { facts, pivots }
    | _ => throw (.userError s!"not a policy: {policy}")
  let way : M63Measure.Way ← match divisors, more with
    | "any", [] => pure (.m51 base)
    | d, early :: _ => do
      let (divisors, second) ← IO.ofExcept (match d.splitOn "+" with
        | [a, b] => do return (← M63Measure.number a, some (← M63Measure.number b))
        | _ => do return (← M63Measure.number d, none))
      let early : M63Joined.Early ← match early with
        | "never" => pure .never
        | "sound" => pure .sound
        | "copied" => pure .copied
        | _ => throw (IO.userError s!"not an early stop: {early}")
      pure (.m63 { toLimits := base, divisors, second, early })
    | _, _ => throw (.userError "say when to stop early")
  for r in ← M63Measure.requests file do M63Measure.run way r
