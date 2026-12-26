import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Split
import Cleap.Bridge.M80Search

/-!
# The measurement of step M80 (doc/TASK-LEAN-AFTER-754.md, M80)

`m80 run FILE WAY FACTS` runs a finder on each request of FILE, on the rows that Lean builds from the original term. WAY is `dominance` (step M51's finder without
repeated work, `M80Search.plain`), `m51` (step M51's finder as it is), or a policy of `M80Search`: `pairs`, `joint` or `later`. The files have the form of `scripts/m30/cases.py`. A line of the output: the name, the value, the reply, rounds, simplex steps, steps of the search for
certificates, microseconds, then of the state at the end the active facts, the most there were and the lines of the archive (or `-`), then the lines of the derivation and the rows named in them,
and the evidence: a derivation in the text of step M23, a point, or the reason of the stop.

`m80 evidence FILE WAY FACTS` has a line for each request that reached the rounds: the name, the value, the lines of the archive before and after its compaction, the lines of the derivation of an
exclusion, those lines if each reference is written out, and the nanoseconds of step M23's check (or `-`), the active facts, and each retired fact: how many parts its reasons have if they are only
written out, the lines that prove it on the original rows by its own line, and by its certificate, its row, and the certificate over the active facts. Every one of these proofs is checked here.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M80Support (Named Parts Trail Cert)
open Cleap.Bridge

namespace M80Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showRow (r : Row) : String := s!"{",".intercalate (r.1.map toString)}:{r.2}"

def showLine (l : Line) : String :=
  let how := match l.how with
    | .sum ps => "+".intercalate (ps.map fun (p : Int × Src) => s!"{p.1}{showSrc p.2}")
    | .div d s => s!"/{d}{showSrc s}"
  s!"{how}={showRow l.says}"

def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

structure Request where
  name : String
  /-- Without a number, any value is asked for. -/
  value : Option Nat
  unknowns : Nat
  guards : Guards

def Request.asked (r : Request) : String := (r.value.map toString).getD "any"

def readRequest (s : String) : Except String Request := do
  let [name, value, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← if value == "any" then pure none else some <$> number value, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def requests (file : String) : IO (Array Request) := do
  (← IO.FS.lines file).mapM fun s => IO.ofExcept (readRequest s)

/-- The rows of the original term. They must be those of the text. -/
def Request.system (r : Request) : IO (Nat × List Con) := do
  let e := query r.unknowns r.guards
  let (n, gs) := match r.value with
    | some v => valueSystem .nil e (.ofNat v)
    | none => LeastPoint.system (numIx .nil) 0 e
  let text := match r.value with
    | some v => textRows r.unknowns r.guards v
    | none => r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  unless n = r.unknowns ∧ gs = text do throw (.userError s!"{r.name}: other rows")
  return (n, gs)

/-! ## The run -/

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

def timed {α : Type} (f : Unit → α) (times : Nat := 1) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let mut r ← force f
  for _ in [1:times] do r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / times)

def showStop : M30Bound.Stop → String
  | .closed => "closed"
  | .rounds => "rounds"
  | .pivots => "pivots"
  | .facts => "facts"
  | .refused w => s!"refused {reprStr w}"

inductive Way where
  | dominance (lim : M51Retire.Limits)
  | m51 (lim : M51Retire.Limits)
  | here (lim : M80Search.Limits)

def showFound {n : Nat} {gs : List Con} : M51Retire.Found n gs → String × String × String
  | .replied (.excluded D _) => ("excluded", s!"{D.lines.length},{(M34Split.Tree.leaf D).size.uses}", showDerivation D)
  | .replied (.point y ..) => ("point", "-", toString y)
  | .replied (.stopped w) => ("stopped", "-", showStop w)
  | .archive => ("stopped", "-", "archive")

def showState (st : M51Retire.State) : String := s!"{st.facts.length},{st.peak},{st.lines.length}"

def run (way : Way) (r : Request) : IO Unit := do
  let (n, gs) ← r.system
  let ((word, size, text), w, probes, state, t) ← match way with
    | .dominance lim => do
      let ((found, w, last), t) ← timed fun _ => M80Search.plain lim n gs
      pure (showFound found, w, 0, (last.map showState).getD "-", t)
    | .m51 lim => do
      let ((found, w, last), t) ← timed fun _ => M51Retire.find lim n gs
      pure (showFound found, w, 0, (last.map showState).getD "-", t)
    | .here lim => do
      let (d, t) ← timed fun _ => M80Search.find lim n gs
      pure (showFound d.found, d.work, d.probes, (d.last.map (showState ·.st)).getD "-", t)
  IO.println ("\t".intercalate [r.name, r.asked, word, toString w.rounds, toString w.pivots, toString probes, toString (t / 1000), state, size, text])

/-! ## The evidence -/

/-- The certificates on the trail, the latest first. -/
def records {n : Nat} : {act : List Named} → Trail n act → List (Named × Parts)
  | _, .start .. => []
  | _, .step t _ gone _ => gone.map (fun g => (g.fact, g.why.parts)) ++ records t

/-- How often a fact arrived, also one that went in the same step. The same fact can come back: `0 ≤ y` keeps its name. -/
def arrivals {n : Nat} : {act : List Named} → Trail n act → Nat
  | act, .start .. => act.length
  | next, .step (act := act) t _ gone _ => (next ++ gone.map (·.fact)).countP (· ∉ act) + arrivals t

/-- For each retired fact, the parts that its reasons have if each fact is replaced wherever it stands. The latest come first, so that those a reason names are there. -/
def written (rs : List (Named × Parts)) : List (Named × Nat) :=
  rs.foldl (init := []) fun known (f, ps) => (f, (ps.map fun p => ((known.find? (·.1 = p.2)).map (·.2)).getD 1).sum) :: known

/-- The lines of a derivation if each reference is written out. -/
def unfolded (D : Derivation) : Nat :=
  let sizes : Array Nat := D.lines.foldl (init := #[]) fun sizes l => sizes.push (1 + ((M30Bound.Rule.named l.how).map (sizes.getD · 0)).sum)
  ((M30Bound.named D.last).map (sizes.getD · 0)).sum

def evidence (lim : M80Search.Limits) (r : Request) : IO Unit := do
  let (n, gs) ← r.system
  let d := M80Search.find lim n gs
  if let some last := d.last then
    let s := last.store
    let arrived := arrivals s.trail
    unless arrived = gs.length + last.st.added do throw (.userError s!"{r.name}: {arrived} arrivals on the trail, not {gs.length + last.st.added}")
    let some c := s.compact | throw (.userError s!"{r.name}: the compaction was refused")
    let replay ← match d.found with
      | .replied (.excluded D _) => do
        let (ok, t) ← timed (fun _ => (check n gs D).isNone) 100
        unless ok do throw (.userError s!"{r.name}: refused")
        pure s!"{D.lines.length},{unfolded D},{t}"
      | _ => pure "-"
    let size := written (records s.trail)
    let gone ← (s.trail.ever.filter (· ∉ s.active)).attach.mapM fun ⟨f, h⟩ => do
      let cert := s.trail.expand f (List.mem_filter.mp h).1
      let own := M30Bound.pruned ⟨s.lines, f.1⟩
      let some again := (c.cert (List.mem_filter.mp h).1).replay gs c.store.lines | throw (.userError s!"{r.name}: no proof of {showRow f.2}")
      unless M80Support.proved n gs own = some f.2 do throw (.userError s!"{r.name}: the own proof of {showRow f.2}")
      let some r' := M80Support.proved n gs again | throw (.userError s!"{r.name}: the proof of {showRow f.2}")
      unless r'.1 = f.2.1 ∧ f.2.2 ≤ r'.2 do throw (.userError s!"{r.name}: another row than {showRow f.2}")
      let parts := "+".intercalate (cert.parts.map fun p => s!"{p.1}*{showRow p.2.2}")
      pure s!"{((size.find? (·.1 = f)).map (·.2)).getD 0}/{own.lines.length}/{again.lines.length}/{showRow f.2}/{cert.times}/{parts}"
    IO.println ("\t".intercalate [r.name, r.asked, s!"{s.lines.length},{c.store.lines.length}", replay, ";".intercalate (s.active.map (showRow ·.2)), ";".intercalate gone])

end M80Measure

open M80Measure in
def main (args : List String) : IO Unit := do
  let [mode, file, way, facts] := args | throw (.userError "m80 run|evidence FILE dominance|m51|pairs|joint|later FACTS")
  let facts ← IO.ofExcept (number facts)
  let policy : Option M80Search.Policy ← match way with
    | "dominance" | "m51" => pure none
    | "pairs" => pure (some .pairs)
    | "joint" => pure (some .joint)
    | "later" => pure (some .later)
    | _ => throw (.userError s!"not a way: {way}")
  for r in ← requests file do match mode, policy with
    | "run", none => run (if way == "m51" then .m51 { facts, evict := false } else .dominance { facts, evict := false }) r
    | "run", some policy => run (.here { facts, policy }) r
    | "evidence", some policy => evidence { facts, policy } r
    | _, _ => throw (.userError "not a mode")
