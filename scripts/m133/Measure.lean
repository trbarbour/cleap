import Cleap.Bridge.M133First

/-!
# The measurement of step M133 (doc/TASK-LEAN-AFTER-1017.md, M133)

`m133 FILE FACTS TIMES EDITS` runs step M51's rounds with at most FACTS active facts on each request of FILE, makes the edits of `PROTOCOL.md` (`all` of them, or `one` for each request in
turn) and goes on in all orders, TIMES times. The first line names the columns.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge
open Cleap.Bridge.M23Round hiding Rule
open Cleap.Bridge.M46Allow (cut largest)
open Cleap.Bridge.M51Retire hiding rounds
open Cleap.Bridge.M119Retry (Edit edited leave)
open Cleap.Bridge.M133First

namespace M133Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Con := do
  let [cs, k] := s.splitOn ":" | throw s
  return ⟨0, ← (cs.splitOn ",").mapM integer, ← integer k⟩

structure Request where
  name : String
  unknowns : Nat
  guards : List Con

def readRequest (s : String) : Except String Request := do
  let [name, "any", n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def numbers (ks : List Nat) : String := ",".intercalate (ks.map toString)

/-! ## Edits -/

/-- An edited state, for its guards. -/
structure Case where
  name : String
  guards : List Con
  st : State

def ofEdit (n : Nat) (gs : List Con) (st : State) (name : String) (e : Edit) : Case := ⟨name, e.on gs, edited e n gs st⟩

/-- The edits of `PROTOCOL.md`, for the request with this number. They are step M119's. -/
def cases (number n : Nat) (gs : List Con) (st : State) : List Case :=
  let i := number % gs.length
  let derived := st.facts.zipIdx.filter fun (f, _) => derived f.src
  let put (name : String) (f : Con → Con) : List Case := (gs[i]?.map fun c => ofEdit n gs st name (.put i (f c))).toList
  [ofEdit n gs st "drop" (.drop i)] ++ put "looser" (fun c => { c with k := c.k - 1 }) ++ put "tighter" (fun c => { c with k := c.k + 1 }) ++
    put "coefficient" (fun c => { c with cs := c.cs.modify (number % n) (· + 1) }) ++
    (derived[number % derived.length]?.map fun (_, k) => (⟨"leave", gs, leave k st⟩ : Case)).toList

/-! ## Ways -/

def reply {n : Nat} {gs : List Con} : Found n gs → String
  | .replied (.excluded D _) => s!"excluded {D.lines.length} {hash (reprStr (D.lines, D.last))}"
  | .replied (.point y ..) => s!"point {numbers y}"
  | .replied (.stopped .closed) => "closed"
  | .replied (.stopped .rounds) => "rounds"
  | .replied (.stopped .pivots) => "pivots"
  | .replied (.stopped .facts) => "facts"
  | .replied (.stopped (.refused _)) => "refused"
  | .archive => "archive"

def Same {n : Nat} {gs : List Con} (a b : M51Retire.Done n gs) : Bool := reply a.found = reply b.found && a.rounds = b.rounds && a.pivots = b.pivots && a.last = b.last

def orders : Array (String × Order) := #[("line", .line), ("look", .look), ("twice", .twice)]

/-! ## Counts -/

/-- What the divisions of a search were. -/
structure Tally where
  /-- All of them. -/
  divisions : Nat := 0
  /-- Those whose row an active fact implied. -/
  vain : Nat := 0
  /-- The lines of the archive when a vain one was made, added up. -/
  carried : Nat := 0
  /-- The lines made for the vain ones, the copies of the archive's among them. -/
  made : Nat := 0
  deriving Repr

def tally (lim : Limits) (n : Nat) (gs : List Con) (turn : Turn) (t : Tally) : Tally := Id.run do
  let mut t := t
  let mut st := turn.st
  for (s, r) in turn.facts do
    for i in List.range (largest r - 1) do
      let d := i + 2
      t := { t with divisions := t.divisions + 1 }
      if old st (divide d r) then
        t := { t with vain := t.vain + 1, carried := t.carried + st.lines.length, made := t.made + ((propose n gs st.lines (cut s r d).1 fun _ => d).map (·.1.length)).getD 0 }
      st := divideBy .line lim n gs s r d st
  return t

/-! ## The run -/

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

def counted {α : Type} (f : Unit → α) : IO Nat := do
  let t0 ← IO.getNumHeartbeats
  let _ ← force f
  return (← IO.getNumHeartbeats) - t0

def heads : List String := ["name", "edit", "reply", "facts", "lines", "last lines", "rounds", "divisions", "vain", "carried", "made", "evicted", "m51 ns"] ++
  (orders.toList.flatMap fun (o, _) => [o ++ " ns", o ++ " pass ns"]) ++ ["m51 objects"] ++ orders.toList.flatMap fun (o, _) => [o ++ " objects", o ++ " pass objects"]

def ensure (ok : Bool) (what : String) : IO Unit := unless ok do throw (.userError what)

/-- The divisions of a search by themselves, each round from the state that it had. -/
def passes (o : Order) (lim : Limits) (n : Nat) (gs : List Con) (turns : List Turn) : List State := turns.map fun t => pass o lim n gs t.facts t.st

def one (lim : Limits) (times : Nat) (r : Request) (c : Case) : IO String := do
  let n := r.unknowns
  let key := s!"{r.name} {c.name}"
  let run (o : Order) (_ : Unit) := rounds o lim n c.guards lim.rounds lim.pivots [] c.st
  let m51 (_ : Unit) := M51Retire.rounds lim n c.guards lim.rounds lim.pivots c.st
  let base := m51 ()
  let turns := (run .line ()).turns
  let ends := passes .line lim n c.guards turns
  for (name, o) in orders do
    ensure (Same (run o ()).done base) s!"{key}: {name} differs"
    ensure (passes o lim n c.guards turns = ends) s!"{key}: the divisions of {name} differ"
  ensure (firstWrong n c.guards base.last.lines 0 base.last.lines = none) s!"{key}: the archive"
  let mut whole : Array (List Nat) := #[[], [], [], []]
  let mut part : Array (List Nat) := #[[], [], []]
  for turn in List.range times do
    for j in List.range 4 do
      -- Each time another way is the first.
      let at_ := (j + turn) % 4
      if h : at_ < orders.size then
        let o := orders[at_].2
        let (_, t) ← timed (run o)
        whole := whole.modify at_ (t :: ·)
        let (_, t) ← timed fun _ => passes o lim n c.guards turns
        part := part.modify at_ (t :: ·)
      else
        let (_, t) ← timed m51
        whole := whole.modify 3 (t :: ·)
  let t := turns.foldl (fun t turn => tally lim n c.guards turn t) {}
  let added := (turns.zip ends).foldl (fun k (a, b) => k + (b.added - a.st.added)) 0
  ensure (added ≤ t.divisions - t.vain) s!"{key}: more new facts than new rows"
  ensure (base.last.full || base.last.spent || added = t.divisions - t.vain) s!"{key}: a new row without a fact, though there was room"
  let mine ← orders.toList.mapM fun (_, o) => do return [← counted (run o), ← counted fun _ => passes o lim n c.guards turns]
  let show_ (a : Array (List Nat)) (i : Nat) : String := numbers (a.getD i []).reverse
  return "\t".intercalate ([r.name, c.name, reply base.found] ++
    [c.st.facts.length, c.st.lines.length, base.last.lines.length, turns.length, t.divisions, t.vain, t.carried, t.made, base.last.evicted].map toString ++ [show_ whole 3] ++
    ((List.range 3).flatMap fun i => [show_ whole i, show_ part i]) ++ [toString (← counted m51)] ++ mine.flatten.map toString)

end M133Measure

open M133Measure in
def main (args : List String) : IO Unit := do
  let [file, facts, times, edits] := args | throw (.userError "m133 FILE FACTS TIMES all|one")
  let lim : Limits := { facts := ← IO.ofExcept (number facts) }
  let times ← IO.ofExcept (number times)
  let rs ← (← IO.FS.lines file).mapM fun s => IO.ofExcept (readRequest s)
  IO.println ("\t".intercalate heads)
  for (r, i) in rs.zipIdx do
    let first := M51Retire.rounds lim r.unknowns r.guards lim.rounds lim.pivots (initial r.guards)
    let cs := cases i r.unknowns r.guards first.last
    for c in if edits = "one" then (cs[i % cs.length]?).toList else cs do IO.println (← one lim times r c)
