import Cleap.Bridge.M119Retry

/-!
# The measurement of step M119 (doc/TASK-LEAN-AFTER-976.md, M119)

`m119 FILE FACTS TIMES` runs the search with at most FACTS active facts on each request of FILE, makes the edits of `PROTOCOL.md` and goes on in all ways, TIMES times. The first line names the
columns. `guards`, `facts` and `table` are those after the edit, the table before it is settled, for the check without Lean.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge
open Cleap.Bridge.M23Round hiding Rule
open Cleap.Bridge.M30Bound (implied)
open Cleap.Bridge.M51Retire hiding rounds
open Cleap.Bridge.M119Retry

namespace M119Measure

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
def showRow (r : Row) : String := s!"{",".intercalate (r.1.map toString)}:{r.2}"
def showRows (rs : List Row) : String := ";".intercalate (rs.map showRow)
def showTable (t : Table) : String := ";".intercalate (t.map fun g => s!"{showRow g.row}/{numbers (g.tried.map (·.divisor))}")

/-! ## Edits -/

/-- An edited state, for its guards. -/
structure Case where
  name : String
  guards : List Con
  st : State

def ofEdit (n : Nat) (gs : List Con) (st : State) (name : String) (e : Edit) : Case := ⟨name, e.on gs, edited e n gs st⟩

/-- The edits of `PROTOCOL.md`, for the request with this number. -/
def cases (number n : Nat) (gs : List Con) (st : State) : List Case :=
  let i := number % gs.length
  let derived := st.facts.zipIdx.filter fun (f, _) => derived f.src
  let put (name : String) (f : Con → Con) : List Case := (gs[i]?.map fun c => ofEdit n gs st name (.put i (f c))).toList
  [ofEdit n gs st "drop" (.drop i)] ++ put "looser" (fun c => { c with k := c.k - 1 }) ++ put "tighter" (fun c => { c with k := c.k + 1 }) ++
    put "coefficient" (fun c => { c with cs := c.cs.modify (number % n) (· + 1) }) ++
    (derived[number % derived.length]?.map fun (_, k) => (⟨"leave", gs, leave k st⟩ : Case)).toList

/-! ## Ways -/

/-- **A wrong table**, by places: the divisors that were tried with the fact of a source are taken for those of the fact that has the source now. -/
def byPlace (old : State) (t : Table) (now : State) : Table := now.facts.filterMap fun f =>
  (old.facts.find? (·.src = f.src)).bind fun g => (t.find? (·.row = g.row)).map fun group =>
    ⟨f.row, group.tried.map fun a => ⟨a.divisor, divide a.divisor f.row, Cleap.Bridge.M80Search.implied_self _⟩⟩

def reply {n : Nat} {gs : List Con} : Found n gs → String
  | .replied (.excluded D _) => s!"excluded {D.lines.length}"
  | .replied (.point y ..) => s!"point {numbers y}"
  | .replied (.stopped .closed) => "closed"
  | .replied (.stopped .rounds) => "rounds"
  | .replied (.stopped .pivots) => "pivots"
  | .replied (.stopped .facts) => "facts"
  | .replied (.stopped (.refused _)) => "refused"
  | .archive => "archive"

/-- What can be seen at the end. -/
structure End where
  reply : String
  facts : List Row
  lines : List Line
  looked : Nat
  skipped : Nat
  lost : Nat

def End.same (a b : End) : Bool := a.reply = b.reply && a.facts = b.facts && a.lines = b.lines

def ofM51 {n : Nat} {gs : List Con} (d : M51Retire.Done n gs) : End := ⟨reply d.found, d.last.facts.map (·.row), d.last.lines, 0, 0, 0⟩
def ofDone {n : Nat} {gs : List Con} (d : M119Retry.Done n gs) : End := { ofM51 d.done with looked := d.looked, skipped := d.skipped, lost := d.lost }

structure Way where
  name : String
  go : (lim : Limits) → (n : Nat) → (old : State) → (t : Table) → (c : Case) → End

def with_ (rule : Rule) (lim : Limits) (n : Nat) (c : Case) (t : Table) : End := ofDone (rounds rule lim n c.guards lim.rounds lim.pivots ⟨c.st, t, 0, 0, 0⟩)

def ways : Array Way := #[
  ⟨"m51", fun lim n _ _ c => ofM51 (M51Retire.rounds lim n c.guards lim.rounds lim.pivots c.st)⟩,
  ⟨"clear", fun lim n _ _ c => with_ .clear lim n c []⟩,
  ⟨"named", fun lim n _ t c => with_ .named lim n c (settle .named c.st.facts t)⟩,
  ⟨"exact", fun lim n _ t c => with_ .exact lim n c (settle .exact c.st.facts t)⟩]

def wrong : List Way := [
  ⟨"unsettled", fun lim n _ t c => with_ .exact lim n c t⟩,
  ⟨"place", fun lim n old t c => with_ .exact lim n c (byPlace old t c.st)⟩]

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

def heads : List String := ["name", "edit", "unknowns", "before", "facts0", "kept", "lines0", "lines", "attempts", "named", "exact"] ++
  (ways.toList.flatMap fun w => [w.name ++ " reply", w.name ++ " work", w.name ++ " ns"]) ++ ["objects"] ++ wrong.map (·.name) ++ ["guards", "facts", "table"]

def ensure (ok : Bool) (what : String) : IO Unit := unless ok do throw (.userError what)

def one (lim : Limits) (times : Nat) (r : Request) (old : State) (t : Table) (before : String) (c : Case) : IO String := do
  let n := r.unknowns
  ensure (firstWrong n c.guards c.st.lines 0 c.st.lines = none && c.st.facts.all fun f => (M23Round.find n c.guards c.st.lines c.st.lines.length f.src).toOption = some f.row)
    s!"{r.name} {c.name}: the archive"
  let mut ts : Array (List Nat) := ways.map fun _ => []
  let ends := ways.map fun w => w.go lim n old t c
  for turn in List.range times do
    for j in List.range ways.size do
      -- Each time another way is the first.
      let at_ := (j + turn) % ways.size
      if h : at_ < ways.size then
        let (e, t) ← timed fun _ => ways[at_].go lim n old t c
        ts := ts.modify at_ (t :: ·)
        ensure ((ends[0]?.map (·.same e)).getD false) s!"{r.name} {c.name}: {ways[at_].name} differs"
  let objects ← ways.toList.mapM fun w => counted fun _ => w.go lim n old t c
  let bad := wrong.map fun w =>
    let e := w.go lim n old t c
    if (ends[0]?.map (·.same e)).getD false then "same" else if (ends[0]?.map (·.reply == e.reply)).getD false then "other facts" else e.reply
  let shown := (ends.zip ts).toList.flatMap fun (e, ts) => [e.reply, numbers [e.looked, e.skipped, e.lost], numbers ts.reverse]
  return "\t".intercalate ([r.name, c.name, toString n, before] ++
    [old.facts.length, c.st.facts.length, old.lines.length, c.st.lines.length, t.size, (settle .named c.st.facts t).size, (settle .exact c.st.facts t).size].map toString ++ shown ++
    [numbers objects] ++ bad ++ [showRows (c.guards.map fun g => (g.cs, g.k)), showRows (c.st.facts.map (·.row)), showTable t])

end M119Measure

open M119Measure in
def main (args : List String) : IO Unit := do
  let [file, facts, times] := args | throw (.userError "m119 FILE FACTS TIMES")
  let lim : Limits := { facts := ← IO.ofExcept (number facts) }
  let times ← IO.ofExcept (number times)
  let rs ← (← IO.FS.lines file).mapM fun s => IO.ofExcept (readRequest s)
  IO.println ("\t".intercalate heads)
  for (r, i) in rs.zipIdx do
    let d := rounds .exact lim r.unknowns r.guards lim.rounds lim.pivots ⟨initial r.guards, [], 0, 0, 0⟩
    let e := M51Retire.rounds lim r.unknowns r.guards lim.rounds lim.pivots (initial r.guards)
    ensure ((ofM51 e).same (ofDone d)) s!"{r.name}: the first search differs"
    if d.table.size = 0 then IO.println s!"{r.name}\tnone\t{reply e.found}" else
      for c in cases i r.unknowns r.guards d.done.last do IO.println (← one lim times r d.done.last d.table (reply e.found) c)
