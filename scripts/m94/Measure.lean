import Std.Data.HashMap
import Cleap.Bridge.M94Again

/-!
# The measurement of step M94 (doc/TASK-LEAN-AFTER-811.md, M94)

`m94 FILE LIMIT TIMES` answers each stream of FILE in all ways of `PROTOCOL.md`, TIMES times. A line of the output: the name, the way, the nanoseconds of each time, and for each moment of
the stream the reply, with `*` in front if no search was made for it. The replies are `order`, `dead U W` with the counts of step M43, `links` and `none`. The way `rows` has the
cleaned rows of each moment instead.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M42Thin (negative simple)
open Cleap.Bridge.M43Order (Found Reach fewest)
open Cleap.Bridge.M52Norm (norm)
open Cleap.Bridge.M78Compare (cleaner impossible)
open Cleap.Bridge.M94Again

namespace M94Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

/-- The rows at the start, the newest one first, and those that come. -/
structure Stream where
  name : String
  unknowns : Nat
  start : List Row
  more : List Row

def readStream (s : String) : Except String Stream := do
  let [name, n, start, rows, _] := s.splitOn "\t" | throw s
  let rows ← (rows.splitOn ";").mapM readRow
  let start ← number start
  return ⟨name, ← number n, (rows.take start).reverse, rows.drop start⟩

/-! ## Replies -/

inductive Said where
  | found (f : Found)
  /-- The rows can't hold. -/
  | none

/-- A reply, and whether a search was made for it. -/
abbrev Step := Said × Bool

def Said.show : Said → String
  | .found (.order _) => "order"
  | .found (.dead u w) => s!"dead {u} {w}"
  | .found .links => "links"
  | .none => "none"

def Step.show (s : Step) : String := (if s.2 then "" else "*") ++ s.1.show

structure Query where
  limit : Nat
  links : Nat := 100000
  reach : Reach := .all

def hidden (n : Nat) : List Nat := (List.range n).drop 1

def ask (q : Query) (n : Nat) (kept : List Row) : Said := .found (seekClean cleaner fewest q.reach q.limit q.links n (hidden n) kept).1

/-! ## Ways -/

abbrev Table := Std.HashMap (Nat × List Row) Said

/-- The steps of a stream, for a state that is made at the start and changed by each row. -/
def follow {σ : Type} (first : List Row → σ × Step) (next : Row → σ → σ × Step) (s : Stream) : List Step :=
  let (st, r) := first s.start
  (s.more.foldl (fun (st, rs) row => let (st, r) := next row st; (st, r :: rs)) (st, [r])).2.reverse

def scratch (q : Query) (s : Stream) : List Step :=
  follow (fun rows => (rows, ask q s.unknowns (cleaner.clean rows), true)) (fun row rows => (row :: rows, ask q s.unknowns (cleaner.clean (row :: rows)), true)) s

def pushed (q : Query) (s : Stream) : List Step :=
  follow (fun rows => let kept := cleaner.clean rows; (kept, ask q s.unknowns kept, true)) (fun row kept => let kept := push row kept; (kept, ask q s.unknowns kept, true)) s

def idled (q : Query) (s : Stream) : List Step :=
  follow (fun rows => let kept := cleaner.clean rows; let r := ask q s.unknowns kept; ((kept, r), r, true))
    (fun row (kept, r) => match pushNew row kept with
      | none => ((kept, r), r, false)
      | some kept => let r := ask q s.unknowns kept; ((kept, r), r, true)) s

def contradiction : List Row → Bool
  | [r] => impossible r
  | _ => false

def noned (q : Query) (s : Stream) : List Step :=
  let answer (kept : List Row) : (List Row × Said) × Step := if contradiction kept then ((kept, .none), .none, false) else let r := ask q s.unknowns kept; ((kept, r), r, true)
  follow (fun rows => answer (cleaner.clean rows))
    (fun row (kept, r) => match r with
      | .none => ((kept, r), .none, false)
      | r => match pushNew row kept with
        | none => ((kept, r), r, false)
        | some kept => answer kept) s

/-- The table goes from one stream to the next. -/
def looked (q : Query) (table : Table) (s : Stream) : Table × List Step :=
  let answer (kept : List Row) (table : Table) : Table × Step :=
    let k := (s.unknowns, sorted kept)
    match table[k]? with
    | some r => (table, r, false)
    | none => let r := ask q s.unknowns kept; (table.insert k r, r, true)
  let kept := cleaner.clean s.start
  let (table, r) := answer kept table
  let (_, table, rs) := s.more.foldl (fun (kept, table, rs) row => let kept := push row kept; let (table, r) := answer kept table; (kept, table, r :: rs)) (kept, table, [r])
  (table, rs.reverse)

/-- `push` for the cleaner that compares only rows with the same coefficients. -/
def pushSame (row : Row) (kept : List Row) : List Row :=
  let r := norm row
  if negative r || kept.any (simple.from_ · r) then kept else r :: kept.filter fun q => !simple.from_ r q

def same (q : Query) (s : Stream) : List Step :=
  let ask (kept : List Row) : Said := .found (seekClean sameOnly fewest q.reach q.limit q.links s.unknowns (hidden s.unknowns) kept).1
  follow (fun rows => let kept := sameOnly.clean rows; let r := ask kept; ((kept, r), r, true))
    (fun row (kept, r) => match r with
      | .found (.dead ..) => ((kept, r), r, false)
      | _ => let kept := pushSame row kept; let r := ask kept; ((kept, r), r, true)) s

/-! ## The run -/

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

def ways (q : Query) : List (String × (Stream → List Step)) :=
  [("scratch", scratch q), ("push", pushed q), ("idle", idled q), ("none", noned q), ("same", same q), ("greedy", pushed { q with reach := .one }), ("links", pushed { q with links := 2 })]

def showRows (rows : List Row) : String := ";".intercalate (rows.map fun r => s!"{",".intercalate (r.1.map toString)}:{r.2}")

/-- The cleaned rows of each moment, for the check without Lean. -/
def moments (s : Stream) : List (List Row) :=
  let kept := cleaner.clean s.start
  (s.more.foldl (fun (kept, all) row => let kept := push row kept; (kept, kept :: all)) (kept, [kept])).2.reverse

end M94Measure

open M94Measure in
def main (args : List String) : IO Unit := do
  let [file, limit, times] := args | throw (.userError "m94 FILE LIMIT TIMES")
  let q : Query := { limit := ← IO.ofExcept (number limit) }
  let times ← IO.ofExcept (number times)
  let ss ← (← IO.FS.lines file).mapM fun s => IO.ofExcept (readStream s)
  let ways := (ways q).toArray
  let mut found : Array (Array (List M94Measure.Step × List Nat)) := ss.map fun _ => (ways.map fun _ => ([], [])).push ([], [])
  for turn in List.range times do
    let mut table : Table := {}
    for h : i in [0:ss.size] do
      let s := ss[i]
      let mut row := found[i]!
      for j in List.range (ways.size + 1) do
        -- Each time another way is the first.
        let at_ := (j + turn) % (ways.size + 1)
        if h : at_ < ways.size then
          let (r, t) ← timed fun _ => ways[at_].2 s
          row := row.modify at_ fun x => (r, t :: x.2)
        else
          let old := table
          table := {}
          let ((table', r), t) ← timed fun _ => looked q old s
          table := table'
          row := row.modify at_ fun x => (r, t :: x.2)
      found := found.set! i row
  let names := (ways.map (·.1)).push "lookup"
  for (s, row) in ss.zip found do
    for (name, steps, ts) in names.zip row do
      IO.println ("\t".intercalate [s.name, name, ",".intercalate (ts.reverse.map toString), "|".intercalate (steps.map M94Measure.Step.show)])
    IO.println ("\t".intercalate [s.name, "rows", "", "|".intercalate ((moments s).map showRows)])
