import Cleap.Bridge.M109Parents

/-!
# The measurement of step M109 (doc/TASK-LEAN-AFTER-928.md, M109)

`m109 FILE LIMIT TIMES` answers each request of FILE in both orders and in all ways of `PROTOCOL.md`, TIMES times. A line of the output has the columns of `heads`. For a case the lists
`named` (numbers of rows) and `left` (what is left of them when each is left out in turn) are there, and whether step M53 finds the row again among the named rows.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M53Mixed (Chain End Outcome run)
open Cleap.Bridge.M88Plan (made plan distinct)
open Cleap.Bridge.M109Parents

namespace M109Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Request where
  name : String
  unknowns : Nat
  rows : List Row

def readRequest (s : String) : Except String Request := do
  let [name, _, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

/-! ## Ways -/

variable {n : Nat} {rows : List Row}

/-- A look for the row, without evidence. -/
def look (o : Outcome n rows) : Bool := (firstRow o.out).isSome || match o.fin with
  | .residual _ _ l _ _ => (l.needs.findIdx? refused).isSome
  | _ => false

/-- The numbers from step M88's program. Beside a condition on remainders its last link is made here. -/
def planned (o : Outcome n rows) : Option (List Nat) := match firstRow o.out with
  | some k => some (plan true o.chain [k]).1
  | none => match o.fin with
    | .residual _ i l _ _ => (l.needs.findIdx? refused).map fun k => (plan true o.chain (((made l.magnitude i o.out)[k]?.map (·.1.uses)).getD [])).1
    | _ => none

inductive Seen where
  | found (b : Bool)
  | named (ks : Option (List Nat))

def Seen.ok : Seen → Bool
  | .found b => b
  | .named ks => ks.isSome

def Seen.numbers : Seen → List Nat
  | .named (some ks) => ks
  | _ => []

structure Way where
  name : String
  go : (limit n : Nat) → (order : List Nat) → (rows fewer : List Row) → Seen

def ways : Array Way := #[
  ⟨"run", fun limit n order rows _ => .found (look (run limit n order rows))⟩,
  ⟨"traced", fun limit n order rows _ => .named ((support (run limit n order rows)).map (·.named))⟩,
  ⟨"plan", fun limit n order rows _ => .named (planned (run limit n order rows))⟩,
  ⟨"again", fun limit n order _ fewer => .found (look (run limit n order fewer))⟩]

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

/-- What is left of the named rows if each is left out in turn, as long as the row is still found, and how many of them can go alone. -/
def shrink (limit n : Nat) (order : List Nat) (rows : List Row) (ks : List Nat) : List Nat × Nat :=
  let still (ks : List Nat) : Bool := look (run limit n order (chosen ks rows))
  (ks.foldl (fun left k => let less := left.filter (· != k); if still less then less else left) ks, ks.countP fun k => still (ks.filter (· != k)))

def reason {m : Nat} {rows : List Row} : End m rows → String
  | .complete => "complete"
  | .residual .. => "residual"
  | .wide .. => "wide"
  | .absent .. => "absent"

def heads : List String := ["name", "order", "end", "links", "magnitude", "rows", "found", "refound", "alone", "named", "left", "objects"] ++ ways.toList.map (·.name)

def numbers (ks : List Nat) : String := ",".intercalate (ks.map toString)

def one (r : Request) (limit times : Nat) (name : String) (order : List Nat) : IO String := do
  let n := r.unknowns
  let o := run limit n order r.rows
  let ks := ((support o).map (·.named)).getD []
  let fewer := chosen ks r.rows
  unless ks.all (· < r.rows.length) do throw (.userError s!"{r.name}: out of range")
  let mut ts : Array (List Nat) := ways.map fun _ => []
  for turn in List.range times do
    for j in List.range ways.size do
      -- Each time another way is the first.
      let at_ := (j + turn) % ways.size
      if h : at_ < ways.size then
        let (s, t) ← timed fun _ => ways[at_].go limit n order r.rows fewer
        ts := ts.modify at_ (t :: ·)
        if at_ < 3 && s.ok != look o then throw (.userError s!"{r.name}: {ways[at_].name} differs")
        if (at_ == 1 || at_ == 2) && s.numbers.mergeSort != ks.mergeSort then throw (.userError s!"{r.name}: {ways[at_].name} names {s.numbers}, not {ks}")
  let objects ← ways.toList.mapM fun w => counted fun _ => w.go limit n order r.rows fewer
  let (left, alone) := shrink limit n order r.rows ks
  let again := !ks.isEmpty && look (run limit n order fewer)
  return "\t".intercalate ([r.name, name, reason o.fin, toString (links o.chain), toString (o.chain.magnitudes.foldl max 1), toString r.rows.length, toString (look o), toString again,
    toString alone, numbers ks, numbers left, numbers objects] ++ ts.toList.map fun t => numbers t.reverse)

end M109Measure

open M109Measure in
def main (args : List String) : IO Unit := do
  let [file, limit, times] := args | throw (.userError "m109 FILE LIMIT TIMES")
  let limit ← IO.ofExcept (number limit)
  let times ← IO.ofExcept (number times)
  let rs ← (← IO.FS.lines file).mapM fun s => IO.ofExcept (readRequest s)
  IO.println ("\t".intercalate heads)
  for r in rs do
    let up := (List.range r.unknowns).drop 1
    IO.println (← one r limit times "up" up)
    IO.println (← one r limit times "down" up.reverse)
