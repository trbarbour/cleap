import Cleap.Bridge.M173Refute
import Cleap.Bridge.NegFind

/-!
# The measurement of step M173 (doc/TASK-LEAN-AFTER-1314.md, M173)

A line of FILE is a request: its name, the number of unknowns, the rows. `m173 time FILE LIMIT TIMES` answers each in all ways of `PROTOCOL.md` and prints the median time of each way in ns.
`m173 trace FILE LIMIT` prints how step M53 ends, the links, rows and left-out rows of the new search after it, what each way answers, and the small objects that it makes.
-/

open Cleap.Bridge.M23Round (check Rule Derivation)
open Cleap.Bridge.M25Box (Row)
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M53Mixed (run Outcome)
open Cleap.Bridge.M125Lazy (shows)
open Cleap.Bridge.M160Replay (Wide evidence)
open Cleap.Bridge.M173Refute
open Cleap.Bridge

namespace M173Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Request where
  name : String
  unknowns : Nat
  rows : List Row
  wide : Wide unknowns rows

def readRequest (s : String) : Except String Request := do
  let [name, n, rows] := s.splitOn "\t" | throw s
  let n ← number n
  let rows ← (rows.splitOn ";").mapM readRow
  if h : Wide n rows then return ⟨name, n, rows, h⟩ else throw s!"{name}: a row with a wrong number of unknowns"

/-- What a way says. A derivation is one for the original rows, and it is checked again by who prints it. -/
inductive Answer where
  | none (why : String)
  | point
  | proof (D : Derivation)

/-- All unknowns but the first, as in steps M125 to M169. -/
def orderOf (n : Nat) : List Nat := List.range' 1 (n - 1)

/-- For `seen`. -/
def passes : Nat := 3

def ofStop : Stop → String
  | .settled => "s"
  | .finished => "f"
  | .wide _ => "w"
  | .before => "b"

/-- Step M23's check, run on a derivation. `Good` has a proof that the check accepts it, but a proof does no work when compiled, and `oneSum` and the finders do run the check. -/
def checked (r : Request) (D : Derivation) : Answer := if check r.unknowns (consOf r.rows) D = Option.none then .proof D else .none "x"

/-- Step M53 and step M160's derivation, as step M169's `once`. -/
def m53 (limit : Nat) (r : Request) : Answer :=
  let o := run limit r.unknowns (orderOf r.unknowns) r.rows
  if h : shows o = true then checked r (evidence o r.wide h).1 else .none "."

def on (c : Care) (limit : Nat) (r : Request) : Answer := match onward c limit (run limit r.unknowns (orderOf r.unknowns) r.rows) r.wide with
  | .ok D => checked r D.1
  | .error e => .none (ofStop e)

/-- `w`, unless a solution is seen first. -/
def unseen (w : Request → Answer) (r : Request) : Answer := if seen r.unknowns r.rows passes then .none "o" else w r

/-- The new search from the start, without step M53. -/
def direct (limit : Nat) (r : Request) : Answer := match refute .tidy limit r.unknowns (List.range r.unknowns) r.rows r.wide with
  | .ok D => checked r D.1
  | .error e => .none (ofStop e)

/-- Step M30's finder with its own limits. -/
def m30 (r : Request) : Answer := match (M30Bound.find {} r.unknowns (consOf r.rows)).1 with
  | .excluded D _ => .proof D
  | .point .. => .point
  | .stopped .closed => .none "c"
  | .stopped _ => .none "l"

/-- The search of `#logic_neg_find` with the command's limits. -/
def bounded (r : Request) : Answer := match (M144Stops.look r.unknowns (consOf r.rows) NegFind.commandLimits ()).1 with
  | .no D => .proof D
  | .yes _ => .point
  | .stopped .closed => .none "c"
  | .stopped _ => .none "l"

/-- One sum of rows, by the simplex method, with step M30's limit for its steps. -/
def sum (r : Request) : Answer := match oneSum 1000 r.unknowns r.rows with
  | some D => .proof D.1
  | none => .none "."

/-- Step M53, and one sum where it shows nothing: `joined`, and the check where `joined` only has a proof. -/
def both (limit : Nat) (r : Request) : Answer :=
  let o := run limit r.unknowns (orderOf r.unknowns) r.rows
  if h : shows o = true then checked r (evidence o r.wide h).1 else sum r

def ways (limit : Nat) : Array (Request → Answer) := #[m53 limit, on .plain limit, on .tidy limit, direct limit, unseen (m53 limit), unseen (on .tidy limit), m30, bounded, unseen m30, unseen bounded, sum, unseen sum, unseen (both limit)]

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- The time until the whole answer is there. -/
def timed (f : Unit → Answer) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← force f
  return (← IO.monoNanosNow) - t0

def counted (f : Unit → Answer) : IO Nat := do
  let t0 ← IO.getNumHeartbeats
  let _ ← force f
  return (← IO.getNumHeartbeats) - t0

def median (xs : List Nat) : Nat := (xs.toArray.qsort (· < ·))[xs.length / 2]?.getD 0

def measure (limit times j : Nat) (r : Request) : IO Unit := do
  let ways := ways limit
  let mut ts : Array (List Nat) := ways.map fun _ => []
  for turn in List.range times do
    for k in List.range ways.size do
      let at_ := (k + turn + j) % ways.size
      if h : at_ < ways.size then
        let t ← timed fun _ => ways[at_] r
        ts := ts.modify at_ (t :: ·)
  IO.println ("\t".intercalate (r.name :: ts.toList.map (toString ∘ median)))

def size (c : Int) : Nat := if c = 0 then 0 else Nat.log2 c.natAbs + 1

/-- The bits of the largest number of a derivation, with its factors and its divisors. -/
def largest (D : Derivation) : Nat := D.lines.foldl (init := 0) fun m l =>
  let how := match l.how with
    | .sum ps => ps.foldl (fun m p => max m (size p.1)) 0
    | .div d _ => size d
  l.says.1.foldl (fun m c => max m (size c)) (max (max m how) (size l.says.2))

def Answer.show (r : Request) : Answer → IO String
  | .none why => return why
  | .point => return "y"
  | .proof D => if check r.unknowns (consOf r.rows) D = Option.none then return s!"p{D.lines.length}/{largest D}" else throw (IO.userError s!"{r.name}: a derivation is refused")

/-- How step M53 ends: `!` for a contradiction, `c` if all unknowns of the order are out and nothing shows, `r` at a condition on remainders, `w` over the limit of rows. -/
def ending (limit : Nat) (r : Request) : String :=
  let o := run limit r.unknowns (orderOf r.unknowns) r.rows
  if shows o then "!" else match o.fin with
    | .complete => "c"
    | .residual .. => "r"
    | .wide .. => "w"
    | .absent _ => "a"

/-- What `refute` does with these rows: the links, the rows that they leave, and those of them that `tidied` leaves out. It goes the same way. -/
def tally (c : Care) (limit : Nat) {n : Nat} : (left : Nat) → (order : List Nat) → (rows : List Row) → Wide n rows → Nat × Nat × Nat
  | left + 1, i :: is, rows, hw =>
    if (M109Parents.firstRow rows).isSome || settled rows then (0, 0, 0) else
    let ss := seats hw
    let (i, is) := c.next ss i is
    if limit < count i ss then (0, 0, 0) else
    if hi : i < n then
      let all := (split i ss).link i hi
      let made := match c with
        | .plain => all
        | .tidy => tidied all
      let (links, rows, out) := tally c limit left is (made.map Made.row) (made_wide hw made)
      (links + 1, rows + all.length, out + (all.length - made.length))
    else (0, 0, 0)
  | _, _, _, _ => (0, 0, 0)

/-- The same after step M53, where `onward` goes on. -/
def past (c : Care) (limit : Nat) (r : Request) : String :=
  let o := run limit r.unknowns (orderOf r.unknowns) r.rows
  let from_ := fun i => tally c limit o.m (places o.m i) o.out (M160Replay.out_wide o.chain r.wide)
  let (links, rows, out) := if shows o then (0, 0, 0) else match o.fin with
    | .complete => from_ none
    | .residual _ i _ _ _ => from_ (some i)
    | _ => (0, 0, 0)
  s!"{links}/{rows}/{out}"

def trace (limit : Nat) (r : Request) : IO Unit := do
  let ways := (ways limit).toList
  let said ← ways.mapM fun w => (w r).show r
  let objects ← ways.mapM fun w => counted fun _ => w r
  IO.println ("\t".intercalate ([r.name, ending limit r, past .plain limit r, past .tidy limit r] ++ said ++ objects.map toString))

def main (args : List String) : IO Unit := do
  let requests := fun (file : String) => do (← IO.FS.lines file).mapM fun t => IO.ofExcept (readRequest t)
  let numeral := fun (s : String) => IO.ofExcept (number s)
  match args with
  | ["trace", file, limit] => for r in ← requests file do trace (← numeral limit) r
  | ["time", file, limit, times] => for (r, j) in (← requests file).zipIdx do measure (← numeral limit) (← numeral times) j r
  | _ => throw (.userError "m173 trace FILE LIMIT | m173 time FILE LIMIT TIMES")

end M173Measure

def main := M173Measure.main
