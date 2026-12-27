import Cleap.Bridge.M114Keep

/-!
# The measurement of step M114 (doc/TASK-LEAN-AFTER-928.md, M114)

`m114 FILE LIMIT TIMES` answers each stream of FILE in all ways of `PROTOCOL.md`, TIMES times. A line of the output: the name, the way, the request (`reply` or `shown`), for each moment the median
of the nanoseconds, and for each moment what is seen. After them come lines with `trace`: what was carried over, the rows that are named, the numbers kept, and why a derivation was lost.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding Holds
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M35Chain (Stop)
open Cleap.Bridge.M78Compare (cleaner)
open Cleap.Bridge.M88Plan (translate)
open Cleap.Bridge.M89Stop (never)
open Cleap.Bridge.M99Keep (Kept)
open Cleap.Bridge.M105Carry (Gone)
open Cleap.Bridge.M114Keep

namespace M114Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

/-- How the rows change. -/
inductive Change where
  /-- One more, in front. -/
  | add (s : Row)
  /-- The one at this place goes. -/
  | drop (at_ : Nat)
  | turn (rows : List Row)

structure Stream where
  name : String
  unknowns : Nat
  start : List Row
  changes : List Change

def readChange (s : String) : Except String Change := do
  let [_, how, rows] := s.splitOn "@" | throw s
  let rows ← (rows.splitOn ";").mapM readRow
  match how.splitOn ":", rows with
  | ["add"], r :: _ => return .add r
  | ["drop", i], _ => return .drop (← number i)
  | ["turn"], rows => return .turn rows
  | _, _ => throw s

def readStream (s : String) : Except String Stream := do
  let name :: n :: start :: changes := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (start.splitOn ";").mapM readRow, ← changes.mapM readChange⟩

/-! ## What is seen -/

/-- An ordinary reply, or no solution, and then the lines of the derivation if one was asked for. -/
inductive Seen where
  | complete
  | residual
  | rows (needed : Nat)
  | coefficient
  | absent
  | gone (lines : Option Nat)

def Seen.show : Seen → String
  | .complete => "complete"
  | .residual => "residual"
  | .rows k => s!"rows {k}"
  | .coefficient => "coefficient"
  | .absent => "absent"
  | .gone none => "gone"
  | .gone (some k) => s!"gone {k}"

def ofStop : Stop → Seen
  | .unsupported .. => .coefficient
  | .rows _ _ needed => .rows needed
  | .absent .. => .absent

variable {limit n : Nat} {order : List Nat}

def Change.on : Change → List Row → List Row
  | .add s, rows => s :: rows
  | .drop i, rows => rows.eraseIdx i
  | .turn rows, _ => rows

/-- How a way begins and goes on, and what it says: the reply alone, or with a derivation. The type says for which rows a state is. -/
structure Way where
  name : String
  asks : List Bool
  σ : (limit n : Nat) → List Nat → List Row → Type
  start : {limit n : Nat} → {order : List Nat} → (rows : List Row) → σ limit n order rows
  next : {limit n : Nat} → {order : List Nat} → {rows : List Row} → σ limit n order rows → (c : Change) → σ limit n order (c.on rows)
  seen : (shown : Bool) → {limit n : Nat} → {order : List Nat} → {rows : List Row} → σ limit n order rows → Seen

theorem erased {rows : List Row} {i : Nat} (h : i < rows.length) : rows = rows.take i ++ rows[i] :: rows.drop (i + 1) := by
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]

variable {k : Keeper}

def step {rows : List Row} (st : Held k limit n order rows) : (c : Change) → Held k limit n order (c.on rows)
  | .add s => st.add s
  | .drop i =>
    if h : i < rows.length then
      have st : Held k limit n order (rows.take i ++ rows[i] :: rows.drop (i + 1)) := erased h ▸ st
      have st := st.drop
      have e : rows.eraseIdx i = rows.take i ++ rows.drop (i + 1) := List.eraseIdx_eq_take_drop_succ rows i
      show Held k limit n order (rows.eraseIdx i) from e ▸ st
    else .start k limit n order (rows.eraseIdx i)
  | .turn rows' => st.turn rows'

def lines {rows : List Row} (d : Option (Good n rows)) : Nat := d.elim 0 (·.1.lines.length + 1)

/-- `show_` is the derivation that the evidence has for its rows. 0 lines are none. -/
def keeps (name : String) (k : Keeper) (asks : List Bool) (show_ : {n : Nat} → {rows : List Row} → (limit : Nat) → List Nat → k.E n rows → Option (Good n rows)) : Way where
  name := name
  asks := asks
  σ := Held k
  start := .start k _ _ _
  next := step
  seen shown {limit _ order _} st := match st with
    | .gone e => .gone (if shown then some (lines (show_ limit order e)) else none)
    | .live _ _ _ _ (.ok _) _ => .complete
    | .live _ _ _ _ (.error s) _ => ofStop s

/-- From the names: on the used rows alone, and otherwise on all rows. -/
def fromNames {rows : List Row} (limit : Nat) (order : List Nat) (g : Gone n rows) : Option (Good n rows) :=
  match again? limit n order g.used rows with
  | some D => some D
  | none => match Held.start whole limit n order rows with
    | .gone e => Cert.shown e
    | .live .. => none

/-- Step M53's outcome, with the derivation for the first row that can't hold. Beside a condition on remainders there is none here. -/
def fresh (shown : Bool) (limit n : Nat) (order : List Nat) (rows : List Row) : Seen :=
  let o := Cleap.Bridge.M53Mixed.run limit n order rows
  let beside := match o.fin with
    | .residual _ _ l _ _ => (Cleap.Bridge.M89Stop.Mixed.lookNeeds l.needs).isSome
    | _ => false
  match o.out.findIdx? never with
  | some i => .gone (if shown then
      let D := translate true o.chain ⟨[], .row i⟩
      some (if check n (consOf rows) D = none then D.lines.length + 1 else 0) else none)
  | none => if beside then .gone (if shown then some 0 else none) else match o.fin with
    | .complete => .complete
    | .residual .. => .residual
    | .wide _ needed => .rows needed
    | .absent _ => .absent

def ways : List Way := [
  ⟨"fresh", [false, true], fun _ _ _ _ => Bool → Seen, fun {limit n order} rows shown => fresh shown limit n order rows, fun {limit n order rows} _ c shown => fresh shown limit n order (c.on rows),
    fun shown {_ _ _ _} st => st shown⟩,
  keeps "nothing" nothing [false] fun _ _ _ => none,
  keeps "parents" parents [false, true] fromNames,
  keeps "whole" whole [false, true] fun _ _ e => Cert.shown e,
  keeps "small" small [false, true] fun _ _ e => Cert.shown e]

/-! ## The run -/

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- Each moment with its time. The reply is looked at before the clock is. -/
def Way.follow (w : Way) (shown : Bool) (limit : Nat) (s : Stream) : IO (List (Seen × Nat)) := do
  let order := (List.range s.unknowns).drop 1
  let t0 ← IO.monoNanosNow
  let st ← force fun _ => w.start (limit := limit) (n := s.unknowns) (order := order) s.start
  let r ← force fun _ => w.seen shown st
  let t1 ← IO.monoNanosNow
  let rec go {rows : List Row} (st : w.σ limit s.unknowns order rows) : List Change → IO (List (Seen × Nat))
    | [] => return []
    | c :: cs => do
      let t0 ← IO.monoNanosNow
      let st ← force fun _ => w.next st c
      let r ← force fun _ => w.seen shown st
      let t1 ← IO.monoNanosNow
      return (r, t1 - t0) :: (← go st cs)
  return (r, t1 - t0) :: (← go st s.changes)

def median (xs : List Nat) : Nat := (xs.mergeSort)[xs.length / 2]?.getD 0

/-! ## The trace, without the clock -/

def numbers (rows : List Row) : Nat := (rows.map fun r => r.1.length + 1).sum
/-- Each line's row, its multipliers or divisor, and its sources. -/
def linesSize (D : Derivation) : Nat := (D.lines.map fun l => l.says.1.length + 1 + match l.how with | .sum ps => 2 * ps.length | .div .. => 2).sum + 1
def keptSize (K : Kept n) : Nat := numbers (K.rows.map fun c => (c.cs, c.k)) + linesSize K.how

def showRows (rows : List Row) : String := ";".intercalate (rows.map fun r => s!"{",".intercalate (r.1.map toString)}:{r.2}")

def why (K : Kept n) (rows : List Row) : String := match after K (consOf rows) with
  | .ok _ => "ok"
  | .error (.row _) => "row"
  | .error (.refused (.last (.holds k))) => s!"holds {k}"
  | .error (.refused _) => "other"

/-- For each moment: `first` where the evidence is new, `kept` where it was carried over, `more` after a row more, `-` for an ordinary reply. Then what `note` says of the evidence, and `lost` of the old one. -/
def trace (k : Keeper) (note : {n : Nat} → {rows : List Row} → k.E n rows → String) (lost : {n : Nat} → {rows : List Row} → k.E n rows → List Row → String) (limit : Nat) (s : Stream) : List String :=
  let order := (List.range s.unknowns).drop 1
  let say {rows : List Row} (how : String) : Held k limit s.unknowns order rows → String
    | .gone e => s!"{how}/{note e}"
    | .live .. => "-/"
  let rec go {rows : List Row} (st : Held k limit s.unknowns order rows) : List Change → List String
    | [] => []
    | c :: cs =>
      let st' := step st c
      let (how, old) := match st, c with
        | .gone _, .add _ => ("more", "")
        | .gone e, c => (if (k.turn e (c.on rows)).isSome then "kept" else "first", lost e (c.on rows))
        | .live .., _ => ("first", "")
      s!"{say how st'}/{old}" :: go st' cs
  let st := Held.start k limit s.unknowns order s.start
  s!"{say "first" st}/" :: go st s.changes

def certNote {rows : List Row} (e : Cert n rows) : String := match e.kept.get with
  | some K => toString (keptSize K)
  | none => "none"

def certLost {rows : List Row} (e : Cert n rows) (rows' : List Row) : String := match e.kept.get with
  | some K => why K rows'
  | none => "none"

/-- Step M89's driver as it is, in each moment. -/
def driver (limit : Nat) (s : Stream) : List String :=
  let order := (List.range s.unknowns).drop 1
  let one (rows : List Row) : String := Seen.show <| match Cleap.Bridge.M89Stop.run .made cleaner limit s.unknowns order rows with
    | .complete _ => .complete
    | .impossible _ => .gone none
    | .stopped s => ofStop s
  let rec go (rows : List Row) : List Change → List String
    | [] => []
    | c :: cs => one (c.on rows) :: go (c.on rows) cs
  one s.start :: go s.start s.changes

end M114Measure

open M114Measure in
def main (args : List String) : IO Unit := do
  let [file, limit, times] := args | throw (.userError "m114 FILE LIMIT TIMES")
  let limit ← IO.ofExcept (number limit)
  let times ← IO.ofExcept (number times)
  let ways := (ways.flatMap fun w => w.asks.map (w, ·)).toArray
  for text in ← IO.FS.lines file do
    let s ← IO.ofExcept (readStream text)
    let mut found : Array (List (List (Seen × Nat))) := ways.map fun _ => []
    for turn in List.range times do
      for j in List.range ways.size do
        -- Each time another way is the first.
        let at_ := (j + turn) % ways.size
        if h : at_ < ways.size then
          let (w, shown) := ways[at_]
          let r ← w.follow shown limit s
          found := found.modify at_ (r :: ·)
    for ((w, shown), rs) in ways.zip found do
      let times := (List.range (s.changes.length + 1)).map fun i => median (rs.filterMap fun r => r[i]?.map (·.2))
      IO.println ("\t".intercalate [s.name, w.name, if shown then "shown" else "reply", ",".intercalate (times.map toString), "|".intercalate ((rs.headD []).map (·.1.show))])
    IO.println ("\t".intercalate [s.name, "driver", "trace", "", "|".intercalate (driver limit s)])
    IO.println ("\t".intercalate [s.name, "parents", "trace", "", "|".intercalate (trace parents (fun g => showRows (Gone.used g)) (fun _ _ => "") limit s)])
    IO.println ("\t".intercalate [s.name, "whole", "trace", "", "|".intercalate (trace whole certNote certLost limit s)])
    IO.println ("\t".intercalate [s.name, "small", "trace", "", "|".intercalate (trace small certNote certLost limit s)])
