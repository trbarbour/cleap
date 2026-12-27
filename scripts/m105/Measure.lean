import Cleap.Bridge.M105Carry

/-!
# The measurement of step M105 (doc/TASK-LEAN-AFTER-867.md, M105)

`m105 FILE LIMIT TIMES` answers each stream of FILE in all ways of `PROTOCOL.md`, TIMES times. A line of the output: the name, the way, the nanoseconds of each time, and for each moment the
reply: `complete`, `residual`, `rows N`, `coefficient`, or `gone USED` with the number of rows that the evidence names. After the ways comes the lines `names` and `names all`, with the rows
of the evidence of `core` and `all`.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M35Chain (Stop)
open Cleap.Bridge.M78Compare (cleaner)
open Cleap.Bridge.M89Stop (look look_none)
open Cleap.Bridge.M94Again (Same pushNew pushNew_push pushNew_idle clean_push)
open Cleap.Bridge.M105Carry

namespace M105Measure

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
  let rows ← (rows.splitOn ";").mapM fun s => if s.isEmpty then throw "no row" else readRow s
  match how.splitOn ":", rows with
  | ["add"], r :: _ => return .add r
  | ["drop", i], _ => return .drop (← number i)
  | ["turn"], rows => return .turn rows
  | _, _ => throw s

def readStream (s : String) : Except String Stream := do
  let name :: n :: start :: changes := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (start.splitOn ";").mapM readRow, ← changes.mapM readChange⟩

/-! ## Replies -/

inductive Said where
  | complete
  | residual
  | rows (needed : Nat)
  | coefficient
  | absent
  /-- The number is worked out for the output only. -/
  | gone (used : Thunk Nat)

def Said.show : Said → String
  | .complete => "complete"
  | .residual => "residual"
  | .rows k => s!"rows {k}"
  | .coefficient => "coefficient"
  | .absent => "absent"
  | .gone k => s!"gone {k.get}"

def ofStop : Stop → Said
  | .unsupported .. => .coefficient
  | .rows _ _ needed => .rows needed
  | .absent .. => .absent

variable {limit n : Nat} {order : List Nat}

def said {rows : List Row} : State limit n order rows → Said
  | .gone g => .gone (.mk fun _ => g.used.length)
  | .live _ _ _ _ (.ok _) _ => .complete
  | .live _ _ _ _ (.error s) _ => ofStop s

/-! ## Ways: a state for some rows, and one change -/

/-- The rows after a change. -/
def Change.on : Change → List Row → List Row
  | .add s, rows => s :: rows
  | .drop i, rows => rows.eraseIdx i
  | .turn rows, _ => rows

/-- How a way begins and goes on. The type says for which rows a state is. -/
structure Way where
  name : String
  σ : (limit n : Nat) → List Nat → List Row → Type
  start : {limit n : Nat} → {order : List Nat} → (rows : List Row) → σ limit n order rows
  next : {limit n : Nat} → {order : List Nat} → {rows : List Row} → σ limit n order rows → (c : Change) → σ limit n order (c.on rows)
  said : {limit n : Nat} → {order : List Nat} → {rows : List Row} → σ limit n order rows → Said

theorem erased {rows : List Row} {i : Nat} (h : i < rows.length) : rows = rows.take i ++ rows[i] :: rows.drop (i + 1) := by
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]

/-- This step's changes. -/
def core {rows : List Row} (st : State limit n order rows) : (c : Change) → State limit n order (c.on rows)
  | .add s => st.add s
  | .drop i =>
    if h : i < rows.length then
      have st : State limit n order (rows.take i ++ rows[i] :: rows.drop (i + 1)) := erased h ▸ st
      have st := st.drop
      have e : rows.eraseIdx i = rows.take i ++ rows.drop (i + 1) := List.eraseIdx_eq_take_drop_succ rows i
      show State limit n order (rows.eraseIdx i) from e ▸ st
    else .start limit n order (rows.eraseIdx i)
  | .turn rows' => st.turn rows'

/-- "No solution" is forgotten. -/
def reuse {rows : List Row} (st : State limit n order rows) (c : Change) : State limit n order (c.on rows) :=
  match st with
  | .gone _ => .start limit n order (c.on rows)
  | st => core st c

/-- Evidence that names all rows of the system in which it was found. -/
def whole {rows : List Row} : State limit n order rows → State limit n order rows
  | .gone g => .gone ⟨.pure rows, g.excl, fun _ h => h⟩
  | st => st

/-- Evidence that was carried over keeps the rows that it names. -/
def all {rows : List Row} (st : State limit n order rows) (c : Change) : State limit n order (c.on rows) :=
  match st, c with
  | .gone g, .add s => .gone (g.add s)
  | .gone g, c => match g.turn (c.on rows) with
    | some g => .gone g
    | none => whole (.start limit n order (c.on rows))
  | st, c => whole (core st c)

/-- All rows are cleaned, and then looked at. -/
def late (limit n : Nat) (order : List Nat) (rows : List Row) : State limit n order rows :=
  let c := cleaner.clean rows
  match h : look c with
  | some b => .gone (.ofDead (R := cleaner) (.cleaned b))
  | none => .ofKept limit n order c (clean_clean rows) h fun r => by rw [clean_clean]

/-- `State.add`, with the new row compared before it is looked at. -/
def lateAdd {rows : List Row} (s : Row) (st : State limit n order rows) : State limit n order (s :: rows) :=
  match st with
  | .gone g => .gone (g.add s)
  | .live kept clean clear same reply is => match h : pushNew s kept with
    | none => .live kept clean clear (same_trans (same_idle clean (pushNew_idle.mp h)) (same_cons s same)) reply is
    | some kept' =>
      have e : cleaner.clean (s :: kept) = kept' := by rw [clean_push, clean, pushNew_push, h]; rfl
      have same' : Same kept' (s :: rows) := fun r => by rw [← e, clean_clean]; exact same_cons s same r
      match hl : look kept' with
      | some b => .gone ((Gone.ofDead (R := cleaner) (.made b)).mono fun z hz => (same_holds same' z).mpr hz)
      | none => .ofKept limit n order kept' (by rw [← e, clean_clean]) hl same'

/-- As `core`, with `late` for `start`, and with the new rows cleaned before they are looked at. -/
def after {rows : List Row} (st : State limit n order rows) (c : Change) : State limit n order (c.on rows) :=
  match st, c with
  | st, .add s => lateAdd s st
  | .gone g, c => match g.turn (c.on rows) with
    | some g => .gone g
    | none => late limit n order (c.on rows)
  | .live kept clean clear same reply is, .turn rows' =>
    let c := cleaner.clean rows'
    match h : look c with
    | some b => .gone (.ofDead (R := cleaner) (.cleaned b))
    | none => if hs : sameRows kept c = true then .live kept clean clear (fun r => by rw [clean]; exact sameRows_iff.mp hs r) reply is
      else .ofKept limit n order c (clean_clean rows') h (by intro r; show _ ↔ r ∈ cleaner.clean rows'; rw [clean_clean])
  | .live kept clean clear same reply is, .drop i => match rows[i]? with
    | some s => if Cleap.Bridge.M52Norm.norm s ∈ kept then late limit n order (rows.eraseIdx i) else core (.live kept clean clear same reply is) (.drop i)
    | none => late limit n order (rows.eraseIdx i)

/-- Step M53's outcome in every moment. -/
inductive Last (n : Nat) (rows : List Row) where
  | gone (g : Gone n rows)
  | live (s : Said)

def lastStart (limit n : Nat) (order : List Nat) (rows : List Row) : Last n rows :=
  let o := Cleap.Bridge.M53Mixed.run limit n order rows
  match ofLast o with
  | some g => .gone g
  | none => .live <| match o.fin with
    | .complete => .complete
    | .residual .. => .residual
    | .wide _ needed => .rows needed
    | .absent _ => .absent

def lastNext {rows : List Row} (st : Last n rows) (c : Change) : Last n (c.on rows) :=
  match st, c with
  | .gone g, .add s => .gone (g.add s)
  | .gone g, c => match g.turn (c.on rows) with
    | some g => .gone g
    | none => lastStart limit n order (c.on rows)
  | .live _, c => lastStart limit n order (c.on rows)

def lastSaid {rows : List Row} : Last n rows → Said
  | .gone g => .gone (.mk fun _ => g.used.length)
  | .live s => s

/-- Step M89's driver as it is. -/
def fresh (limit n : Nat) (order : List Nat) (rows : List Row) : Said :=
  match Cleap.Bridge.M89Stop.run .made cleaner limit n order rows with
  | .complete _ => .complete
  | .impossible d => .gone (.mk fun _ => d.core.length)
  | .stopped s => ofStop s

def ways : List Way := [
  ⟨"fresh", fun _ _ _ _ => Said, fun {limit n order} rows => fresh limit n order rows, fun {limit n order rows} _ c => fresh limit n order (c.on rows), id⟩,
  ⟨"reuse", fun limit n order rows => State limit n order rows, .start _ _ _, reuse, said⟩,
  ⟨"all", fun limit n order rows => State limit n order rows, fun rows => whole (.start _ _ _ rows), all, said⟩,
  ⟨"core", fun limit n order rows => State limit n order rows, .start _ _ _, core, said⟩,
  ⟨"after", fun limit n order rows => State limit n order rows, late _ _ _, after, said⟩,
  ⟨"last", fun _ n _ rows => Last n rows, fun {limit _ order} rows => lastStart limit _ order rows, fun {limit _ order _} st c => lastNext (limit := limit) (order := order) st c, lastSaid⟩]

/-- The replies of a stream. -/
def Way.follow (w : Way) (limit : Nat) (s : Stream) : List Said :=
  let order := (List.range s.unknowns).drop 1
  let rec go {rows : List Row} (st : w.σ limit s.unknowns order rows) : List Change → List Said
    | [] => []
    | c :: cs => let st := w.next st c; w.said st :: go st cs
  let st := w.start s.start
  w.said st :: go st s.changes

/-! ## The run -/

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

def showRows (rows : List Row) : String := ";".intercalate (rows.map fun r => s!"{",".intercalate (r.1.map toString)}:{r.2}")

/-- How `core` or `all` goes on. -/
abbrev Next : Type := {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → (c : Change) → State limit n order (c.on rows)

/-- The rows that the evidence names in each moment, for the check without Lean. -/
def names (first : {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → State limit n order rows) (next : Next) (limit : Nat) (s : Stream) : List String :=
  let order := (List.range s.unknowns).drop 1
  let show_ {rows : List Row} : State limit s.unknowns order rows → String
    | .gone g => showRows g.used
    | _ => "-"
  let rec go {rows : List Row} (st : State limit s.unknowns order rows) : List Change → List String
    | [] => []
    | c :: cs => let st := next st c; show_ st :: go st cs
  let st := first (State.start limit s.unknowns order s.start)
  show_ st :: go st s.changes

end M105Measure

open M105Measure in
def main (args : List String) : IO Unit := do
  let [file, limit, times] := args | throw (.userError "m105 FILE LIMIT TIMES")
  let limit ← IO.ofExcept (number limit)
  let times ← IO.ofExcept (number times)
  let ss ← (← IO.FS.lines file).mapM fun s => IO.ofExcept (readStream s)
  let ways := ways.toArray
  let mut found : Array (Array (List Said × List Nat)) := ss.map fun _ => ways.map fun _ => ([], [])
  for turn in List.range times do
    for h : i in [0:ss.size] do
      let s := ss[i]
      let mut row := found[i]!
      for j in List.range ways.size do
        -- Each time another way is the first.
        let at_ := (j + turn) % ways.size
        if h : at_ < ways.size then
          let (r, t) ← timed fun _ => ways[at_].follow limit s
          row := row.modify at_ fun x => (r, t :: x.2)
      found := found.set! i row
  for (s, row) in ss.zip found do
    for (w, rs, ts) in ways.zip row do
      IO.println ("\t".intercalate [s.name, w.name, ",".intercalate (ts.reverse.map toString), "|".intercalate (rs.map Said.show)])
    IO.println ("\t".intercalate [s.name, "names", "", "|".intercalate (names id core limit s)])
    IO.println ("\t".intercalate [s.name, "names all", "", "|".intercalate (names whole all limit s)])
