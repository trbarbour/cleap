import Client
import Finders
import Cleap.Bridge.M39When

/-!
# What the plans of step M39 answer and show, and the challenge

* `m39 answers SOURCE`: for each request whether it is eligible, what today's command and `first` answer, and what each would show for a result: its value and its private numbers.
* `m39 challenge SOURCE`: answers, work and nanoseconds of M30's finder, and of M27's where it matters, and the reasons where they stop.
-/

open Cleap.Source (Ty Val Env)
open Cleap.Bridge
open Cleap.Bridge.NegTable (Inp SelectionLaw)
open Cleap.Bridge.AnyWitness (valueAt?)
open Cleap.Bridge.M33First
open Cleap.Bridge.M39When
open M33

namespace M39

def cases (source : String) : IO (Array Case) := do
  if source != "client" then return (← readLines source).map Written.case
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for c in Client.all do
    if seen.contains c.key then continue
    seen := seen.insert c.key
    out := out.push c
  return out

def lawText : SelectionLaw → String
  | .oneUnknown => "one unknown" | .twoUnknowns => "two unknowns"
  | .leastNumbers us => s!"least {us}" | .sharedNumbers us => s!"shared {us}"

/-- What today's command shows for a result: the value, and where it comes from with the private numbers. -/
def shownToday (c : Case) : String × String :=
  match c.ask with
  | .any => match LineMember.anySource c.body c.input with
    | some w => (showVal w.v, lawText w.law)
    | none => ("-", "-")
  | .value v _ => match LineMember.source c.body c.input v with
    | some m => (showVal v, s!"member {m.unknowns}")
    | none => ("-", "-")

/-- What the finder has to show for a result. -/
def shownPoint (c : Case) : c.Answered → String × String
  | .yes us _ => (((valueAt? us (Inp.env c.input) c.body).map showVal).getD "?", toString us)
  | _ => ("-", "-")

def said : Option Bool → String
  | some true => "yes" | some false => "no" | none => "open"

def answers (c : Case) : IO Unit := do
  let today := Way.table.run c
  let ok := eligible true c.input c.body c.ask
  let f := tried limitsB true c.input c.body c.ask
  let a := after limitsB true c.checker c.tbl c.input c.body c.ask
  let b := first limitsB true c.checker c.tbl c.input c.body c.ask
  -- `first_after` and `first_keeps`, on this request
  unless a.answer == b.answer && (today.answer.isNone || a.answer == today.answer) do throw (.userError s!"{c.key}: the plans differ")
  let kindT := (text today).2.1
  let kindF := (text f).2.1
  let (v, how) := shownToday c
  let (v', how') := shownPoint c f
  let alternatives := (Alts.alts c.body).length
  IO.println ("\t".intercalate [c.key, if ok then "eligible" else "not eligible", if c.plain then "library" else "own checker", toString alternatives,
    said today.answer, kindT, v, how, said f.answer, kindF, v', how', said (runB c).answer])

@[noinline] def timed (w : Way) (c : Case) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let a ← answered w c
  let t1 ← IO.monoNanosNow
  if a == some true && w == .elim then throw (.userError "the elimination says yes")
  return t1 - t0
where @[noinline] answered (w : Way) (c : Case) : IO (Option Bool) := pure (w.run c).answer

/-- One request of the challenge. **M27 is asked where M30 stops**, since only there it can be the only one that answers, and on the first 20 requests of a file for its time. -/
def challenge (i : Nat) (c : Case) : IO Unit := do
  let tb ← timed .bound c
  let b := text (runB c)
  let work := (M30Bound.seek limitsB (Inp.env c.input) c.body).2
  let start := [c.key, b.1, b.2.1, s!"{work.rounds}/{work.pivots}/{work.facts}", toString tb]
  if b.1 == "open" || i < 20 then
    let t0 ← IO.monoNanosNow
    let e ← reply c
    let t1 ← IO.monoNanosNow
    if e.1 != "open" && b.1 != "open" && e.1 != b.1 then throw (.userError s!"{c.key}: two answers")
    IO.println ("\t".intercalate (start ++ [e.1, e.2.1, toString (t1 - t0)]))
  else IO.println ("\t".intercalate (start ++ ["-", "-", "-"]))
  (← IO.getStdout).flush
where @[noinline] reply (c : Case) : IO (String × String × String) := pure (text (runE c))

def main (args : List String) : IO Unit := do
  match args with
  | ["answers", source] => for c in ← cases source do answers c
  | ["challenge", source] => for (c, i) in (← cases source).zipIdx do challenge i c
  | _ => throw (.userError "m39 answers SOURCE | challenge SOURCE")

end M39

def main := M39.main
