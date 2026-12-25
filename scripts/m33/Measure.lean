import Client
import Finders

/-!
# The comparison of step M33 (doc/TASK-LEAN-AFTER-588.md, M33)

* `m33 replies SOURCE`: what each way answers, with its evidence and its work, and no time. SOURCE is a file of `cases.py`, or `client`.
* `m33 time SOURCE REPEATS`: nanoseconds. For each request each way runs once, and then REPEATS times, each time in another order of the ways.
* `m33 lines`: the line of `Client.lean` and the key of each checked-in request.
* `m33 only WAY SOURCE`: one way alone, for the memory and the time of a whole process.

Every reply has its evidence checked on the term, by its type. The fields of a line are separated by tabs.
-/

open Cleap.Source (Total Env)
open Cleap.Bridge
open Cleap.Bridge.NegTable (Inp envIsTotal)
open Cleap.Bridge.AbsRules (leadAtoms)
open Cleap.Bridge.AbsCases (chainLen peel rowsOf Row)
open Cleap.Bridge.LeastPoint (valueCons)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M33First

namespace M33

/-- The requests, each once: equal texts are the same request, and the first is kept. -/
def cases (source : String) : IO (Array Case) := do
  if source != "client" then return (← readLines source).map Written.case
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for c in Client.all do
    if seen.contains c.key then continue
    seen := seen.insert c.key
    out := out.push c
  return out

/-! ## Input and work -/

/-- The rows that the elimination reads, an equation as two. -/
def rowsE (c : Case) : List (List Int × Option Int) :=
  let ρ := Inp.env c.input
  match peel (chainLen c.body) c.body with
  | none => []
  | some body => (rowsOf (chainLen c.body) ρ (leadAtoms body)).flatMap fun
    | ⟨cs, k, .le⟩ => [(cs, k)]
    | ⟨cs, k, .eq⟩ => [(cs, k), (cs.map (-·), k.map (-·))]

/-- **Whether both finders read the same guards.** The equation of a value is built for both by `valueSystem`. -/
def sameRows (c : Case) : Bool :=
  let s := LeastPoint.system (numIx (Inp.env c.input)) 0 c.body
  s.1 == chainLen c.body && s.2.map (fun g => (g.cs, some g.k)) == rowsE c

/-- Whether the rows leave nothing out, so that a point of the rows is a result (step M26), and a value's equation is read. -/
def inGrammar (c : Case) : Bool :=
  M26Answer.Evaluable (Inp.env c.input) c.body && match c.ask with
    | .any => true
    | .value v _ => !(valueCons (Inp.env c.input) c.body v).isEmpty

def usedE : M14Find.Reply → M14Find.Work
  | .sum _ w | .noSum _ w | .stopped _ _ _ w => w
  | _ => ⟨0, 0, 0⟩

/-- Combinations, most rows and largest number: for the guards, and then for the equation where that is asked. -/
def workE (c : Case) : String :=
  let ρ := Inp.env c.input
  let r := guardSum limitsE ρ c.body
  let one (w : M14Find.Work) := s!"{w.combos}/{w.rows}/{w.size}"
  match c.ask with
  | .any => one (usedE r)
  | .value v _ => if r.vector.isSome || (valueCons ρ c.body v).isEmpty then one (usedE r) else
    one (usedE r) ++ "+" ++ one (usedE (M17Both.valueReply (M27Both.finder limitsE) ρ c.body v))

/-- Rounds, simplex steps and facts. -/
def workB (c : Case) : String :=
  let w := match c.ask with
    | .any => (M30Bound.seek limitsB (Inp.env c.input) c.body).2
    | .value v _ => (M30Bound.seekValue limitsB (Inp.env c.input) c.body v).2
  s!"{w.rounds}/{w.pivots}/{w.facts}"

/-! ## The runs -/

def replies (c : Case) : IO Unit := do
  let r := Way.all.map fun w => (w, w.run c)
  let answers := r.map fun p => p.2.answer
  -- `inTurn_perm` and `Reply.agree`, on this request
  unless answers[3]! == answers[4]! do throw (.userError s!"{c.key}: the orders differ")
  unless (answers.filterMap id).eraseDups.length ≤ 1 do throw (.userError s!"{c.key}: two answers")
  let texts := r.map fun p => let (a, b, e) := text p.2; s!"{a}\t{b}\t{e}"
  let (n, m) := ((LeastPoint.system (numIx (Inp.env c.input)) 0 c.body).1, (rowsE c).length)
  IO.println ("\t".intercalate ([c.key, toString n, toString m, if inGrammar c then "in" else "outside", if sameRows c then "same" else "OTHER ROWS",
    if c.plain then "library" else "own checker", workE c, workB c] ++ texts))

/-- Whether a reply answers. It is forced by the caller's use of it. -/
@[noinline] def answered (w : Way) (c : Case) : IO (Option Bool) := pure (w.run c).answer

@[noinline] def timed (w : Way) (c : Case) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let r ← answered w c
  let t1 ← IO.monoNanosNow
  if r == some true && w == .elim then throw (.userError "the elimination says yes")
  return t1 - t0

/-- The first run of each way, and the repeated ones. In repeat `i` the ways are rotated by `i`, and every other time reversed. -/
def times (repeats : Nat) (c : Case) : IO Unit := do
  let mut first := #[]
  for w in Way.all do first := first.push (← timed w c)
  let mut runs : Array (Array Nat) := Array.replicate Way.all.length #[]
  for i in List.range repeats do
    let turned := (Way.all.drop (i % 5) ++ Way.all.take (i % 5)).map fun w => (w, Way.all.idxOf w)
    for (w, k) in (if i % 2 == 0 then turned else turned.reverse) do
      let t ← timed w c
      runs := runs.modify k (·.push t)
  IO.println ("\t".intercalate (c.key :: (first.toList.zip runs.toList).map fun (f, rs) => " ".intercalate ((f :: rs.toList).map toString)))

def main (args : List String) : IO Unit := do
  match args with
  | ["lines"] => for (n, c) in Client.lines.zip Client.all do IO.println s!"{n}\t{c.key}"
  | ["replies", source] => for c in ← cases source do replies c
  | ["time", source, k] => for c in ← cases source do times (k.toNat?.getD 1) c
  | ["only", way, source] =>
    let some w := Way.ofName way | throw (.userError "no such way")
    let mut n := 0
    for c in ← cases source do if (← answered w c).isSome then n := n + 1
    IO.println n
  | _ => throw (.userError "m33 replies SOURCE | time SOURCE REPEATS | only WAY SOURCE")

end M33

def main := M33.main
