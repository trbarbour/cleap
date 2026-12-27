import Cleap.Bridge.M130Seed

/-!
# The measurement of step M130 (doc/TASK-LEAN-AFTER-1017.md, M130)

`m130 FILE` makes the runs of `PROTOCOL.md` on each request of FILE and prints a line for each. An answer is printed with all of its evidence, for the check without Lean.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Stop implied cuts)
open Cleap.Bridge.M51Retire
open Cleap.Bridge.M130Seed

namespace M130Measure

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

/-! ## What is printed -/

def commas {α : Type} [ToString α] (xs : List α) : String := ",".intercalate (xs.map toString)
def showRow (r : Row) : String := s!"{commas r.1}:{r.2}"

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showRule : Rule → String
  | .sum ps => "+".intercalate (ps.map fun (m, s) => s!"{m}*{showSrc s}")
  | .div d s => s!"{showSrc s}/{d}"

def showStop : Stop → String
  | .closed => "closed"
  | .rounds => "rounds"
  | .pivots => "pivots"
  | .facts => "facts"
  | .refused _ => "refused"

/-- The verdict and its evidence. -/
def showFound {n : Nat} {gs : List Con} : Found n gs → String × String
  | .replied (.excluded D _) => ("excluded", "|".intercalate (D.lines.map (fun l => s!"{showRule l.how}={showRow l.says}") ++ [showSrc D.last]))
  | .replied (.point y ..) => ("point", commas y)
  | .replied (.stopped why) => ("stopped", showStop why)
  | .archive => ("stopped", "archive")

def showChange : Change → String
  | .same => "same"
  | .evidence => "evidence"
  | .lost => "lost"
  | .gained => "gained"
  | .neither => "neither"

/-! ## Seeds -/

inductive Kind where
  | cut
  | sum
  | own
  | idle

def Kind.name : Kind → String
  | .cut => "cut"
  | .sum => "sum"
  | .own => "own"
  | .idle => "idle"

def impliedBy (gs : List Con) (r : Row) : Bool := gs.any fun c => implied r (c.cs, c.k)

/-- What follows in one step, once for each row. -/
def ofSteps (n : Nat) (gs : List Con) (steps : List (List (Int × Src) × (Row → Nat))) : List (Seed n gs) :=
  (steps.filterMap fun (ps, d) => (propose n gs [] ps d).bind fun (lines, src, _) => (Seed.make n gs lines src).toOption).foldl
    (fun seen s => if seen.any (·.row = s.row) then seen else seen ++ [s]) []

/-- One of a list, by the number of the request. -/
def pick {α : Type} (number : Nat) (xs : List α) : Option α := xs[number % xs.length]?

/-- The seed of a kind for the request with this number. The state is the last one of the fresh search. -/
def choose (number n : Nat) (gs : List Con) (st : State) : Kind → Option (Seed n gs)
  | .cut => pick number <| (ofSteps n gs ((cuts ((initial gs).facts.map Fact.pair)).map fun (ps, d) => (ps, fun _ => d))).filter (!impliedBy gs ·.row)
  | .sum => pick number <| (ofSteps n gs ((List.range gs.length).flatMap fun i => (List.range i).map fun j => ([(1, .row j), (1, .row i)], M41Pair.common))).filter (!impliedBy gs ·.row)
  | .own => (pick number (st.facts.filter (derived ·.src))).bind fun f => (Seed.make n gs st.lines f.src).toOption
  | .idle => pick number <| ofSteps n gs ((List.range gs.length).flatMap fun i => (List.range n).map fun j => ([(1, .row i), (1, .unknown j)], fun _ => 1))

/-! ## The runs -/

def ensure (ok : Bool) (what : String) : IO Unit := unless ok do throw (.userError what)

def run (lim : Limits) (n : Nat) (gs : List Con) (st : State) (what : String) : IO (Done n gs) := do
  let d := rounds lim n gs lim.rounds lim.pivots st
  ensure (firstWrong n gs d.last.lines 0 d.last.lines = none &&
    d.last.facts.all fun f => (M23Round.find n gs d.last.lines d.last.lines.length f.src).toOption = some f.row) s!"{what}: the archive"
  return d

def line (lim : Limits) (what : List String) {n : Nat} {gs : List Con} (d : Done n gs) (against : Option (Found n gs)) : String :=
  let (verdict, evidence) := showFound d.found
  "\t".intercalate (what ++ [verdict, evidence, (against.map fun a => showChange (compare a d.found)).getD "", toString (lim.pivots - d.pivots), toString (lim.rounds - d.rounds),
    toString d.last.facts.length, toString d.last.evicted])

def one (number : Nat) (r : Request) (out : IO.FS.Stream) : IO Unit := do
  let n := r.unknowns
  let gs := r.guards
  for (limit, facts) in [("tight", gs.length + 4), ("15", 15), ("60", 60)] do
    for (way, evict) in [("both", true), ("dominance", false)] do
      let lim : Limits := { facts, evict }
      let less := { lim with facts := facts - 1 }
      let more := { lim with facts := facts + 1 }
      let what := [r.name, limit, way]
      let fresh ← run lim n gs (initial gs) r.name
      let narrower ← run less n gs (initial gs) r.name
      out.putStrLn (line lim (what ++ ["", "fresh", ""]) fresh none)
      out.putStrLn (line less (what ++ ["", "narrower", ""]) narrower (some fresh.found))
      -- Not in the protocol, added after the first run: what the fresh search finds with twice the rounds and steps.
      let longer := { lim with rounds := 2 * lim.rounds, pivots := 2 * lim.pivots }
      out.putStrLn (line longer (what ++ ["", "longer", ""]) (← run longer n gs (initial gs) r.name) (some fresh.found))
      for kind in [Kind.cut, .sum, .own, .idle] do
        if let some s := choose number n gs fresh.last kind then
          let what := what ++ [kind.name]
          let seed := showRow s.row
          out.putStrLn (line lim (what ++ ["seeded", seed]) (← run lim n gs (seeded s) r.name) (some fresh.found))
          out.putStrLn (line more (what ++ ["wider", seed]) (← run more n gs (seeded s) r.name) (some fresh.found))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "m130 FILE")
  let out ← IO.getStdout
  let lines ← IO.FS.lines file
  for (text, number) in lines.zipIdx do
    one number (← IO.ofExcept (readRequest text)) out

end M130Measure

def main := M130Measure.main
