import Cleap.Bridge.M196Round

/-!
# Step M196: how many requests have room, and what their first round finds

    mkdir /tmp/asked && python3 scripts/m135/asked.py /tmp/asked 1961 100 && cat /tmp/asked/*.in > /tmp/asked.txt
    lake env lean --run scripts/m196/Reach.lean /tmp/asked.txt > scripts/m196/reach.txt

outside the build and CI, about two minutes. For each kind of request: how many there are; how many have room (`Room`) under the command's limits; what the command's search replies; and to how many of these the first round alone says no, with and without room.
The program stops where the search contradicts `Room.command`, which would be a fault of this program.
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind (commandLimits)

structure Count where
  all : Nat := 0
  room : Nat := 0
  no : Nat := 0
  noRoom : Nat := 0
  first : Nat := 0
  firstRoom : Nat := 0

def Count.line (c : Count) : String := s!"{c.all}\t{c.room}\t{c.no}\t{c.noRoom}\t{c.first}\t{c.firstRoom}"

def Count.plus (a b : Count) : Count := ⟨a.all + b.all, a.room + b.room, a.no + b.no, a.noRoom + b.noRoom, a.first + b.first, a.firstRoom + b.firstRoom⟩

def request (line : String) : Except String (String × Nat × List Con) := do
  let [name, n, rows] := line.splitOn "\t" | throw line
  let some n := n.toNat? | throw line
  let integer (s : String) : Except String Int := (s.toInt?).elim (.error s) .ok
  let rows ← (rows.splitOn ";").mapM fun s => do
    let [cs, k] := s.splitOn ":" | throw s
    return (← (cs.splitOn ",").mapM integer, ← integer k)
  return (name, n, rows.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩)

def isNo : NegFind.Found → Bool
  | .no _ => true
  | _ => false

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "a file of requests")
  let mut counts : List (String × Count) := []
  for line in ← IO.FS.lines file do
    let (name, n, gs) ← IO.ofExcept (request line)
    let ds := gs.map M174Divide.tight
    let room := decide (M196Round.Room n gs commandLimits)
    let no := isNo (M182Retry.look n gs commandLimits ()).1
    let first := isNo (M144Stops.look n ds { commandLimits with rounds := 1 } ()).1
    if room && first && !no then throw (.userError s!"{name}: against the theorem")
    let one : Count := ⟨1, room.toNat, no.toNat, (no && room).toNat, first.toNat, (first && room).toNat⟩
    let kind := (name.splitOn ":").head!
    counts := if counts.any (·.1 == kind) then counts.map fun (k, c) => (k, if k == kind then c.plus one else c) else counts ++ [(kind, one)]
  IO.println "kind\tasked\troom\tno\tno, room\tfirst round\tfirst round, room"
  for (k, c) in counts ++ [("all", counts.foldl (fun a (_, c) => a.plus c) (⟨0, 0, 0, 0, 0, 0⟩ : Count))] do IO.println s!"{k}\t{c.line}"
