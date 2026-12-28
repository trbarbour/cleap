import Cleap.Bridge.M155Again

/-!
# What the programs of step M155 share: the settings, and reading requests
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)

namespace M155

/-- The limits of `#logic_neg_find`. -/
def now : M92Joint.Limits := { caps := { table := 1024 } }
/-- 1,024 bits for the last sum. -/
def last : M92Joint.Limits := M145Equal.wider now 128 1024
/-- 1,024 bits for every sum. -/
def all : M92Joint.Limits := M145Equal.wider now 1024 1024

structure Request where
  name : String
  n : Nat
  rows : List (List Int × Int)

def Request.guards (r : Request) : List Con := r.rows.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩

def Request.line (r : Request) : String :=
  s!"{r.name}\t{r.n}\t{";".intercalate (r.rows.map fun (cs, k) => ",".intercalate (cs.map toString) ++ s!":{k}")}"

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok

/-- A line of `scripts/m135/asked.py` or `mixed.py`. -/
def Request.read (line : String) : Except String Request := do
  let [name, n, rows] := line.splitOn "\t" | throw line
  let some n := n.toNat? | throw line
  return ⟨name, n, ← (rows.splitOn ";").mapM fun s => do
    let [cs, k] := s.splitOn ":" | throw s
    let cs ← (cs.splitOn ",").mapM integer
    unless cs.length = n do throw s!"{name}: a guard with {cs.length} coefficients"
    return (cs, ← integer k)⟩

def requests (file : String) : IO (List Request) := do (← IO.FS.lines file).toList.mapM fun line => IO.ofExcept (Request.read line)

def replied {n : Nat} {gs : List Con} : M92Joint.Found n gs → Char
  | .sums (.told (.whole (.replied (.excluded ..)))) => 'n'
  | .sums (.told (.whole (.replied (.point ..)))) => 'y'
  | _ => '-'

end M155
