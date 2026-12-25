import Recorded

/-!
# For which values each recorded derivation can be used again (step M28)

`M28_OUT=DIR lake env lean Reuse.lean` in this directory. For each derivation about a value in `scripts/m23/derivations.tsv`:

* `DIR/sets.out`: its set, compared at the values 0 to 100 with the rules used again at each of them;
* `DIR/near.out`: for the values 0 to 20, whether the set has the value (`y` or `n`), and whether M23's search with every row rounded finds a
  derivation for it (`f`), ends without one (`m`) or meets its limit (`s`).
-/

open Cleap.Source (Env)
open Cleap.Bridge.LeastPoint (Con valueSystem system)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M28Reuse
open M28

def showSpan : Span → String
  | .none => "none" | .all => "all" | .from_ a => s!"from{a}" | .upTo b => s!"upto{b}"

/-- Which way the values go on. -/
def shape (R : Reach) : String :=
  if R.spans.all (· == .all) then "all" else
  if R.spans.any fun | .from_ _ => true | _ => false then "up" else
  if R.spans.any fun | .upTo _ => true | _ => false then "down" else
  if R.spans.any (· == .all) then "periodic" else "none"

/-- The values of a set up to a limit, and whether one is missing between two others there. -/
def values (R : Reach) (top : Nat) : List Nat := (List.range (top + 1)).filter R.has

def holes (vs : List Nat) : Nat := match vs.head?, vs.getLast? with
  | some a, some b => b + 1 - a - vs.length
  | _, _ => 0

def names (m : Nat) (D : Derivation) : String :=
  let srcs := D.last :: D.lines.flatMap (Rule.sources ·.how)
  match srcs.contains (.row m), srcs.contains (.row (m + 1)) with
  | false, false => "neither" | true, false => "most" | false, true => "least" | true, true => "both"

def sets (x : Entry) : IO String := do
  let e := query x.n x.system
  let g := graphOf x.D
  let some R := reachOf .nil e g | throw (.userError s!"{x.name}: no set")
  unless R.has x.value do throw (.userError s!"{x.name}: its own value isn't in the set")
  for w in List.range 101 do
    unless R.has w == (againAt .nil e g w).isNone do throw (.userError s!"{x.name}: {w} differs")
  let vs := values R 100
  return ("\t".intercalate [x.name, toString x.value, x.mode, names x.system.length x.D, toString (product g.rules), toString R.period, shape R,
    toString vs.length, toString (holes vs), ",".intercalate (R.spans.map showSpan)])

def near (x : Entry) : IO String := do
  let e := query x.n x.system
  let some R := reachOf .nil e (graphOf x.D) | throw (.userError x.name)
  let mut out := []
  for w in List.range 21 do
    let sys := valueSystem .nil e (.ofNat w)
    let ((r, _), _) := (search x.n sys.2 true .every .given).run #[]
    let found := match r with | .found _ => "f" | .miss => "m" | .stopped => "s"
    out := s!"{w}{if R.has w then "y" else "n"}{found}" :: out
  return s!"{x.name}\t{x.value}\t{" ".intercalate out.reverse}"

def write (file : System.FilePath) (all : List Entry) (f : Entry → IO String) : IO Unit := do
  let h ← IO.FS.Handle.mk file .write
  for x in all do h.putStrLn (← f x)

run_cmd do
  let some dir ← IO.getEnv "M28_OUT" | throwError "M28_OUT names no directory"
  let all ← entries "../m23/derivations.tsv"
  write (dir / "sets.out") all sets
  write (dir / "near.out") all near
