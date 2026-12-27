import Cleap.Bridge.M116Tests

/-!
# Step M128A: the counted runs

PROTOCOL.md says what is compared. `run.sh` runs this file in two checkouts, and compare.py reads the lines that it prints. It uses only what both have.
-/

open Lean Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Client Cleap.Bridge.M116Tests

namespace M128ARuns

/-- The divided number at the public number `k`. -/
def part (k : Nat) : Int := ((k + 1999) / 2000 : Nat)
def right (k : Nat) : Derivation := by_ (part k)
def first (k : Nat) : Derivation := by_ (part k + 1)
def second (k : Nat) : Derivation := { right k with lines := (right k).lines.set 1 ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * part k - 1998)⟩ }
def ending (k : Nat) : Derivation := { right k with last := .line 0 }
/-- `n`, as a computation. -/
abbrev slow (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n + 1) n

structure Case where
  tag : String
  /-- Is the evidence right? -/
  valid : Bool
  ans : Term
  by_ : Term
  opts : Options → Options := id

def cases : CommandElabM (List Case) := do
  let boxes (k : Term) : CommandElabM Term := `((boxes.replyAny (Request.any (boxes.input 5 $k)) runBoxes))
  let mut out := []
  for k in [1, 401, 701, 1301, 2001, 3301, 5001, 7001] do
    let n : Term := quote k
    let ask ← boxes n
    out := out ++ [⟨s!"right-{k}", true, ask, ← `(.guards (right $n)), id⟩, ⟨s!"first-{k}", false, ask, ← `(.guards (first $n)), id⟩,
      ⟨s!"second-{k}", false, ask, ← `(.guards (second $n)), id⟩, ⟨s!"end-{k}", false, ask, ← `(.guards (ending $n)), id⟩,
      ⟨s!"absent-{k}", false, ← `((boxesBare.replyAny (Request.any (boxesBare.input 5 $n)) runBare)), ← `(.guards (right $n)), id⟩]
  let one ← boxes (← `(1))
  for n in [100, 250, 400] do
    out := out ++ [⟨s!"chain-{n}", true, one, ← `(.guards (long $(quote n))), id⟩, ⟨s!"chainbad-{n}", false, one, ← `(.guards (long $(quote n) (some $(quote (n - 1))))), id⟩]
  for k in [2001, 5001] do
    let n : Term := quote k
    let ask ← boxes (← `((slow $n)))
    out := out ++ [⟨s!"computed-right-{k}", true, ask, ← `(.guards (right $n)), id⟩, ⟨s!"computed-first-{k}", false, ask, ← `(.guards (first $n)), id⟩]
  let ask ← boxes (← `(4001))
  let few (o : Options) := maxHeartbeats.set o 100
  let ask' ← boxes (← `(5001))
  return out ++ [⟨"beats-right", true, ask, ← `(.guards (right 4001)), few⟩, ⟨"beats-first", false, ask, ← `(.guards (first 4001)), few⟩,
    ⟨"deeper-right", true, ask', ← `(.guards (right 5001)), (maxRecDepth.set · 20000)⟩]

/-- What a client gets of one run: the time, the errors, and each constant that is new, with a hash of its type and value and the axioms. -/
def run (c : Case) : CommandElabM (Nat × String × String) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let name := mkIdent `m128a
  let cmd ← `(#logic_neg_confirm $c.ans by $c.by_ as $name)
  let t ← IO.monoNanosNow
  withScope (fun s => { s with opts := c.opts (Elab.async.set s.opts false) }) do elabCommand cmd
  let us := ((← IO.monoNanosNow) - t) / 1000
  let errors ← (← get).messages.toList.filterMapM fun m => do
    if m.severity == .error then return some (← m.data.toString) else return none
  let old := s.env.constants.map₂
  let new := (← getEnv).constants.map₂.toList.filter fun (n, _) => !old.contains n
  let parts ← new.mapM fun (n, i) => do
    let axioms ← liftCoreM (collectAxioms n)
    return s!"{n}:{hash i.type}:{(Cleap.Meta.valueOrProof? i).map hash}:{axioms.toList.mergeSort (toString · ≤ toString ·)}"
  set s
  return (us, "|".intercalate ("|".intercalate errors |>.splitOn "\n"), " ".intercalate (parts.mergeSort (· ≤ ·)))

/-- `counted N`: each request once uncounted and then `N` times. A line has the tag, the truth, the microseconds, the errors and the new constants. Answers that differ between the runs of a request are an error.
The environment variable `ONLY` keeps the requests whose tag starts so. -/
elab "counted " n:num : command => do
  let out ← IO.getStdout
  let only := (← IO.getEnv "ONLY").getD ""
  for c in (← cases).filter (only.isPrefixOf ·.tag) do
    let (_, said, new) ← run c
    let mut ts := []
    for _ in [0:n.getNat] do
      let (t, said', new') ← run c
      unless said' == said && new' == new do throwError "{c.tag}: the answers differ"
      ts := t :: ts
    out.putStrLn ("\t".intercalate [c.tag, if c.valid then "right" else "wrong", ",".intercalate (ts.map toString), said, new])
    out.flush

end M128ARuns

counted 5
