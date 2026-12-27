import Cleap.Bridge.M116Tests

/-!
# Step M139A: the counted runs

PROTOCOL.md says what is compared. `run.sh` runs this file in two checkouts, and compare.py reads the lines that it prints. It uses only what both have.
-/

open Lean Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Client Cleap.Bridge.M116Tests

namespace M139ARuns

/-- The divided number at the public number `k`. -/
def part (k : Nat) : Int := ((k + 1999) / 2000 : Nat)
def right (k : Nat) : Derivation := by_ (part k)
def first (k : Nat) : Derivation := by_ (part k + 1)
def second (k : Nat) : Derivation := { right k with lines := (right k).lines.set 1 ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * part k - 1998)⟩ }
def ending (k : Nat) : Derivation := { right k with last := .line 0 }
/-- `n`, as a computation. -/
abbrev slow (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n + 1) n

/-- `n` copies of the guard at the public number `k`, then the two lines of `by_`. Line `bad` is wrong, if there is one. -/
def longAt (n k : Nat) (bad : Option Nat := none) : Derivation :=
  ⟨((List.range n).map fun i => ⟨.sum [(1, if i = 0 then .row 1 else .line (i - 1))], ([2000, 2000, -2000], if bad = some i then k + 1 else k)⟩) ++
    [⟨.div 2000 (.line (n - 1)), ([1, 1, -1], part k)⟩, ⟨.sum [(2000, .line n), (1, .row 2)], ([0, 0, 0], 2000 * part k - 1999)⟩], .line (n + 1)⟩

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
  -- The kernel accepts or rejects at the first two numbers, and stops at the others.
  for k in [1, 2001, 5001, 7001, 20001, 1000000001] do
    let n : Term := quote k
    let ask ← boxes n
    out := out ++ [⟨s!"right-{k}", true, ask, ← `(.guards (right $n)), id⟩, ⟨s!"first-{k}", false, ask, ← `(.guards (first $n)), id⟩,
      ⟨s!"second-{k}", false, ask, ← `(.guards (second $n)), id⟩, ⟨s!"end-{k}", false, ask, ← `(.guards (ending $n)), id⟩]
  let one ← boxes (← `(1))
  for n in [100, 400] do
    out := out ++ [⟨s!"chain-{n}", true, one, ← `(.guards (long $(quote n))), id⟩, ⟨s!"chainbad-{n}", false, one, ← `(.guards (long $(quote n) (some $(quote (n - 1))))), id⟩]
  let at_ ← boxes (← `(5001))
  for n in [50, 100] do
    out := out ++ [⟨s!"stop-chain-{n}", true, at_, ← `(.guards (longAt $(quote n) 5001)), id⟩, ⟨s!"stop-chainbad-{n}", false, at_, ← `(.guards (longAt $(quote n) 5001 (some $(quote (n - 1))))), id⟩]
  let odd ← `((oddSame.reply (Request.make oddSame.input (.ofNat 20001) ((isTotal_iff _).mpr (.ofNat 20001))) runSame))
  let slow ← boxes (← `((slow 5001)))
  let small ← boxes (← `(4001))
  let few (o : Options) := maxHeartbeats.set o 100
  return out ++ [⟨"stop-value", false, odd, ← `(.value ⟨[⟨.sum [(1, .row 2)], ([0, 0, 0], 7)⟩], .line 0⟩), id⟩,
    ⟨"computed-right-5001", true, slow, ← `(.guards (right 5001)), id⟩, ⟨"computed-first-5001", false, slow, ← `(.guards (first 5001)), id⟩,
    ⟨"beats-right", true, small, ← `(.guards (right 4001)), few⟩, ⟨"beats-first", false, small, ← `(.guards (first 4001)), few⟩]

/-- What a client gets of one run: the time, the errors, and each constant that is new, with a hash of its type and value and the axioms. -/
def run (c : Case) : CommandElabM (Nat × String × String) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let name := mkIdent `m139a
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

end M139ARuns

counted 3
