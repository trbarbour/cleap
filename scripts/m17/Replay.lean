import Measure

/-!
# Every new answer as a theorem, checked by the kernel (step M17)

`lake env lean -j1 Replay.lean` in this directory. For each line of `outcomes.tsv` with multipliers it builds the system again from its seed and
adds the theorem `¬ Derives .nil (query n s) (.ofNat v)`, or `Excl .nil (query n s)` for a sum of the guards alone, with `rfl` for the check. A
certificate that doesn't check is an error, and so is an axiom other than `propext` and `Quot.sound`. It prints the microseconds of the kernel.
The first line's certificate with its last multiplier changed is the control: the kernel must refuse it.
-/

open Lean Meta Elab Command
open Cleap.Bridge.M15Sum Cleap.Bridge.M17Both

namespace M17Replay

theorem excluded (n : Nat) (s : List (List Int × Int)) (v : Nat) (ls : List Int)
    (h : valueSumOk .nil (query n s) (.ofNat v) ls = true) : ¬ Cleap.Source.Derives .nil (query n s) (.ofNat v) :=
  valueSumOk_excl h (Cleap.Source.Total.ofNat v)

theorem noResult (n : Nat) (s : List (List Int × Int)) (ls : List Int)
    (h : Cleap.Bridge.AbsCases.checkX (.freeN n ls) .nil (query n s) = true) : Cleap.Bridge.AbsRules.Excl .nil (query n s) :=
  GuardSum.excl ⟨n, ls, h⟩

/-- The proof of one line, and its type. The kernel unfolds the check in the type of `rfl`. -/
def proof (value verdict : String) (n : Nat) (s : List (List Int × Int)) (ls : List Int) : MetaM (Expr × Expr) := do
  let (f, args) ← match verdict with
    | "excluded" => pure (``excluded, #[toExpr n, toExpr s, toExpr (value.toNat?.getD 0), toExpr ls])
    | "no result" => pure (``noResult, #[toExpr n, toExpr s, toExpr ls])
    | _ => throwError verdict
  let partialProof := mkAppN (mkConst f) args
  let .forallE _ ok type _ ← whnfCore (← inferType partialProof) | throwError "no premise"
  return (mkApp partialProof (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok), type)

def add (name : Name) (type value : Expr) : MetaM Nat := do
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  return (t1 - t0) / 1000

def parseInts (text : String) : List Int :=
  ((((text.replace "[" "").replace "]" "").replace " " "").splitOn ",").filterMap String.toInt?

def replay : MetaM Unit := do
  let sets := [("A", systems "A"), ("B", systems "B"), ("C", systems "C"), ("E", systems "E")]
  let mut k := 0
  for line in ← IO.FS.lines "outcomes.tsv" do
    let [name, value, verdict, evidence] := line.splitOn "\t" | throwError line
    if verdict == "open" then continue
    let [set, i] := name.splitOn ":" | throwError name
    let some (n, s) := (((sets.lookup set).getD #[])[i.toNat?.getD 0]?) | throwError name
    let ls := parseInts evidence
    if k = 0 then
      let (value, type) ← proof value verdict n s (ls.dropLast ++ [ls.getLastD 0 + 100])
      let refused ← try discard <| add `control type value; pure false catch _ => pure true
      unless refused do throwError "a wrong certificate was accepted"
    let (proof, type) ← proof value verdict n s ls
    let thm := Name.mkSimple s!"answer{k}"
    let t ← add thm type proof
    for ax in ← collectAxioms thm do
      unless [``propext, ``Quot.sound].contains ax do throwError "{name}: {ax}"
    IO.println s!"{name}\t{value}\t{verdict}\t{t}"
    k := k + 1

set_option maxHeartbeats 0 in
run_meta replay

end M17Replay
