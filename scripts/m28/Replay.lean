import Recorded

/-!
# One theorem for each recorded set, checked by the kernel (step M28)

`M28_OUT=DIR lake env lean -j1 Replay.lean` in this directory writes `DIR/replay.out`. For each derivation about a value in
`scripts/m23/derivations.tsv` it adds two kinds of theorems, with `rfl` for the check:

* one about the whole set, `∀ v, R.has v = true → ¬ Derives .nil (query n s) (.ofNat v)`;
* for comparison one for each value of the set up to 20, `¬ Derives .nil (query n s) (.ofNat v)`, from M23's derivation with its rows.

It prints the microseconds of the kernel for each kind, and the characters of the texts. An axiom other than `propext` and `Quot.sound` is an
error. The control is the first set with one more value, which the kernel must refuse.
-/

open Lean Meta Elab Command
open Cleap.Source (Env Val Total Derives)
open Cleap.Bridge.LeastPoint (valueSystem)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M28Reuse
open M28

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation
deriving instance ToExpr for Graph
deriving instance ToExpr for Span
deriving instance ToExpr for Reach

namespace M28Replay

theorem excluded (n : Nat) (s : List (List Int × Int)) (v : Nat) (D : Derivation)
    (h : (checkValue .nil (query n s) (.ofNat v) D).isNone = true) : ¬ Derives .nil (query n s) (.ofNat v) :=
  value_excl (Option.isNone_iff_eq_none.mp h) (Total.ofNat v)

theorem excludedAll (n : Nat) (s : List (List Int × Int)) (g : Graph) (R : Reach)
    (h : checkReach .nil (query n s) g R = true) : ∀ v, R.has v = true → ¬ Derives .nil (query n s) (.ofNat v) :=
  fun _ => checkReach_excl h

/-- The proof with `rfl` for its last premise, and its type. -/
def proof (f : Name) (args : Array Expr) : MetaM (Expr × Expr) := do
  let partialProof := mkAppN (mkConst f) args
  let .forallE _ ok type _ ← whnfCore (← inferType partialProof) | throwError "no premise"
  return (mkApp partialProof (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok), type)

def add (name : Name) (p : Expr × Expr) : MetaM Nat := do
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type := p.2, value := p.1 }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  for ax in ← collectAxioms name do
    unless [``propext, ``Quot.sound].contains ax do throwError "{name}: {ax}"
  return (t1 - t0) / 1000

/-- The set with one more value for its first remainder. -/
def more (R : Reach) : Reach := { R with spans := match R.spans with
  | .upTo b :: ss => .upTo (b + 1) :: ss
  | .from_ (a + 1) :: ss => .from_ a :: ss
  | _ :: ss => .all :: ss
  | [] => [] }

def showGraph (g : Graph) : String := ";".intercalate (g.rules.map showRule ++ [s!"!{showSrc g.last}"])

def showSet (R : Reach) : String := " ".intercalate (toString R.period :: R.spans.map fun
  | .none => "-" | .all => "*" | .from_ a => s!"{a}.." | .upTo b => s!"..{b}")

def replay (dir : System.FilePath) : MetaM Unit := do
  let h ← IO.FS.Handle.mk (dir / "replay.out") .write
  let mut k := 0
  for x in ← entries "../m23/derivations.tsv" do
    let e := query x.n x.system
    let g := graphOf x.D
    let some R := reachOf .nil e g | throwError "{x.name}: no set"
    let whole (R : Reach) := proof ``excludedAll #[toExpr x.n, toExpr x.system, toExpr g, toExpr R]
    if k = 0 then
      let wrong ← whole (more R)
      let refused ← try discard <| add `control wrong; pure false catch _ => pure true
      unless refused do throwError "a wrong set was accepted"
    let t ← add (.num `set k) (← whole R)
    let mut times := #[]
    let mut size := 0
    for v in (List.range 21).filter R.has do
      let sys := valueSystem .nil e (.ofNat v)
      let D ← match redo sys.1 sys.2 g with
        | .ok D => pure D
        | .error w => throwError "{x.name} at {v}: {repr w}"
      times := times.push (← add (.num (.num `value k) v) (← proof ``excluded #[toExpr x.n, toExpr x.system, toExpr v, toExpr D]))
      size := size + (showDerivation D).length
    h.putStrLn ("\t".intercalate [x.name, toString x.value, x.mode, toString R.period, toString t, toString times.size,
      toString (times.foldl (· + ·) 0), toString (showGraph g ++ " " ++ showSet R).length, toString size])
    k := k + 1

set_option maxHeartbeats 0 in
run_meta do
  let some dir ← IO.getEnv "M28_OUT" | throwError "M28_OUT names no directory"
  replay dir

end M28Replay
