import Recorded
import Cleap.Bridge.M32Cache

/-!
# What a kept set costs and saves in Lean's kernel (step M32)

`M32_OUT=DIR lake env lean -j1 Kernel.lean` in this directory writes `DIR/kernel.out` and `DIR/kernel-periods.out`, in about a minute. For every
twelfth recorded derivation, and for each with a division, it adds these theorems and prints the microseconds of the kernel for each kind:

* `alone`: `¬ Derives …` for one value, from M23's derivation, for up to three values of the set;
* `set`: M28's check of the set, once;
* `use`: the same statement for a value from the theorem `set`;
* `other`: the same statement about another term with the same rows, from the theorem `set` and the two keys;
* `filed`: as `other`, where the key of the first term was written down in a theorem before, so that one key is worked out.

The control is `other` for a request with one guard changed, which the kernel must refuse.
-/

open Lean Meta Elab Command
open Cleap.Source (Ctx Tm Val Env Total Derives)
open Cleap.Bridge.AbsCases (natCtx lets)
open Cleap.Bridge.LeastPoint (valueSystem)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M28Reuse
open Cleap.Bridge.M32Cache
open M28

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation
deriving instance ToExpr for Graph
deriving instance ToExpr for Span
deriving instance ToExpr for Reach
deriving instance ToExpr for Cleap.Bridge.LeastPoint.Con
deriving instance ToExpr for Key

namespace M32Kernel

/-- `query` with the summands of each guard in the other order: another term with the same rows. -/
def turned (n : Nat) (s : List (List Int × Int)) : Tm [] .nat :=
  lets n (s.foldr (fun (cs, k) e => .guard (.atom .le (terms n cs).reverse k) e) (match unknown? n 0 with | some x => .var x | none => .failed))

theorem alone (n : Nat) (s : List (List Int × Int)) (v : Nat) (D : Derivation)
    (h : (checkValue .nil (query n s) (.ofNat v) D).isNone = true) : ¬ Derives .nil (query n s) (.ofNat v) :=
  value_excl (Option.isNone_iff_eq_none.mp h) (Total.ofNat v)

theorem set (n : Nat) (s : List (List Int × Int)) (g : Graph) (R : Reach) (h : checkReach .nil (query n s) g R = true) :
    checkReach .nil (query n s) g R = true := h

theorem use (n : Nat) (s : List (List Int × Int)) (g : Graph) (R : Reach) (v : Nat) (h : checkReach .nil (query n s) g R = true)
    (hv : R.has v = true) : ¬ Derives .nil (query n s) (.ofNat v) := checkReach_excl h hv

/-- `s'` is `s`, and another list in the control. -/
theorem other (n : Nat) (s s' : List (List Int × Int)) (g : Graph) (R : Reach) (v : Nat) (h : checkReach .nil (query n s) g R = true)
    (hv : R.has v = true) (hk : decide (keyOf .nil (turned n s') = keyOf .nil (query n s)) = true) :
    ¬ Derives .nil (turned n s') (.ofNat v) := shared_excl h (of_decide_eq_true hk) hv

theorem key (n : Nat) (s : List (List Int × Int)) (K : Key) (h : decide (keyOf .nil (query n s) = K) = true) :
    keyOf .nil (query n s) = K := of_decide_eq_true h

theorem filed (n : Nat) (s : List (List Int × Int)) (g : Graph) (R : Reach) (K : Key) (v : Nat) (h : checkReach .nil (query n s) g R = true)
    (h0 : keyOf .nil (query n s) = K) (hv : R.has v = true) (hk : decide (keyOf .nil (turned n s) = K) = true) :
    ¬ Derives .nil (turned n s) (.ofNat v) := shared_excl h ((of_decide_eq_true hk).trans h0.symm) hv

/-- `f args rest`, where each premise in `rest` is `rfl`. -/
partial def closed (p : Expr) (premises : Nat) : MetaM Expr := do
  if premises = 0 then return p
  let .forallE _ ok _ _ ← whnfCore (← inferType p) | throwError "no premise"
  closed (mkApp p (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok)) (premises - 1)

def add (name : Name) (proof : Expr) : MetaM Nat := do
  let type ← inferType proof
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value := proof }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  for ax in ← collectAxioms name do
    unless [``propext, ``Quot.sound].contains ax do throwError "{name}: {ax}"
  return (t1 - t0) / 1000

def average (ts : Array Nat) : Nat := ts.foldl (· + ·) 0 / max 1 ts.size

/-- The five times for one request. -/
def times (k : Name) (n : Nat) (s : List (List Int × Int)) (g : Graph) (R : Reach) (control : Bool) : MetaM (List Nat) := do
  let e := query n s
  let base := #[toExpr n, toExpr s]
  let mut tAlone := #[]
  let vs := (List.range 100).filter R.has |>.take 3
  for v in vs do
    let sys := valueSystem .nil e (.ofNat v)
    let .ok D := redo sys.1 sys.2 g | throwError "{k} at {v}"
    tAlone := tAlone.push (← add (.num (k ++ `alone) v) (← closed (mkAppN (mkConst ``alone) (base ++ #[toExpr v, toExpr D])) 1))
  let tSet ← add (k ++ `set) (← closed (mkAppN (mkConst ``set) (base ++ #[toExpr g, toExpr R])) 1)
  let h := mkConst (k ++ `set)
  let K := keyOf .nil e
  discard <| add (k ++ `key) (← closed (mkAppN (mkConst ``key) (base ++ #[toExpr K])) 1)
  let mut tUse := #[]
  let mut tFiled := #[]
  let mut tOther := #[]
  for v in vs do
    tUse := tUse.push (← add (.num (k ++ `use) v) (← closed (mkAppN (mkConst ``use) (base ++ #[toExpr g, toExpr R, toExpr v, h])) 1))
    tOther := tOther.push (← add (.num (k ++ `other) v)
      (← closed (mkAppN (mkConst ``other) (#[toExpr n, toExpr s, toExpr s, toExpr g, toExpr R, toExpr v, h])) 2))
    tFiled := tFiled.push (← add (.num (k ++ `filed) v)
      (← closed (mkAppN (mkConst ``filed) (base ++ #[toExpr g, toExpr R, toExpr K, toExpr v, h, mkConst (k ++ `key)])) 2))
  if control then
    let s' := s.map fun (cs, c) => (cs, c + 1)
    let wrong ← closed (mkAppN (mkConst ``other) (#[toExpr n, toExpr s, toExpr s', toExpr g, toExpr R, toExpr vs.head!, h])) 2
    let refused ← try discard <| add (k ++ `control) wrong; pure false catch _ => pure true
    unless refused do throwError "a changed guard was accepted"
  return [average tAlone, tSet, average tUse, average tOther, average tFiled]

def run (dir : System.FilePath) : MetaM Unit := do
  let h ← IO.FS.Handle.mk (dir / "kernel.out") .write
  let mut k := 0
  for x in ← entries "../m23/derivations.tsv" do
    if k % 12 = 0 || x.mode != "never" then
      let g := graphOf x.D
      let some R := reachWithin .nil (query x.n x.system) g 1000 | throwError "{x.name}: no set"
      let ts ← times (.num `m32 k) x.n x.system g R (k = 0)
      h.putStrLn ("\t".intercalate ([x.name, toString x.value, x.mode, toString R.period] ++ ts.map toString))
    k := k + 1
  let h ← IO.FS.Handle.mk (dir / "kernel-periods.out") .write
  for m in ([2, 8, 32, 128] : List Nat) do
    let s := [([1, (m : Int)], -((m : Int) + 1)), ([-1, -(m : Int)], (m : Int) + 1)]
    let g : Graph := ⟨[.sum [(1, .row 3), (1, .row 0)], .div m (.line 0), .sum [(1, .row 2), (1, .row 1)], .div m (.line 2),
      .sum [(1, .line 1), (1, .line 3)]], .line 4⟩
    let some R := reachWithin .nil (query 2 s) g 1000 | throwError "{m}: no set"
    let ts ← times (.num `m32m m) 2 s g R false
    h.putStrLn ("\t".intercalate ([toString m, toString R.period] ++ ts.map toString))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_meta do
  let some dir ← IO.getEnv "M32_OUT" | throwError "M32_OUT names no directory"
  run dir

end M32Kernel
