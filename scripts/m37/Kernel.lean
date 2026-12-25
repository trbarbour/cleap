import Cleap.Bridge.M23Tests
import Cleap.Bridge.M37One

/-!
# What one remainder costs in Lean's kernel (step M37)

`scripts/m37/run.sh DIR` runs this file and writes `DIR/kernel.out`. For each request it adds these theorems five times, in turn, and records
the kernel's microseconds and the size of each proof:

* `alone`: `¬ Derives …` for one value, from its own derivation, which M23's check accepts;
* `one`: M37's check of one remainder, once;
* `one.use`: the statement `alone` from `one`, for the same value;
* `set`: M28's check of all remainders, once, for periods up to 512;
* `set.use`: the statement `alone` from `set`.

A size is the number of nodes of the proof written out, and of the different ones among them. The request itself is counted in it.
The controls are claims that the kernel must refuse: another remainder, a guard with another constant, and a period that doesn't fit.
-/

open Lean Meta Elab Command
open Cleap.Source (Ctx Tm Val Env Total Derives)
open Cleap.Bridge.LeastPoint (valueSystem)
open Cleap.Bridge.M23Tests (query named)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M28Reuse
open Cleap.Bridge.M37One

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation
deriving instance ToExpr for Graph
deriving instance ToExpr for Span
deriving instance ToExpr for Reach

namespace M37Kernel

theorem alone (n : Nat) (s : List (List Int × Int)) (v : Nat) (D : Derivation)
    (h : (checkValue .nil (query n s) (.ofNat v) D).isNone = true) : ¬ Derives .nil (query n s) (.ofNat v) :=
  value_excl (Option.isNone_iff_eq_none.mp h) (Total.ofNat v)

theorem one (n : Nat) (s : List (List Int × Int)) (g : Graph) (K : Class) (S : Span) (h : checkOne .nil (query n s) g K S = true) :
    checkOne .nil (query n s) g K S = true := h

theorem oneUse (n : Nat) (s : List (List Int × Int)) (g : Graph) (K : Class) (S : Span) (v : Nat) (h : checkOne .nil (query n s) g K S = true)
    (hv : (K.has v && S.has (v / K.period)) = true) : ¬ Derives .nil (query n s) (.ofNat v) := value_of_one h hv

theorem set (n : Nat) (s : List (List Int × Int)) (g : Graph) (R : Reach) (h : checkReach .nil (query n s) g R = true) :
    checkReach .nil (query n s) g R = true := h

theorem setUse (n : Nat) (s : List (List Int × Int)) (g : Graph) (R : Reach) (v : Nat) (h : checkReach .nil (query n s) g R = true)
    (hv : R.has v = true) : ¬ Derives .nil (query n s) (.ofNat v) := checkReach_excl h hv

/-- A class with the proof that its remainder is below the period, which the kernel computes. -/
def classExpr (K : Class) : Expr :=
  mkApp3 (mkConst ``Class.mk) (toExpr K.period) (toExpr K.rest)
    (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (toExpr (K.rest + 1)) (toExpr K.period) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)))

/-- `p`, where the last premise is `rfl`. -/
def closed (p : Expr) : MetaM Expr := do
  let .forallE _ ok _ _ ← whnfCore (← inferType p) | throwError "no premise"
  return mkApp p (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok)

/-- All nodes, and the different ones. -/
partial def size (e : Expr) : Nat × Nat :=
  let (all, m) := (go e).run {}
  (all, m.size)
where
  go (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
    if let some k := (← get)[e]? then return k
    let k ← match e with
      | .app f a => return ← keep e (1 + (← go f) + (← go a))
      | .lam _ t b _ | .forallE _ t b _ => pure (1 + (← go t) + (← go b))
      | .letE _ t v b _ => pure (1 + (← go t) + (← go v) + (← go b))
      | .mdata _ b | .proj _ _ b => pure (1 + (← go b))
      | _ => pure 1
    keep e k
  keep (e : Expr) (k : Nat) : StateM (Std.HashMap Expr Nat) Nat := do modify (·.insert e k); return k

def add (name : Name) (proof : Expr) : MetaM Nat := do
  let type ← inferType proof
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value := proof }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  for ax in ← collectAxioms name do
    unless [``propext, ``Quot.sound].contains ax do throwError "{name}: {ax}"
  return (t1 - t0) / 1000

def refused (name : Name) (proof : Expr) : MetaM Unit := do
  let before ← getEnv
  let ok ← try discard <| add name proof; pure false catch _ => pure true
  setEnv before
  unless ok do throwError "{name}: a wrong claim was accepted"

structure Request where
  name : String
  n : Nat
  system : List (List Int × Int)
  graph : Graph
  cls : Class
  value : Nat

def measure (h : IO.FS.Handle) (i : Nat) (q : Request) : MetaM Unit := do
  let e := query q.n q.system
  let base := #[toExpr q.n, toExpr q.system]
  let g := toExpr q.graph
  let K := classExpr q.cls
  let .ok S := Cleap.Bridge.M37One.one .nil e q.graph q.cls | throwError "{q.name}: the rules don't fit"
  let sys := valueSystem .nil e (.ofNat q.value)
  let .ok D := redo sys.1 sys.2 q.graph | throwError "{q.name}: no derivation"
  let v := toExpr q.value
  let R := if q.cls.period ≤ 512 then (reach .nil e q.graph q.cls.period).toOption else none
  for round in List.range 5 do
    let id (k : Name) : Name := .num (.num k i) round
    let put (k : Name) (p : Expr) : MetaM Unit := do
      let t ← add (id k) p
      let (all, different) := size p
      h.putStrLn ("\t".intercalate [q.name, toString q.cls.period, toString q.cls.rest, toString q.value, toString k, toString t, toString all, toString different])
    put `alone (← closed (mkAppN (mkConst ``alone) (base ++ #[v, toExpr D])))
    put `one (← closed (mkAppN (mkConst ``one) (base ++ #[g, K, toExpr S])))
    put `one.use (← closed (mkAppN (mkConst ``oneUse) (base ++ #[g, K, toExpr S, v, mkConst (id `one)])))
    if let some R := R then
      put `set (← closed (mkAppN (mkConst ``set) (base ++ #[g, toExpr R])))
      put `set.use (← closed (mkAppN (mkConst ``setUse) (base ++ #[g, toExpr R, v, mkConst (id `set)])))
  let claim (s : List (List Int × Int)) (P r : Nat) : MetaM Expr := do
    if h : r < P then closed (mkAppN (mkConst ``one) #[toExpr q.n, toExpr s, g, classExpr ⟨P, r, h⟩, toExpr S]) else throwError "no class"
  if q.cls.period ≥ 2 then
    refused `rest (← claim q.system q.cls.period (q.cls.rest + 1))
    refused `period (← claim q.system (q.cls.period + 1) q.cls.rest)
    -- The constant of the last equation is one larger, so another remainder is excluded.
    refused `guard (← claim (q.system.map fun (cs, k) => (cs, if (cs.headD 0) < 0 then k + 1 else k - 1)) q.cls.period q.cls.rest)

def requests : MetaM (List Request) := do
  let some far := named[5]? | throwError "no A:13958"
  let mk (name : String) (n : Nat) (s : List (List Int × Int)) (g : Graph) (P r v : Nat) : MetaM Request :=
    if h : r < P then pure ⟨name, n, s, g, ⟨P, r, h⟩, v⟩ else throwError "no class"
  let line (m v : Nat) : MetaM Request :=
    mk s!"line {m} at {v}" 2 [([1, (m : Int)], -((m : Int) + 1)), ([-1, -(m : Int)], (m : Int) + 1)]
      ⟨[.sum [(1, .row 3), (1, .row 0)], .div m (.line 0), .sum [(1, .row 2), (1, .row 1)], .div m (.line 2),
        .sum [(1, .line 1), (1, .line 3)]], .line 4⟩ m 0 v
  return (← mk "A:13958" far.n far.system (graphOf far.derivation) 20 0 far.value) :: 
    (← [(2, 0), (8, 0), (8, 800), (32, 0), (128, 0), (512, 0), (1000000000000, 0)].mapM fun (m, v) => line m v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_meta do
  let some dir ← IO.getEnv "M37_OUT" | throwError "M37_OUT names no directory"
  let h ← IO.FS.Handle.mk (dir / "kernel.out" : System.FilePath) .write
  let mut i := 0
  for q in ← requests do
    measure h i q
    i := i + 1

end M37Kernel
