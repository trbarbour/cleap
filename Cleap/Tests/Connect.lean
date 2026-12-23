import Cleap.Tests.Basic
open Cleap.Std (N)

/-!
# Cleap.Tests.Connect: generated types on the verified runtime (TASK-3i I1, decision J1)

`deriving Lifted` connects a generated type to a hand-written reference of the same shape
(`Cleap.Meta.Connect`). These tests pin:

* C1: which types connect (Peano shape, two-constant shape) and which don't (parameters,
  other shapes);
* C2: every runtime instance resolves for the connected types, including a user type of
  Boolean shape (`Coin`), and `sem` decodes into the user's type;
* C3: the generated maps are inverse to each other, and the generated `narrow` is the
  reference's, by the generated theorems;
* C4: the real search (`KicsLean.searchAt`, `Refining.search`) runs on generated code, with
  answers in the user's type.
-/

namespace Cleap.Tests.Connect

open Cleap.Tests

/-- A user type of Boolean shape. -/
inductive Coin where
  | heads
  | tails
  deriving DecidableEq, Repr, Lifted

/-- Three constants: no reference has this shape. -/
inductive Tri where
  | a | b | c
  deriving Lifted

/-- A Peano-like type with an extra field kind: not connected. -/
inductive Tagged where
  | none
  | tag (b : Bool) (t : Tagged)
  deriving Lifted

/-- Regression (Codex on PR 27): a Peano type whose recursive field is implicit connects; the
generated maps apply its constructor explicitly. -/
inductive ImplicitPeano where
  | zero
  | succ {pred : ImplicitPeano}
  deriving Lifted

/-- Regression (Codex on PR 27): a constructor named like a generated helper leaves the type
unconnected instead of making `deriving Lifted` fail. -/
inductive Token where
  | toRef
  | other
  deriving Lifted

/-- Regression (Codex on PR 49): a constructor named like a goodness helper (`SW`) costs the
type its goodness only; it stays connected to the runtime. -/
inductive Sw where
  | SW
  | other
  deriving Lifted

/-! ## C1: which types connect -/

/-- info: Cleap.Std.N.L is connected to KicsLean.N.L over Nat -/
#guard_msgs in #logic_connection N

/-- info: Bool.L is connected to KicsLean.Bool.L over Bool -/
#guard_msgs in #logic_connection Bool

/-- info: Cleap.Tests.Connect.Coin.L is connected to KicsLean.Bool.L over Bool -/
#guard_msgs in #logic_connection Coin

/-- info: Cleap.Tests.Connect.ImplicitPeano.L is connected to KicsLean.N.L over Nat -/
#guard_msgs in #logic_connection ImplicitPeano

example (v : Nat) : ImplicitPeano.L.toVal (ImplicitPeano.L.ofVal v) = v :=
  ImplicitPeano.L.toVal_ofVal v

/--
info: Cleap.Tests.Connect.Token.L is not connected to the runtime; it has a generated probe (search without proofs)
-/
#guard_msgs in #logic_connection Token

/-- info: Cleap.Tests.Connect.Sw.L is connected to KicsLean.Bool.L over Bool -/
#guard_msgs in #logic_connection Sw

example : (Sw.L.toVal (Sw.L.ofVal true)) = true := Sw.L.toVal_ofVal true

example : Token.L := Token.L.toRef

/--
info: List.L is not connected to the runtime; it has a generated probe (search without proofs)
-/
#guard_msgs in #logic_connection List

/--
info: Option.L is not connected to the runtime; it has a generated probe (search without proofs)
-/
#guard_msgs in #logic_connection Option

/--
info: Cleap.Tests.Connect.Tri.L is not connected to the runtime; it has a generated probe (search without proofs)
-/
#guard_msgs in #logic_connection Tri

/--
info: Cleap.Tests.Connect.Tagged.L is not connected to the runtime; it has a generated probe (search without proofs)
-/
#guard_msgs in #logic_connection Tagged

/-! ## C2: the instances resolve, and decode into the user's type -/

example : KicsLean.Normalize N.L := inferInstance
example : KicsLean.Semantics N.L N := inferInstance
example : KicsLean.ApproxOrder N.L := inferInstance
example : KicsLean.Unify N.L := inferInstance
example : KicsLean.Agrees N.L N := inferInstance
example : KicsLean.Completes N.L N := inferInstance
example : KicsLean.LawfulProbe N.L := inferInstance
example : KicsLean.Completes _root_.Bool.L Bool := inferInstance
example : KicsLean.Completes Coin.L Coin := inferInstance
example : KicsLean.LawfulProbe Coin.L := inferInstance

/-- `sem` of a ground generated value is the user's value. -/
theorem sem_two (σ : KicsLean.Valuation) :
    KicsLean.Semantics.sem σ (N.L.succ (N.L.succ N.L.zero)) = .value (n 2) := rfl

theorem sem_tails (σ : KicsLean.Valuation) :
    KicsLean.Semantics.sem σ Coin.L.tails = .value Coin.tails := rfl

/-- A hole decodes through the reference and the value map: `σ` gives `succ zero`. -/
theorem sem_hole :
    KicsLean.Semantics.sem (fun _ => .app 1 [.app 0 []]) (N.L.hole (.prog [])) =
      .value (n 1) := rfl

-- An unconnected type has a generated probe (TASK-3i I6) but no laws: no `Semantics`.
example : KicsLean.Normalize Tri.L := inferInstance

/--
error: failed to synthesize instance of type class
  KicsLean.Semantics Tri.L Tri

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : KicsLean.Semantics Tri.L Tri := inferInstance

-- The runtime's unifiers for pairs and lists have no proved laws, so their instances are
-- scoped to `KicsLean.Unverified` (tests only): nothing resolves them by default.

/--
error: failed to synthesize instance of type class
  KicsLean.Unify (KicsLean.Pair.L KicsLean.N.L KicsLean.N.L)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : KicsLean.Unify (KicsLean.Pair.L KicsLean.N.L KicsLean.N.L) := inferInstance

/--
error: failed to synthesize instance of type class
  KicsLean.Unify (KicsLean.List.L KicsLean.N.L)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : KicsLean.Unify (KicsLean.List.L KicsLean.N.L) := inferInstance

open scoped KicsLean.Unverified in
example : KicsLean.Unify (KicsLean.Pair.L KicsLean.N.L KicsLean.N.L) := inferInstance

/-! ## C3: the generated theorems -/

example (t : N.L) : N.L.ofRef (N.L.toRef t) = t := N.L.ofRef_toRef t
example (t : KicsLean.N.L) : N.L.toRef (N.L.ofRef t) = t := N.L.toRef_ofRef t
example (v : Nat) : N.L.toVal (N.L.ofVal v) = v := N.L.toVal_ofVal v
example (i : KicsLean.ID) (k : KicsLean.N.L → KicsLean.N.L) :
    N.L.narrow i (fun z => k (N.L.toRef z)) = KicsLean.N.L.narrow i k := N.L.toRef_narrow i k
example (i : KicsLean.ID) (k : Coin.L → Coin.L) :
    Coin.L.narrow i k = KicsLean.Bool.L.narrow i (fun r => k (Coin.L.ofRef r)) :=
  Coin.L.narrow_eq i k

/-! ## C4: the real search on generated code -/

@[logic] def add : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (add x y)

/-- `add x 1` for a free `x`, as a `Program` over the generated `N.L`. -/
def addOne : KicsLean.Program N.L := fun fuel s =>
  add.L fuel (KicsLean.NonDet.hole (KicsLean.Supply.id s)) (N.L.succ N.L.zero)

/-- The values of the answers, as user values (ground answers only). -/
def values (r : KicsLean.Result N.L) : List (Option N) :=
  r.answers.map fun a => (KicsLean.N.L.toNat? (N.L.toRef a.value)).map N.L.ofVal

-- At fuel 2 the search narrows `x` to `0` and `1`, then meets a cut.
#guard values (KicsLean.searchAt addOne 2) = [some (n 1), some (n 2)]
#guard (KicsLean.searchAt addOne 2).flags.narrowingCut

/-- A free value of the user's Boolean-shaped type, narrowed by the generated `narrow`. -/
def flip : KicsLean.Program Coin.L := fun _ s => Coin.L.narrow (KicsLean.Supply.id s) id

#guard ((KicsLean.searchAt flip 1).answers.map fun a => Coin.L.ofVal <$>
  (match Coin.L.toRef a.value with
   | .false => some false | .true => some true | _ => none)) = [some .heads, some .tails]

end Cleap.Tests.Connect
