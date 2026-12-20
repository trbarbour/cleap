import Cleap
import Cleap.Std.Peano
import Cleap.Meta.CountGate
import KicsLean.CapsuleCount
open Cleap.Std (N)

/-!
# Cleap.Tests.E6GateFixture: a module with a declared count gate (step E6.1, T2)

doc/TASK-E6.md T2, Q2. A fixture, outside the main environment: one query `e6g` with a count gate
declared by `count_gate`, so `gateDeclExt` records `e6g.countGate`. `Cleap.Tests.E6GateJob` imports it
and runs only `#audit_generated` and `#audit_types`; `lake exe coverage --expect Cleap.Tests.E6GateFixture
--job Cleap.Tests.E6GateJob` fails, naming the gate (`scripts/test-checks.sh` §7). With
`Cleap.Tests.E6GateJobGated`, which also runs `#count_gate_audit`, it passes.
-/

open Cleap.Tests (N)
open KicsLean (HoleFreeRuns HoleFree ID)

namespace Cleap.Tests.E6GateFixture

/-- Generated Peano terms without holes or guards (as in `Cleap.Tests.CapsuleCount`). -/
inductive NoVar : N.L → Prop
  | zero : NoVar .zero
  | succ {x : N.L} : NoVar x → NoVar (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → N.L} :
      (∀ j, NoVar (alts j)) → NoVar (.choice i ars alts)
  | fail : NoVar .fail
  | cut : NoVar .cut

instance : HoleFree N.L := ⟨NoVar⟩

@[logic] def e6g : N := N.zero <|> N.zero

theorem e6g_holeFree : HoleFreeRuns e6g.R := fun _ => NoVar.choice fun j => by
  rcases j with _ | _ | j <;> first | exact NoVar.zero | exact NoVar.fail

count_gate e6g := e6g_holeFree

end Cleap.Tests.E6GateFixture
