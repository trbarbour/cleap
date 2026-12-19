import Cleap.Bridge.PathRun

/-!
# Cleap.Bridge.B7FastB: a schedule named `fast` (step B7, O1, O2)

doc/TASK-B7.md B7.1. One of two schedules with the same short name `fast` in two namespaces
(the other is `Cleap.Bridge.B7FastA.fast`). This one triples every stage of the default schedule
and keeps its solver; its two facts are transferred from the default's by H1 and H2
(`ResourceProgress.mono`, `LeafProgress.mono_sameSolver`), not proved again.
-/

namespace Cleap.Bridge.B7FastB

/-- Every stage of the default schedule, tripled; the same solver. -/
def fast : KicsLean.ISchedule :=
  ⟨fun j => ⟨3 * (Cleap.Bridge.defaultSchedule.stage j).fuel,
    3 * (Cleap.Bridge.defaultSchedule.stage j).nodes,
    3 * (Cleap.Bridge.defaultSchedule.stage j).credit⟩, Cleap.Bridge.defaultSchedule.solver⟩

@[logic_schedule_fact]
theorem fast_resource : Cleap.Bridge.ResourceProgress fast :=
  Cleap.Bridge.defaultSchedule_resource.mono
    ⟨0, fun _ _ => ⟨Nat.le_mul_of_pos_left _ (by decide), Nat.le_mul_of_pos_left _ (by decide)⟩⟩

@[logic_schedule_fact]
theorem fast_leaf : Cleap.Bridge.LeafProgress fast :=
  Cleap.Bridge.defaultSchedule_leaf.mono_sameSolver 0
    (fun _ _ => Nat.le_mul_of_pos_left _ (by decide)) (fun _ _ => rfl)

end Cleap.Bridge.B7FastB
