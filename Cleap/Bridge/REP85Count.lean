import Cleap.Bridge.REP67Agrees
import Cleap.Bridge.REP85Order

/-!
# Cleap.Bridge.REP85Count: the count of a program with the generator's labels (step REP85, an experiment)

doc/TASK-LEAN-AFTER-928.md, "REP85"; doc/reports/REPORT-REP85.md. Step REP67 counts a generated query if it is the translation of
its source with the labels in the order of the text. `Late` asks for the same with the labels in the order of the generator, and
**`Late.count`** is the same count, with the world in that order. It is REP67's theorem carried along `late_shares`.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP85

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP35 Cleap.REP67

variable {α : Type} (I : RefIso α Bool.L)

/-- **The program `q` is the translation of the source `r` with the generator's labels**, at every fuel and place. -/
def Late (q : Program α) (r : Raw 0) : Prop :=
  ∀ (n : Nat) (s : Supply), I.toRef (q n s) = (r.lateTrans (.at s) n nobody 0).1

namespace Late

variable {I} {q : Program α} {r : Raw 0}

theorem total_eq (h : Late I q r) (s : Supply) (n budget : Nat) (v : Bool) :
    @total α I (Transport.normalize I.toRefMaps) (r.lateWorld (.at s)) (started q s) n budget v =
      shares (r.world (.at s)) (occurrences bit v (searchAt (fun n _ => r.run n s) n budget).answers) := by
  unfold total
  rw [searchAt_ref]
  refine (shares_back I _ v _).trans ?_
  rw [show (fun n s' => I.toRef (started q s n s')) = fun n _ => r.lateRun n s from funext fun n => funext fun _ => h n s]
  exact late_shares r s n budget v

/-- **The count of a generated program that reads its result**, at every place, positive fuel and budget from the source's bound
on. The world is that of the generator's labels. No premise is about a run. -/
theorem count (h : Late I q r) (hS : r.settled = true) (s : Supply) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) (v : Bool) :
    @total α I (Transport.normalize I.toRefMaps) (r.lateWorld (.at s)) (started q s) (n + 1) budget v = r.ways v :=
  (h.total_eq s _ _ v).trans (Raw.count_from (.at s) 0 hS n hb v).symm

end Late

end Cleap.REP85
