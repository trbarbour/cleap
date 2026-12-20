import Cleap.Tests.RunGenerated

/-!
# Tests of the bound on alternatives (step S4, A3: E5, E6, K4)

* **K4** as the brief states it asks for a generated query with a choice of three alternatives
  and a generated bound of 3. The lifter has no such choice: `a <|> b <|> c` lifts to two binary
  choices (`Cleap.choice2`), and narrowing a connected type (numbers, Booleans) has two
  alternatives. So the generated bound of `tri` is **2**, and the run theorem applies with it
  (`tri_bbranching`, `tri_root_kids`). A finding (REPORT-S4).
* **K4 by hand** (`ter`): a reference term with one choice of three alternatives has the bound 3
  (`ter_aw`), so `BBranching` 3 by E5 (`ter_bbranching`), and not 2: its root has three children
  (`ter_not_two`). The bound counts alternatives, not fields (`terF`: one alternative with two
  fields, bound 1).
* **E6** is `RunGenerated.z7_run` (no hypothesis); `#logic_alts` shows the generated bounds.
-/

namespace Cleap.Tests.AltBound

open KicsLean
open Cleap.Tests

open Cleap.Std (N) in
/-- Three alternatives through `<|>`. -/
@[logic] def tri : N := (N.zero <|> N.succ N.zero) <|> N.succ (N.succ N.zero)

/-- info: tri: bounded: tri.alts -/
#guard_msgs in #logic_alts tri

/-- info: RunGenerated.z7: bounded: RunGenerated.z7.alts -/
#guard_msgs in #logic_alts RunGenerated.z7

/-- **K4 (generated).** The bound of `tri` is two at every fuel, and gives the common branching
bound. -/
theorem tri_bbranching : ∀ m, BBranching tri.ctx (tri.L m Supply.root) 2 := tri.bbranching

/-- The outer `<|>` (site `[1]`) at the root: two children, as the bound says. -/
theorem tri_root_kids : RunGenerated.bview (bchildren tri.ctx Branch.root
    (BranchProbe.bprobe Branch.root (tri.L 0 Supply.root))) =
    [([(.prog [1], .ctor 0 0)], []), ([(.prog [1], .ctor 1 0)], [])] := by
  decide +kernel

/-! ## K4 by hand: three alternatives -/

/-- One choice of three alternatives. -/
def ter : N.L := .choice (.prog [0]) [0, 0, 0] fun
  | 0 => .zero
  | 1 => .succ .zero
  | _ => .succ (.succ .zero)

theorem ter_aw : AltShape.AW 3 ter :=
  N.L.AW.choice (Nat.le_refl _) fun k _ => match k with
    | 0 => .zero
    | 1 => .succ .zero
    | _ + 2 => .succ (.succ .zero)

/-- **K4 (by hand).** E5 gives the branching bound 3. -/
theorem ter_bbranching (S : TypingCtx) : BBranching S ter 3 :=
  bbranching_of_aw S (by decide) ter_aw

/-- And no smaller one: the root has three children. -/
theorem ter_not_two : ¬ BBranching (fun _ => none) ter 2 := fun h => by
  have := h Branch.root
  revert this
  decide

/-- The bound counts alternatives, not fields: one alternative of two fields has bound 1. -/
def terF : N.L := .choice (.prog [0]) [2] fun _ => .zero

theorem terF_aw : AltShape.AW 1 terF :=
  N.L.AW.choice (Nat.le_refl _) fun _ _ => .zero

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.AltBound.tri_bbranching' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tri_bbranching
/-- info: 'Cleap.Tests.AltBound.ter_bbranching' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ter_bbranching

end Cleap.Tests.AltBound
