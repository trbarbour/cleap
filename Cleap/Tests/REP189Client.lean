import Cleap.Bridge.REP189Level
import Cleap.Tests.REP177Seven

/-!
# Cleap.Tests.REP189Client: a balanced tree, and held trees that aren't (step REP189)

doc/TASK-LEAN-AFTER-1508.md (#1570), "REP189"; results in doc/reports/REPORT-REP189.md. The environments are those of
steps REP143, REP165 and REP177.

* **`ten_all`**: step REP177's tree with seven ends is balanced for all weights, not only for 36 pairs.
* `ten_sharp`: its run that waits takes both sides exactly twice. `ten_not_held`: it isn't the tree of one piece.
* **`held_differ`**: 298 held trees of the 20 environments `alike`. For each some weights tell the two sides apart.
* `shallow_all`: in all environments of steps REP165 and REP177 with six or seven runs, 40 in all, no tree is balanced.
* `middle`: a held tree that `held_unbalanced` doesn't cover.
-/

namespace Cleap.Tests.REP189Client

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine
open Cleap.Tests.TraceCount (Bits)
open Cleap.Tests.REP143Six (of)
open Cleap.Tests.REP165Six (seven left)
open Cleap.Tests.REP177Seven (single ten rest₄)

/-- What the runs of `x₂` leave. -/
def runs (d : Tm [] Bits) : Tr (Tr (Bool × Bool)) := shows (world₂ d) ((world₂ d).ask true empty)
/-- The trees that go on. -/
def trees (d : Tm [] Bits) : List (Tr (Tr (Bool × Bool))) := onward (world₂ d) empty false

/-- The two sides of `Alone` are equal, for each tree that waits and for all weights. -/
def Equal (d : Tm [] Bits) (D : Tr (Tr (Bool × Bool))) : Prop := ∀ q, Waits q → ∀ p,
  wsum (heavy p) (hits (world₂ d) q) ((world₂ d).ask true empty) * (wsize (heavy p) D - 1) =
    wmarks (heavy p) q D * (wsize (heavy p) ((world₂ d).ask true empty) - wsize (heavy p) D)

/-! ## The balanced tree -/

/-- **Step REP177's tree is balanced for all weights.** That step checked 36 pairs and left the rest to its report. -/
theorem ten_all : ∀ D ∈ trees ten, D.size = 7 → Balanced (runs ten) D := by
  have h : ∀ D ∈ trees ten, D.size = 7 → Members (terms (fun _ => tick true) ((runs ten).bind id))
      (terms (fun _ => tick true) (D.bind id)) ∧
        ∀ q ∈ leafs (runs ten) ++ leafs D, 2 ≤ q.size → Evened (runs ten) D q := by decide +kernel
  exact fun D m e => balanced_of (h D m e).1 (h D m e).2

/-- **The bound is sharp**: its run that waits takes each side twice, and not three times. -/
theorem ten_sharp : (∀ b, Turns b (runs ten) 2) ∧ ∀ b, ¬ Turns b (runs ten) 3 := by decide +kernel

/-- Only one run waits there. So `Held` can't be left out of `held_unbalanced`, and this tree isn't `Held`. -/
theorem ten_not_held : Single rest₄ (runs ten) ∧ Waits rest₄ ∧
    ∀ D ∈ trees ten, D.size = 7 → Edged (world₂ ten) empty D ∧ ¬ Held (world₂ ten) empty D := by decide +kernel

/-- Its first way is as long as that of the whole tree, as `Balanced.rim` says. -/
theorem ten_rim : ∀ b, rim b rest₄ = 2 ∧ rim b ((runs ten).bind id) = 2 := by decide +kernel

/-! ## Held trees -/

/-- What the results ask of an environment. -/
def Fits (d : Tm [] Bits) : Prop := ¬ Knows (world₂ d) true empty ∧
  (∀ t ∈ leafs ((world₂ d).ask false empty), Knows (world₂ d) true t.2) ∧ FairAll (world₂ d) empty
instance : DecidablePred Fits := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- What waits in the environments `alike`: one more toss. -/
def rest₂ : Tr (Bool × Bool) := .node (some 1) (.leaf (false, false)) (.leaf (false, false))

/-- The trees to which `held_unbalanced` applies. -/
def covered (d : Tm [] Bits) : List (Tr (Tr (Bool × Bool))) :=
  (trees d).filter fun D => decide (Held (world₂ d) empty D ∧ Edged (world₂ d) empty D)

theorem held_differ : (∀ x ∈ REP177Seven.alike, ∀ D ∈ covered (seven x.1 x.2), ¬ Equal (seven x.1 x.2) D) ∧
    ((REP177Seven.alike.map fun x => (covered (seven x.1 x.2)).length).sum = 298) := by
  have h : ∀ x ∈ REP177Seven.alike, Fits (seven x.1 x.2) ∧ Single rest₂ (runs (seven x.1 x.2)) := by decide +kernel
  refine ⟨fun x hx D m => ?_, by decide +kernel⟩
  obtain ⟨⟨a, b, c⟩, g⟩ := h x hx
  obtain ⟨m, e⟩ := List.mem_filter.mp m
  have ⟨k, e⟩ := of_decide_eq_true e
  exact held_unbalanced (late_of a b) (fair_of c) m (q := rest₂) (show 2 ≤ 2 from Nat.le_refl 2) g k e

/-- **An importing client** of one of them: the tree with four ends, behind the run that waits. -/
theorem first_four : ∃ D ∈ trees (seven 16 [1, 0, 0, 0, 0, 0, 0]), D.size = 4 ∧
    Held (world₂ (seven 16 [1, 0, 0, 0, 0, 0, 0])) empty D ∧ ¬ Equal (seven 16 [1, 0, 0, 0, 0, 0, 0]) D := by
  have h : ∃ D ∈ covered (seven 16 [1, 0, 0, 0, 0, 0, 0]), D.size = 4 := by decide +kernel
  obtain ⟨D, m, e⟩ := h
  have ⟨n, k⟩ := List.mem_filter.mp m
  exact ⟨D, n, e, (of_decide_eq_true k).1, held_differ.1 _ List.mem_cons_self D m⟩

/-! ## Any tree -/

theorem shallow {d : Tm [] Bits} (f : Fits d) (two : 2 ≤ ((world₂ d).ask true empty).size)
    (n : ∃ b, ¬ Turns b (runs d) 2) : ∀ D ∈ trees d, ¬ Equal d D := fun _ m =>
  have ⟨a, b, c⟩ := f
  have ⟨_, n⟩ := n
  shallow_unbalanced (late_of a b) (fair_of c) m two n

/-- **No tree at all is balanced in these environments.** -/
theorem shallow_all : (∀ x ∈ left, ∀ D ∈ trees (of x.1 x.2), ¬ Equal (of x.1 x.2) D) ∧
    ∀ x ∈ REP177Seven.alike ++ single, ∀ D ∈ trees (seven x.1 x.2), ¬ Equal (seven x.1 x.2) D := by
  have h : ∀ x ∈ left, Fits (of x.1 x.2) ∧ 2 ≤ ((world₂ (of x.1 x.2)).ask true empty).size ∧
      ∃ b, ¬ Turns b (runs (of x.1 x.2)) 2 := by decide +kernel
  have h' : ∀ x ∈ REP177Seven.alike ++ single, Fits (seven x.1 x.2) ∧ 2 ≤ ((world₂ (seven x.1 x.2)).ask true empty).size ∧
      ∃ b, ¬ Turns b (runs (seven x.1 x.2)) 2 := by decide +kernel
  exact ⟨fun x hx => shallow (h x hx).1 (h x hx).2.1 (h x hx).2.2,
    fun x hx => shallow (h' x hx).1 (h' x hx).2.1 (h' x hx).2.2⟩

/-- **What `held_unbalanced` leaves open**: a held tree behind all seven runs, where the run that waits is neither the
first nor the last one. Here `shallow_all` settles it. -/
theorem middle : ∃ D ∈ trees (seven 44 [0, 0, 1, 0, 0, 0, 0]), D.size = 7 ∧
    Held (world₂ (seven 44 [0, 0, 1, 0, 0, 0, 0])) empty D ∧
      ¬ Edged (world₂ (seven 44 [0, 0, 1, 0, 0, 0, 0])) empty D := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.held_unbalanced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.held_unbalanced
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.shallow_unbalanced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FieldsEnv.Nine.shallow_unbalanced
/-- info: 'Cleap.Tests.REP189Client.ten_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ten_all
/-- info: 'Cleap.Tests.REP189Client.ten_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ten_sharp
/-- info: 'Cleap.Tests.REP189Client.ten_not_held' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ten_not_held
/-- info: 'Cleap.Tests.REP189Client.held_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms held_differ
/-- info: 'Cleap.Tests.REP189Client.shallow_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shallow_all

end Cleap.Tests.REP189Client
