import Cleap.Bridge.REP212Balance
import Cleap.Tests.REP199Inner

/-!
# Cleap.Tests.REP212Three: step REP199's balanced tree in a program's environment (step REP212)

Brief REP212 of the work packages after #1635 (#1702); results in doc/reports/REPORT-REP212.md. The tables are those of
step REP199.

* **`client`**: a program with three shared bits, 1,849 runs of the part and 417 runs of the rest, has a balanced tree
  of one piece with a run that waits. So step REP199's example isn't out of reach of programs.
* `edge`: there too the first and the last run of the part don't wait.
* **`apart`**: nine tests tell the two pieces apart all the same.
* `small_reads`, `control`: a small program of the same kind, computed by the kernel. Its first run waits, and its tree
  isn't balanced.
* `no_place`: an environment whose choices have no place, as in step REP199, is none of these programs'.
-/

namespace Cleap.Tests.REP212Three

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Nine
open Cleap.Tests.REP199Inner (partC restC waitsAt)

/-- Step REP199's piece with a mark at one of its ends: behind four sides 0 and two sides 1. -/
def own₉ : Tr (Bool × Bool) :=
  .node none (.leaf (true, false)) (.node none
    (.node none
      (.node none (.leaf (true, false)) (.node none
        (.node none (.leaf (true, true)) (.node none (.leaf (true, false)) (.leaf (true, false))))
            (.leaf (true, false))))
      (.node none (.leaf (true, false)) (.leaf (false, false))))
    (.leaf (false, false)))

theorem own_same : own₉.map Prod.fst = REP199Inner.own := rfl

theorem suits : Suits₃ own₉ restC partC waitsAt where
  choices := by decide +kernel
  large := by decide +kernel
  room := by decide +kernel
  here := by decide +kernel
  even := by decide +kernel

/-- **A program with a balanced tree of one piece.** -/
theorem client : ∃ (t : Tr Bool) (q : Tr Unit) (r : Tr (Bool × Bool)),
    InnerRun (world₂ (prog₃ own₉ t q)) empty false r (tree₃ own₉ t q) ∧ q.size = 417 ∧ t.size = 1849 := by
  obtain ⟨t, q, r, i, a, b, _⟩ := client_of_tables suits
  exact ⟨t, q, r, i, a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

/-- **The edge obstruction there**: in each part that fits, neither the first nor the last run waits. -/
theorem edge : ∃ (t : Tr Bool) (q : Tr Unit), ∀ u ∈ pieces ((world₂ (prog₃ own₉ t q)).ask true empty),
    ¬ common (world₂ (prog₃ own₉ t q)) u (tree₃ own₉ t q) = [] →
      2 ≤ u.size ∧ ∀ b, ¬ Waits (look (world₂ (prog₃ own₉ t q)) (tip b u).2) := by
  obtain ⟨t, q, _, i, _⟩ := client_of_tables suits
  exact ⟨t, q, REP199Inner.edges i⟩

/-- **Balance doesn't make pieces alike.** Behind a part of `x₂` the second piece shows the balanced tree, where the
first one ends. Nine tests tell them apart. -/
theorem apart : ∃ (t : Tr Bool) (q : Tr Unit) (N : Tr Bool), let W := world₂ (prog₃ own₉ t q)
    (∃ r, InnerRun W empty false r (tree₃ own₉ t q)) ∧
      (∃ u ∈ pieces (W.ask true empty), shows W (u.bind fun y => run W (piece N) y.2) = tree₃ own₉ t q) ∧
      ¬ ∀ ds ∈ nine, seen W (.ask true (.done false) (.done false)) ds empty =
        seen W (.ask true (piece N) (piece N)) ds empty := by
  obtain ⟨t, q, r, i, _, _, _, l⟩ := client_of_tables suits
  refine ⟨t, q, own₃ (mark own₉), ⟨r, i⟩, l, told_apart i.one (v := false) (fun y hy z hz => ?_) (by decide)⟩
  have ⟨_, _, h⟩ := three_false (start₃ ..) (leafs_mem hy)
  exact (three_false h (leafs_mem hz)).1

/-! ## A small program, computed -/

/-- A piece with two ends, a part with two runs, and a rest with two runs. -/
def small : Cleap.Trace.Tm [] Duo := prog₃ (.node none (.leaf (true, true)) (.leaf (false, false)))
  (.node none (.leaf true) (.leaf false)) (.node none (.leaf ()) (.leaf ()))
/-- Its tree. -/
def smallD : Tr (Tr (Bool × Bool)) := tree₃ (.node none (.leaf (true, true)) (.leaf (false, false)))
  (.node none (.leaf true) (.leaf false)) (.node none (.leaf ()) (.leaf ()))

/-- **The runtime's own reading agrees with the trees**: the first field asks for the part, then for the piece, and then
for the rest. The second one asks for the piece first. -/
theorem small_reads : ((world₂ small).ask false empty).map Prod.fst = .node (some 0)
      (.node (some 0) (.node (some 0) (.leaf false) (.leaf false)) (.node (some 0) (.leaf false) (.leaf false)))
      (.node (some 0) (.leaf false) (.leaf false)) ∧
    ((world₂ small).ask true empty).map Prod.fst = .node (some 0)
      (.node (some 0) (.leaf false) (.leaf false)) (.node (some 0) (.node (some 0) (.leaf false) (.leaf false))
          (.leaf false)) := by
  decide +kernel

/-- What the run that waits leaves. -/
def rest : Tr (Bool × Bool) := .node (some 0) (.leaf (false, false)) (.leaf (false, false))

/-- **An ordinary control**: one run waits and the tree goes on from the start behind one part, but the run is at the
edge, and the tree isn't balanced. -/
theorem control : smallD ∈ onward (world₂ small) empty false ∧ Held (world₂ small) empty smallD ∧
    Edged (world₂ small) empty smallD ∧ ¬ Balanced (shows (world₂ small) ((world₂ small).ask true empty)) smallD := by
  have h : smallD ∈ onward (world₂ small) empty false ∧ Held (world₂ small) empty smallD ∧
    Edged (world₂ small) empty smallD := by decide +kernel
  have n : ¬ marked (heavy (0, 0)) rest (shows (world₂ small) ((world₂ small).ask true empty)) *
      (wsize (heavy (0, 0)) smallD - 1) = marked (heavy (0, 0)) rest smallD *
        (wsize (heavy (0, 0)) (shows (world₂ small) ((world₂ small).ask true empty)) - wsize (heavy (0, 0)) smallD) :=
            by
    decide +kernel
  exact ⟨h.1, h.2.1, h.2.2, fun b => n (b.even rest (Nat.le_refl 2) (0, 0))⟩

/-! ## What is excluded -/

/-- **An environment whose choices have no place**, like that of step REP199, mirrors none of these programs. Its trees
do once each choice gets the place 0, which is what `mark` does. -/
theorem no_place (M : Tr (Bool × Bool)) (t : Tr Bool) (q : Tr Unit) {A B : Tr Bool} {T U : Tr Bool} {r : Tr Unit}
    (e : T = .node none A B) (hT : 2 ≤ T.size) (hU : 2 ≤ U.size) (hr : 2 ≤ r.size)
    (same : (fill r () T).size = (fill r () U).size) (R : State → Stage → Prop) (h : R empty .start) :
    ¬ Mirror (world₂ (prog₃ M t q)) (world T U r hT hU hr same) R := by
  subst e
  exact unplaced (l := true) (fun b hb => by obtain ⟨_, _, e⟩ := Tr.mem_map.mp hb; exact e) rfl h

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.three_mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms three_mirror
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.client_of_tables' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms client_of_tables
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Nine.told_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms told_apart
/-- info: 'Cleap.Tests.REP212Three.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms client
/-- info: 'Cleap.Tests.REP212Three.edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms edge
/-- info: 'Cleap.Tests.REP212Three.apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms apart
/-- info: 'Cleap.Tests.REP212Three.small_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms small_reads
/-- info: 'Cleap.Tests.REP212Three.control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms control
/-- info: 'Cleap.Tests.REP212Three.no_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_place

end Cleap.Tests.REP212Three
