import Cleap.Bridge.REP60Alone
import Cleap.Tests.REP46Five
import Cleap.Tests.REP49Envs
import Cleap.Tests.REP52Reruns

/-!
# Cleap.Tests.REP60Which: which of five tests decide, with two environments (step REP60)

doc/TASK-LEAN-AFTER-754.md; results in doc/reports/REPORT-REP60.md. Two programs, each an environment `x` of one bit
and a piece that gives a bit `y`. The five tests are `x` alone, `y`, `(x, y)`, `(y, x)`, and two runs of the piece.

* **`which`**: exactly the sets that have one of three decide every client: `x`, `(y, x)`, two runs; or `x`, `y`,
  `(x, y)`, `(y, x)`; or `y`, `(x, y)`, `(y, x)`, two runs.
* **`three_least`**: no other set is minimal for inclusion. **`least_size`**: three tests are the fewest, and only the
  first set has three.
* `two_tosses`: the example of doc/REVIEW-LEAN-AFTER-754.md, computed. The two tests of step REP52 miss it.
* `which_bit`: a pair that only `x` and `(x, y)` tell apart. The other pairs are those of steps REP18, REP42 and REP49.
* `five_fields`: the 226 orders of step REP46 for two environments.
-/

namespace Cleap.Tests.REP60Which

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP5Independent (not_agree)
open Cleap.Tests.REP18Open Cleap.Tests.REP21Calls Cleap.Tests.REP42Twice
open Cleap.Tests.REP49Envs (tossed needs_x x_needed_by_runs)
open Cleap.Tests.REP52Reruns (rerun_and_two)

/-! ## The example of the review -/

/-- `x` tosses twice, and is `true`. -/
def twoTosses : Tm [] Bit := .ite toss constant constant
/-- Ask for `x`, and give `true`. -/
def readsTrue : Piece := .ite x (.lit true) (.lit true)

/-- **The two tests of step REP52 don't decide for two environments.** In one program `x` tosses once, and the piece
tosses a coin of its own. In the other `x` tosses twice, and the piece asks for `x`. All values are `true`. Two runs,
`(y, x)` and `(x, y)` have two tosses in both. `x` alone has one or two, and so has `y`. -/
theorem two_tosses :
    (Agree (calls constant tossed rerun) (calls twoTosses readsTrue rerun) ∧
      Agree (inEnv constant tossed askYX) (inEnv twoTosses readsTrue askYX) ∧
      Agree (inEnv constant tossed askXY) (inEnv twoTosses readsTrue askXY)) ∧
    ¬ Agree constant twoTosses ∧ ¬ Agree (inEnv constant tossed askY) (inEnv twoTosses readsTrue askY) :=
  ⟨⟨agree_of_bound 2 (by decide), agree_of_bound 2 (by decide), agree_of_bound 2 (by decide)⟩,
    not_agree [false] (by decide), not_agree [false] (by decide)⟩

/-- The runs, with every demand written out: `rerun` and `(y, x)` on both sides, and `x`. -/
example : outcome (run (calls constant tossed rerun) [false, true]) = .ok (true, true) [⟨1, false⟩, ⟨1, true⟩] [] ∧
    outcome (run (calls twoTosses readsTrue rerun) [false, true]) = .ok (true, true) [⟨1, false⟩, ⟨1, true⟩] [] ∧
    outcome (run (inEnv constant tossed askYX) [false, true]) = .ok (true, true) [⟨1, false⟩, ⟨1, true⟩] [] ∧
    outcome (run (inEnv twoTosses readsTrue askYX) [false, true]) = .ok (true, true) [⟨1, false⟩, ⟨1, true⟩] [] ∧
    outcome (run constant [false, true]) = .ok true [⟨1, false⟩] [true] ∧
    outcome (run twoTosses [false, true]) = .ok true [⟨1, false⟩, ⟨1, true⟩] [] := by decide

/-! ## Which of two tosses `x` shows -/

/-- Two tosses, and the first one; two tosses, and the second one. -/
def firstOf : Tm [] Bit := .ite toss (.ite toss (.lit false) (.lit false)) constant
def secondOf : Tm [] Bit := .ite toss toss toss
/-- Toss a coin, then ask for `x`; ask for `x`, then toss a coin. The result is `true`. -/
def tossThenX : Piece := .ite toss readsTrue readsTrue
def xThenToss : Piece := .ite x tossed tossed

/-- **Only `x` and `(x, y)` tell these apart.** In `(y, x)` the value of `x` is the second toss of three in both. -/
theorem which_bit :
    (Agree (inEnv firstOf tossThenX askY) (inEnv secondOf xThenToss askY) ∧
      Agree (inEnv firstOf tossThenX askYX) (inEnv secondOf xThenToss askYX) ∧
      Agree (calls firstOf tossThenX rerun) (calls secondOf xThenToss rerun)) ∧
    ¬ Agree firstOf secondOf ∧ ¬ Agree (inEnv firstOf tossThenX askXY) (inEnv secondOf xThenToss askXY) :=
  ⟨⟨agree_of_bound 3 (by decide), agree_of_bound 3 (by decide), agree_of_bound 4 (by decide)⟩,
    not_agree [false, true] (by decide), not_agree [false, true, false] (by decide)⟩

/-! ## The five tests -/

/-- `x` alone, `y`, `(x, y)`, `(y, x)`, and two runs. -/
inductive Probe : Type where
  | x | y | xy | yx | rerun
  deriving DecidableEq

/-- The two programs agree in this test. -/
def Probe.Passed (d d' : Tm [] Bit) (e e' : Piece) : Probe → Prop
  | .x => Agree d d'
  | .y => Agree (inEnv d e askY) (inEnv d' e' askY)
  | .xy => Agree (inEnv d e askXY) (inEnv d' e' askXY)
  | .yx => Agree (inEnv d e askYX) (inEnv d' e' askYX)
  | .rerun => Agree (calls d e Uses.rerun) (calls d' e' Uses.rerun)

/-- A set of tests decides every client of either kind, for all environments and pieces. -/
def Decides (S : Probe → Bool) : Prop :=
  ∀ (d d' : Tm [] Bit) (e e' : Piece), (∀ p, S p = true → p.Passed d d' e e') → Same₂ d d' e e'

/-- The three sets. -/
def first : Probe → Bool | .x | .yx | .rerun => true | _ => false
def shared : Probe → Bool | .rerun => false | _ => true
def without_x : Probe → Bool | .x => false | _ => true

/-- `S` has all tests of `T`. -/
def Has (S T : Probe → Bool) : Prop := ∀ p, T p = true → S p = true

theorem first_decides : Decides first := fun _ _ _ _ h => three_tests.mp ⟨h .x rfl, h .yx rfl, h .rerun rfl⟩
theorem shared_decides : Decides shared := fun _ _ _ _ h =>
  REP49Envs.all_clients (h .x rfl) (h .y rfl) (h .xy rfl) (h .yx rfl)
theorem without_x_decides : Decides without_x := fun _ _ _ _ h =>
  Reruns.four_tests.mp ⟨h .y rfl, h .xy rfl, h .yx rfl, h .rerun rfl⟩

/-- Two programs that differ for some client, and agree in all tests but `p` and `q`: a set that decides
has one of these. -/
theorem one_of {S : Probe → Bool} (h : Decides S) (p q : Probe) {d d' : Tm [] Bit} {e e' : Piece}
    (hn : ¬ Same₂ d d' e e') (hp : ∀ r, r ≠ p → r ≠ q → r.Passed d d' e e') : S p = true ∨ S q = true := by
  by_cases h₁ : S p = true
  · exact .inl h₁
  by_cases h₂ : S q = true
  · exact .inr h₂
  exact (hn (h _ _ _ _ fun r hr => hp r (fun e => h₁ (e ▸ hr)) fun e => h₂ (e ▸ hr))).elim

/-- **Which sets decide**: exactly those that have all of one of the three. -/
theorem which (S : Probe → Bool) : Decides S ↔ Has S first ∨ Has S shared ∨ Has S without_x := by
  constructor
  · intro h
    have yx := one_of h .yx .yx (d := toss) (d' := toss) (fun hs => rerun_and_two.2.2.2 hs) fun
      | .x, _, _ => .refl _ | .y, _, _ => rerun_and_two.2.1 | .xy, _, _ => rerun_and_two.2.2.1
      | .yx, h, _ => (h rfl).elim | .rerun, _, _ => rerun_and_two.1
    have x_y := one_of h .x .y (fun hs => two_tosses.2.2 (hs.1 _)) fun
      | .x, h, _ => (h rfl).elim | .y, _, h => (h rfl).elim | .xy, _, _ => two_tosses.1.2.2
      | .yx, _, _ => two_tosses.1.2.1 | .rerun, _, _ => two_tosses.1.1
    have x_xy := one_of h .x .xy (fun hs => which_bit.2.2 (hs.1 _)) fun
      | .x, h, _ => (h rfl).elim | .y, _, _ => which_bit.1.1 | .xy, _, h => (h rfl).elim
      | .yx, _, _ => which_bit.1.2.1 | .rerun, _, _ => which_bit.1.2.2
    have x_rerun := one_of h .x .rerun (fun hs => x_needed_by_runs (hs.2 _)) fun
      | .x, h, _ => (h rfl).elim | .y, _, _ => needs_x.2.1 | .xy, _, _ => needs_x.2.2.1
      | .yx, _, _ => needs_x.2.2.2 | .rerun, _, h => (h rfl).elim
    have rerun_y := one_of h .rerun .y (d := toss) (d' := toss) (fun hs => needs_y.1 (hs.1 _)) fun
      | .x, _, _ => .refl _ | .y, _, h => (h rfl).elim | .xy, _, _ => needs_y.2.1
      | .yx, _, _ => needs_y.2.2 | .rerun, h, _ => (h rfl).elim
    have rerun_xy := one_of h .rerun .xy (d := constant) (d' := constant) (fun hs => needs_xy.2.1 (hs.1 _)) fun
      | .x, _, _ => .refl _ | .y, _, _ => needs_xy.1 | .xy, _, h => (h rfl).elim
      | .yx, _, _ => needs_xy.2.2 | .rerun, h, _ => (h rfl).elim
    have yx := yx.elim id id
    by_cases hx : S .x = true
    · by_cases hr : S .rerun = true
      · exact .inl fun | .x, _ => hx | .yx, _ => yx | .rerun, _ => hr
      · exact .inr (.inl fun
          | .x, _ => hx | .y, _ => rerun_y.resolve_left hr | .xy, _ => rerun_xy.resolve_left hr | .yx, _ => yx)
    · exact .inr (.inr fun
        | .y, _ => x_y.resolve_left hx | .xy, _ => x_xy.resolve_left hx | .yx, _ => yx
        | .rerun, _ => x_rerun.resolve_left hx)
  · rintro (h | h | h) d d' e e' hs
    · exact first_decides _ _ _ _ fun p hp => hs p (h p hp)
    · exact shared_decides _ _ _ _ fun p hp => hs p (h p hp)
    · exact without_x_decides _ _ _ _ fun p hp => hs p (h p hp)

/-! ## Minimal for inclusion, and fewest -/

/-- The five tests in a list. -/
def Probe.all : List Probe := [.x, .y, .xy, .yx, .rerun]
theorem Probe.mem_all (p : Probe) : p ∈ Probe.all := by cases p <;> decide
instance (S T : Probe → Bool) : Decidable (Has S T) :=
  decidable_of_iff (∀ p ∈ Probe.all, T p = true → S p = true) ⟨fun h p => h p p.mem_all, fun h p _ => h p⟩

/-- How many tests a set has. -/
def size (S : Probe → Bool) : Nat := (Probe.all.filter S).length

/-- `S` decides, and no set that has only tests of `S`, but not all of them, does. -/
def Minimal (S : Probe → Bool) : Prop := Decides S ∧ ∀ T, Has S T → Decides T → Has T S

/-- **Minimal for inclusion are the three sets, and no others.** -/
theorem three_least (S : Probe → Bool) : Minimal S ↔ S = first ∨ S = shared ∨ S = without_x := by
  have eq : ∀ {S T : Probe → Bool}, Has S T → Has T S → S = T := fun {S T} h h' => funext fun p =>
    Bool.eq_iff_iff.mpr ⟨h' p, h p⟩
  constructor
  · rintro ⟨hd, hm⟩
    rcases (which S).mp hd with h | h | h
    · exact .inl (eq h (hm _ h first_decides))
    · exact .inr (.inl (eq h (hm _ h shared_decides)))
    · exact .inr (.inr (eq h (hm _ h without_x_decides)))
  · have key : ∀ {S T : Probe → Bool}, Has S T → Decides T → (Has S first → Has first S) →
        (Has S shared → Has shared S) → (Has S without_x → Has without_x S) → Has T S := fun hST hT h₁ h₂ h₃ => by
      rcases (which _).mp hT with h | h | h
      · exact fun p hp => h p (h₁ (fun q hq => hST q (h q hq)) p hp)
      · exact fun p hp => h p (h₂ (fun q hq => hST q (h q hq)) p hp)
      · exact fun p hp => h p (h₃ (fun q hq => hST q (h q hq)) p hp)
    rintro (rfl | rfl | rfl)
    · exact ⟨first_decides, fun T hST hT => key hST hT (by decide) (by decide) (by decide)⟩
    · exact ⟨shared_decides, fun T hST hT => key hST hT (by decide) (by decide) (by decide)⟩
    · exact ⟨without_x_decides, fun T hST hT => key hST hT (by decide) (by decide) (by decide)⟩

/-- **Three tests are the fewest**, and only one set has three. The other two minimal sets have four. -/
theorem least_size : (∀ S, Decides S → 3 ≤ size S ∧ (size S = 3 → S = first)) ∧ size first = 3 ∧ size shared = 4 ∧
    size without_x = 4 := by
  refine ⟨fun S h => ?_, by decide, by decide, by decide⟩
  have h := (which S).mp h
  have e : S = fun | .x => S .x | .y => S .y | .xy => S .xy | .yx => S .yx | .rerun => S .rerun :=
    funext fun p => by cases p <;> rfl
  have all : ∀ a b c d f : Bool, let S : Probe → Bool := fun | .x => a | .y => b | .xy => c | .yx => d | .rerun => f
      Has S first ∨ Has S shared ∨ Has S without_x → 3 ≤ size S ∧ (size S = 3 → ∀ p ∈ Probe.all, S p = first p) := by
    decide
  have := all (S .x) (S .y) (S .xy) (S .yx) (S .rerun) (e ▸ h)
  rw [← e] at this
  exact ⟨this.1, fun hs => funext fun p => this.2 hs p p.mem_all⟩

/-! ## Several fields -/

/-- **The 226 orders of step REP46 for two environments** of five bits in any nesting, with the tests of the
environments alone. -/
theorem five_fields {c : Ty} (h : (Leaf.all c).length ≤ 5) {d d' : Tm [] c} {e e' : Tm [.shared c] Bit} :
    ((∀ t ∈ tests c, Agree (.letS d t.2) (.letS d' t.2)) ∧ ∀ o ∈ FieldsEnv.family REP46Five.candidate c,
      Agree (.letS d (.letS e (asks o).2)) (.letS d' (.letS e' (asks o).2))) ↔ SameEnv d d' ∧ Same₂ d d' e e' :=
  meets_envs (REP46Five.candidate_meets h)

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.Uses.three_tests' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_tests
/-- info: 'Cleap.Trace.Obs.Uses.meets_envs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms meets_envs
/-- info: 'Cleap.Trace.Obs.Reruns.four_tests' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reruns.four_tests
/-- info: 'Cleap.Tests.REP60Which.which' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms which
/-- info: 'Cleap.Tests.REP60Which.three_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_least
/-- info: 'Cleap.Tests.REP60Which.least_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least_size
/-- info: 'Cleap.Tests.REP60Which.two_tosses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_tosses
/-- info: 'Cleap.Tests.REP60Which.five_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms five_fields

end Cleap.Tests.REP60Which
