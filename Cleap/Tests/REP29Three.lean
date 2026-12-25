import Cleap.Tests.REP29Deep

/-!
# Cleap.Tests.REP29Three: three shared fields and one result (step REP29)

doc/TASK-LEAN-AFTER-588.md; results in doc/reports/REPORT-REP29.md. Of the 26 orders that decide every client
(`fields_iff`, `Cleap/Bridge/REP29Fields.lean`):

* **`needed`**: 23 can't be left out. For each there are two pieces that this order alone tells apart.
* The other three are the result and then one field (`open_orders`). The report has an argument on paper that they
  follow from the rest.
* `one_field_fails`: at most one field after the result isn't enough, with the pieces of step REP27.
* A piece that first asks for a field while it is computed, and one that asks for none.
-/

namespace Cleap.Tests.REP29Three

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP27Env (toss Fields threeEnv fieldFirst coinFirst)

/-! ## All three fields before the result -/

/-- Once all three are known, `false` against `true`. -/
def deepOne : Piece := first Roles.f₁ (first Roles.f₂ (first Roles.f₃ no (.lit true)) (last Roles.f₃ no (.lit true)))
  (last Roles.f₂ (first Roles.f₃ no (.lit true)) (last Roles.f₃ no (.lit true)))
def deepTwo : Piece := last Roles.f₁ (first Roles.f₂ (first Roles.f₃ no (.lit true)) (last Roles.f₃ no (.lit true)))
  (last Roles.f₂ (first Roles.f₃ no (.lit true)) (last Roles.f₃ no (.lit true)))

theorem only_abc_y : OnlyBy ([x₁, x₂, x₃], []) coins deepOne deepTwo := onlyBy_sound (by decide +kernel)

/-! ## What can't be left out -/

/-- **None of these 23 can be left out**: for each, two pieces that agree on all the other 25 orders and differ on
this one. -/
theorem needed : ∀ o ∈ needed_orders, ∃ d e e', OnlyBy o d e e' := by
  simp only [needed_orders, List.forall_mem_cons]
  exact ⟨⟨_, _, _, only_y⟩, ⟨_, _, _, only_y_ab⟩, ⟨_, _, _, only_y_ac⟩, ⟨_, _, _, only_y_ba⟩, ⟨_, _, _, only_y_bc⟩,
    ⟨_, _, _, only_y_ca⟩, ⟨_, _, _, only_y_cb⟩, ⟨_, _, _, only_a_y⟩, ⟨_, _, _, only_b_y⟩, ⟨_, _, _, only_c_y⟩,
    ⟨_, _, _, only_a_y_b⟩, ⟨_, _, _, only_a_y_c⟩, ⟨_, _, _, only_b_y_a⟩, ⟨_, _, _, only_b_y_c⟩, ⟨_, _, _, only_c_y_a⟩,
    ⟨_, _, _, only_c_y_b⟩, ⟨_, _, _, only_ab_y⟩, ⟨_, _, _, only_ac_y⟩, ⟨_, _, _, only_bc_y⟩, ⟨_, _, _, only_ab_y_c⟩,
    ⟨_, _, _, only_ac_y_b⟩, ⟨_, _, _, only_bc_y_a⟩, ⟨_, _, _, only_abc_y⟩, fun _ h => (List.not_mem_nil h).elim⟩

/-- **So any part of the 26 that decides every client has these 23.** -/
theorem any_family {F : List Order} (hF : ∀ o ∈ F, o ∈ orders Fields)
    (h : ∀ (d : Tm [] Fields) (e e' : Piece), (∀ o ∈ F, SameOn d e e' (order o.1 o.2)) →
      ∀ o ∈ orders Fields, SameOn d e e' (order o.1 o.2)) : ∀ o ∈ needed_orders, o ∈ F := fun o ho => by
  obtain ⟨d, e, e', hd⟩ := needed o ho
  have ho' := (two_lists o).mpr (List.mem_append_left _ ho)
  refine Decidable.byContradiction fun hn => ?_
  exact (hd o ho').mp (h d e e' (fun q hq => (hd q (hF q hq)).mpr fun hqo => hn (hqo ▸ hq)) o ho') rfl

/-! ## One field after the result isn't enough -/

/-- **The pieces of step REP27** (`three_fields`) agree in every order with at most one field after the result. They
differ in the result and then two fields, the second and the third, in either order. -/
theorem one_field_fails : (∀ o ∈ orders Fields, o.2.length ≤ 1 →
      SameOn threeEnv fieldFirst coinFirst (order o.1 o.2)) ∧
    ¬ SameOn threeEnv fieldFirst coinFirst (order [] [x₂, x₃]) := by
  have h : (orders Fields).all (fun o => !decide (o.2.length ≤ 1) ||
    sameWhole threeEnv fieldFirst coinFirst o.1 o.2) = true := by decide +kernel
  refine ⟨fun o ho hl => sameWhole_iff.mp ?_, fun hs => ?_⟩
  · have := List.all_eq_true.mp h o ho
    rw [decide_eq_true hl] at this
    exact this
  · have := sameWhole_iff.mpr hs
    revert this
    decide +kernel

/-! ## The tests in use -/

/-- A piece that enters the environment while it is computed: `x₁`, and then `x₂` if `x₁` is true. -/
def enters : Piece := .ite Roles.f₁ no Roles.f₂
/-- The same, but `x₁` is asked for again at the end. -/
def entersAgain : Piece := .ite Roles.f₁ no (.ite Roles.f₂ (thenDo Roles.f₁ no) (thenDo Roles.f₁ (.lit true)))
/-- A piece that ignores the environment, and one that asks for a field without need. -/
def ignores : Piece := toss
def asksOnce : Piece := .ite toss (thenDo Roles.f₃ no) (.lit true)

/-- Three plain coins. -/
def plain : Tm [] Fields := .pair toss (.pair toss toss)

/-- **A field that is asked for again costs nothing**: for every client these two pieces are the same. -/
theorem again_same {b : Ty} (t : Tm [.shared .bit, .shared Fields] b) :
    Agree (.letS plain (.letS enters t)) (.letS plain (.letS entersAgain t)) :=
  everywhere_iff.mp (by decide +kernel) t

/-- **A field that isn't needed shows**: the two have the same values, and the second makes a choice more. -/
theorem once_differs : ¬ ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b),
    Agree (.letS plain (.letS ignores t)) (.letS plain (.letS asksOnce t)) := fun h => by
  have := everywhere_iff.mpr h
  revert this
  decide +kernel

/-- Unless the environment makes no choice for that field. -/
example {b : Ty} (t : Tm [.shared .bit, .shared Fields] b) :
    Agree (.letS (.pair toss (.pair toss (.lit true))) (.letS ignores t))
      (.letS (.pair toss (.pair toss (.lit true))) (.letS asksOnce t)) := everywhere_iff.mp (by decide +kernel) t

/-- info: 'Cleap.Trace.Obs.FieldsEnv.fields_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fields_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.everywhere_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms everywhere_iff
/-- info: 'Cleap.Tests.REP29Three.needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms needed
/-- info: 'Cleap.Tests.REP29Three.any_family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms any_family
/-- info: 'Cleap.Tests.REP29Three.one_field_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_field_fails

end Cleap.Tests.REP29Three
