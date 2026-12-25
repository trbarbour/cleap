import Cleap.Bridge.REP32Fields
import Cleap.Tests.REP29Three

/-!
# Cleap.Tests.REP32Three: 23 orders for three shared fields (step REP32)

doc/TASK-LEAN-AFTER-625.md; results in doc/reports/REPORT-REP32.md.

* **`three_iff`**: the 23 orders of step REP29 that can't be left out decide every client. So the three open ones follow.
* **`least`**: a part of the 26 orders decides every client exactly if it has these 23.
* `two_fields_need`: with two fields, the result and then one field can't be left out.
* The average in use: for one list of alternatives two orders of the same demands differ, and on average they don't. It
  is a fixed decision that the average allows for, not a fixed beginning of the list.
-/

namespace Cleap.Tests.REP32Three

open KicsLean
open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP27Env (toss Fields)
open Cleap.Tests.REP29Three

/-! ## Three fields -/

theorem fewer_three : ∀ o, o ∈ fewer Fields ↔ o ∈ needed_orders := by
  have h₁ : ∀ o ∈ fewer Fields, o ∈ needed_orders := by decide +kernel
  have h₂ : ∀ o ∈ needed_orders, o ∈ fewer Fields := by decide +kernel
  exact fun o => ⟨h₁ o, h₂ o⟩

/-- 23 for three fields, of 26. One and two fields keep all their orders, 3 and 8. -/
example : (fewer Fields).length = 23 ∧ fewer .bit = orders .bit ∧
    fewer (.pair .bit .bit) = orders (.pair .bit .bit) := by decide +kernel

/-- For four fields 92 remain of 108: those with one field after the result go, for none or one before it. -/
example : (orders (.pair (.pair .bit .bit) (.pair .bit .bit))).length = 108 ∧
    (fewer (.pair (.pair .bit .bit) (.pair .bit .bit))).length = 92 := by decide +kernel

/-- **23 orders decide every client** that shares the result of a piece beside three fields. -/
theorem three_iff {d : Tm [] Fields} {e e' : Piece} : (∀ o ∈ needed_orders, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  Iff.trans ⟨fun h o ho => h o ((fewer_three o).mp ho), fun h o ho => h o ((fewer_three o).mpr ho)⟩ fewer_iff

/-- **The three open orders of step REP29 follow from the other 23.** -/
theorem open_follow {d : Tm [] Fields} {e e' : Piece} (h : ∀ o ∈ needed_orders, SameOn d e e' (order o.1 o.2)) :
    ∀ o ∈ open_orders, SameOn d e e' (order o.1 o.2) := fun o ho =>
  fewer_orders (fun o ho => h o ((fewer_three o).mp ho)) o ((two_lists o).mpr (List.mem_append_right _ ho))

/-- **The least family**: some of the 26 orders decide every client exactly if the 23 are among them. -/
theorem least {F : List Order} (hF : ∀ o ∈ F, o ∈ orders Fields) :
    (∀ (d : Tm [] Fields) (e e' : Piece), (∀ o ∈ F, SameOn d e e' (order o.1 o.2)) →
      ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) ↔
    ∀ o ∈ needed_orders, o ∈ F :=
  ⟨fun h => any_family hF fun d e e' hd => fields_iff.mpr (h d e e' hd),
    fun h _ _ _ hd => three_iff.mp fun o ho => hd o (h o ho)⟩

/-! ## The control: two fields -/

abbrev Two : Ty := .pair .bit .bit
abbrev t₁ : Leaf Two := .fst .bit
abbrev t₂ : Leaf Two := .snd .bit
/-- Both fields wait for one coin, and `t₁` shows it. The pieces of `needs_y_fst` in step REP27. -/
def oneCoin : Tm [] Two := .letS toss (.pair p (waits p))
def fieldThenCoin : Tm [.shared Two] Bit := thenDo (.snd (.var .here)) (thenDo toss no)
def coinThenField : Tm [.shared Two] Bit := thenDo toss (thenDo (.snd (.var .here)) no)

/-- **With two fields the result and then one field is needed**: these pieces agree in the other seven orders. The
argument for three fields asks for a third one to compare with. -/
theorem two_fields_need : (∀ o ∈ orders Two, SameOn oneCoin fieldThenCoin coinThenField (order o.1 o.2) ↔
    o ≠ ([], [t₁])) ∧ ([], [t₁]) ∈ fewer Two := by
  have h : (orders Two).all (fun o =>
      sameWhole oneCoin fieldThenCoin coinThenField o.1 o.2 == !decide (o = ([], [t₁]))) = true := by decide +kernel
  refine ⟨fun o ho => ?_, by decide +kernel⟩
  have h := eq_of_beq (List.all_eq_true.mp h o ho)
  rw [← sameWhole_iff, h, Bool.not_eq_true', decide_eq_false_iff_not]

/-- The same pieces beside a third field that is always `true`. They differ in one open order, `(y, x₁)`, and so in
some of the 23: those that ask for `x₁` and one other field after the result, and `(x₃, y, x₁)`. -/
def withThird : Tm [] Fields := .letS toss (.pair p (.pair (waits p) (.lit true)))
def fieldThenCoin' : Piece := thenDo Roles.f₂ (thenDo toss no)
def coinThenField' : Piece := thenDo toss (thenDo Roles.f₂ no)

example : needed_orders.filter (fun o => !sameWhole withThird fieldThenCoin' coinThenField' o.1 o.2) =
      [([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂, x₁]), ([], [x₃, x₁]), ([x₃], [x₁])] ∧
    open_orders.filter (fun o => !sameWhole withThird fieldThenCoin' coinThenField' o.1 o.2) = [([], [x₁])] := by
  decide +kernel

/-! ## The average in use -/

/-- The first field makes one choice, and another if that gives `true`. -/
def uneven : Tm [] Fields := .pair (.ite toss (.lit true) (waits toss)) (.pair (.lit true) (.lit true))
/-- A toss, and then the first field. -/
def late : Piece := thenDo toss (thenDo Roles.f₁ no)

/-- The first field and then the result, or the other way round. -/
def fieldFirst (D : DecisionMap) (ks : List Bool) : Walk (List Bool) := demands [field x₁, res] (both uneven late) D ks
def resultFirst (D : DecisionMap) (ks : List Bool) : Walk (List Bool) := demands [res, field x₁] (both uneven late) D ks

/-- The alternatives that a run leaves. -/
def left {β : Type} : Walk β → Option Nat
  | .ok _ _ ks => some ks.length
  | _ => none
/-- The choice that a reading waits for. -/
def waitsFor {β : Type} : Walk β → Option ID
  | .need i => some i
  | _ => none
/-- The map in which the piece's own toss gave `k`: the first choice of the result, and the last one after the field. -/
def tossed (k : Bool) : DecisionMap := ((waitsFor (resultFirst [] [])).map fun i => (i, dec k)).toList

/-- For the list `true, false, false` the field takes both choices if it comes first, and one if it comes after the toss.
So the two orders cost 3 and 2. Summed over all eight lists both cost 20, which is 2.5 on average. -/
example : left (fieldFirst [] [true, false, false]) = some 0 ∧ left (resultFirst [] [true, false, false]) = some 1 ∧
    cost fieldFirst 3 [] = 20 ∧ cost resultFirst 3 [] = 20 := by decide +kernel

/-- **A fixed decision, not a fixed beginning.** Once the toss has given `true`, both orders cost 1.5 more on average. The
lists that begin with `true` don't say that of the order in which the field comes first: there `true` is the field's
first choice, and what follows costs 2. -/
example : (cost fieldFirst 2 (tossed true) = 6 ∧ cost resultFirst 2 (tossed true) = 6) ∧
    ([[true, true, true], [true, true, false], [true, false, true], [true, false, false]].map
        fun ks => (left (fieldFirst [] ks), left (resultFirst [] ks))) =
      [(some 0, some 0), (some 0, some 0), (some 0, some 1), (some 0, some 1)] := by decide +kernel

/-- **From every map** the two orders cost the same, by the theorem. -/
example {n : Nat} {D : DecisionMap} (hT : PairEnv.Two D) (h₁ : Within fieldFirst n D) (h₂ : Within resultFirst n D) :
    cost fieldFirst n D = cost resultFirst n D :=
  cost_again (g := [field x₁, res]) (t := [res, field x₁]) (both uneven late) (by decide) (by decide) hT h₁ h₂

/-- info: 'Cleap.Trace.Obs.FieldsEnv.cost_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cost_le
/-- info: 'Cleap.Trace.Obs.FieldsEnv.cost_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cost_again
/-- info: 'Cleap.Trace.Obs.FieldsEnv.parted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parted
/-- info: 'Cleap.Trace.Obs.FieldsEnv.fewer_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fewer_iff
/-- info: 'Cleap.Tests.REP32Three.three_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_iff
/-- info: 'Cleap.Tests.REP32Three.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least
/-- info: 'Cleap.Tests.REP32Three.two_fields_need' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_fields_need

end Cleap.Tests.REP32Three
