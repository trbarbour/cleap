import Cleap.Bridge.REP102Last
import Cleap.Tests.REP86Last

/-!
# Cleap.Tests.REP102One: a known environment needs one last order at most (step REP102)

doc/TASK-LEAN-AFTER-976.md, "REP102"; results in doc/reports/REPORT-REP102.md. The environment is known. The order `lastOf a` asks
for all other fields, the result, and `a`.

* **`never_both`**: there is no environment, with two pairs of pieces, such that one pair is told apart by the last order of `a`
  only, and the other one by that of `b` only. The states that the fields share don't matter.
* `one_left`: in each environment one field `k` can be named, so that the last orders of the three others can go.
* **`fifty_four`**: so each known environment needs 54 orders at most, instead of 57. `alone` of step REP86 has an environment
  that needs its one last order.
* `turned`: which of the two can go depends on the environment. Here the value of the first field is seen sooner if the second
  field is read first.
* **`apart_other`**: the control of step REP86. There the last order of the field `0` is needed. That of the field `1` isn't.
-/

namespace Cleap.Tests.REP102One

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins
open Cleap.Trace.Obs.Coins.LastTwo Cleap.Trace.Obs.Coins.LastOne
open Cleap.Tests.REP38Four Cleap.Tests.REP47Groups Cleap.Tests.REP58Join Cleap.Tests.REP86Last

attribute [-instance] Fin.instLinearOrderPackage

variable {c : Ty}

section Known

variable {f : Leaf c → Field} {e e' : Piece (Leaf c)}

/-- The two pieces agree in this order. -/
abbrev AgreeIn (f : Leaf c → Field) (e e' : Piece (Leaf c)) (o : Order c) : Prop := SameOn (env f) e.tm e'.tm (order o.1 o.2)

/-- What counts is which fields come before the result. -/
theorem moved {g g' t : List (Leaf c)} (hg : ∀ l, l ∈ g ↔ l ∈ g') (h : AgreeIn f e e' (g, t)) : obs f e g' t = obs f e' g' t :=
  (same_iff ..).mp (before (fun l hl => (hg l).mp hl) (fun l hl => (hg l).mpr hl) h)

theorem mem_last_iff {a b l : Leaf c} (hab : a ≠ b) : l ∈ (lastOf a).1 ↔ l ∈ others a b ++ [b] := by
  constructor
  · intro h
    have ha : l ≠ a := by
      have := (List.mem_filter.mp h).2
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this
    exact List.mem_append.mpr (if hb : l = b then .inr (List.mem_singleton.mpr hb) else .inl (mem_others ha hb))
  · intro h
    refine mem_last ?_
    rcases List.mem_append.mp h with h | h
    · have := (List.mem_filter.mp h).2
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this.1
    · exact fun h' => hab (h'.symm.trans (List.mem_singleton.mp h))

theorem others_comm (a b : Leaf c) : others a b = others b a :=
  List.filter_congr fun _ _ => Bool.and_comm _ _

/-- The orders that ask for nothing after the result, for all fields and for all but one. -/
structure Base (f : Leaf c → Field) (e e' : Piece (Leaf c)) : Prop where
  all : AgreeIn f e e' (Leaf.all c, [])
  butOne : ∀ a, AgreeIn f e e' ((lastOf a).1, [])

theorem Base.others (h : Base f e e') {a b : Leaf c} (hab : a ≠ b) (hb : AgreeIn f e e' (others a b, [a, b])) :
    Others f (others a b) a b e e' where
  both := (same_iff ..).mp hb
  first := moved (fun l => by rw [others_comm]; exact mem_last_iff (Ne.symm hab)) (h.butOne b)
  second := moved (fun _ => mem_last_iff hab) (h.butOne a)
  all := moved (fun l => ⟨fun _ => List.mem_append.mpr (if hb : l = b then .inr (List.mem_singleton.mpr hb) else .inl
    (by rw [others_comm]; exact (mem_last_iff (Ne.symm hab)).mp (mem_last hb))), fun _ => l.mem_all⟩) h.all
  all' := moved (fun l => ⟨fun _ => List.mem_append.mpr (if ha : l = a then .inr (List.mem_singleton.mpr ha) else .inl
    ((mem_last_iff hab).mp (mem_last ha))), fun _ => l.mem_all⟩) h.all

/-- **One of the two last orders can go.** The pieces must agree in one order that asks for both fields after the result. -/
theorem one_of_two (f : Leaf c → Field) {a b : Leaf c} (hab : a ≠ b) :
    (∀ e e', Base f e e' → AgreeIn f e e' (others a b, [a, b]) → AgreeIn f e e' (lastOf b) → AgreeIn f e e' (lastOf a)) ∨
      ∀ e e', Base f e e' → AgreeIn f e e' (others a b, [a, b]) → AgreeIn f e e' (lastOf a) → AgreeIn f e e' (lastOf b) := by
  have toA : ∀ {e e' : Piece (Leaf c)}, AgreeIn f e e' (lastOf a) ↔
      obs f e (others a b ++ [b]) [a] = obs f e' (others a b ++ [b]) [a] :=
    ⟨moved fun _ => mem_last_iff hab, fun h => before (fun _ => (mem_last_iff hab).mpr) (fun _ => (mem_last_iff hab).mp)
        ((same_iff ..).mpr h)⟩
  have hb : ∀ l, l ∈ (lastOf b).1 ↔ l ∈ others a b ++ [a] := fun l => by rw [others_comm]; exact mem_last_iff (Ne.symm hab)
  have toB : ∀ {e e' : Piece (Leaf c)}, AgreeIn f e e' (lastOf b) ↔
      obs f e (others a b ++ [a]) [b] = obs f e' (others a b ++ [a]) [b] :=
    ⟨moved hb, fun h => before (fun l => (hb l).mpr) (fun l => (hb l).mp) ((same_iff ..).mpr h)⟩
  rcases one_goes f hab fun i ha hb => mem_others ha hb with h | h
  · exact .inl fun e e' hB hj hl => toA.mpr (h e e' (hB.others hab hj) (toB.mp hl))
  · exact .inr fun e e' hB hj hl => toB.mpr (h e e' (hB.others hab hj) (toA.mp hl))

/-- **All last orders but one can go**, if for any two fields one of the orders is there that ask for both after the result. -/
theorem one_left (f : Leaf c → Field) {P : Piece (Leaf c) → Piece (Leaf c) → Prop} (hP : ∀ e e', P e e' → Base f e e')
    (hj : ∀ a b, a ≠ b → (∀ e e', P e e' → AgreeIn f e e' (others a b, [a, b])) ∨ ∀ e e', P e e' →
        AgreeIn f e e' (others a b, [b, a])) :
    ∀ (a : Leaf c) (D : List (Leaf c)), ∃ k ∈ a :: D, ∀ e e', P e e' → AgreeIn f e e' (lastOf k) →
      ∀ x ∈ a :: D, AgreeIn f e e' (lastOf x)
  | a, [] => ⟨a, List.mem_cons_self, fun _ _ _ hl _ hx => List.mem_singleton.mp hx ▸ hl⟩
  | a, b :: D => by
    obtain ⟨k, hk, hD⟩ := one_left f hP hj b D
    have keep : (∀ e e', P e e' → AgreeIn f e e' (lastOf k) → AgreeIn f e e' (lastOf a)) →
        ∃ k ∈ a :: b :: D, ∀ e e', P e e' → AgreeIn f e e' (lastOf k) → ∀ x ∈ a :: b :: D, AgreeIn f e e' (lastOf x) := fun h =>
      ⟨k, List.mem_cons_of_mem _ hk, fun e e' hp hl x hx => (List.mem_cons.mp hx).elim (· ▸ h e e' hp hl) (hD e e' hp hl x)⟩
    have move : (∀ e e', P e e' → AgreeIn f e e' (lastOf a) → AgreeIn f e e' (lastOf k)) →
        ∃ k ∈ a :: b :: D, ∀ e e', P e e' → AgreeIn f e e' (lastOf k) → ∀ x ∈ a :: b :: D, AgreeIn f e e' (lastOf x) := fun h =>
      ⟨a, List.mem_cons_self, fun e e' hp hl x hx => (List.mem_cons.mp hx).elim (· ▸ hl) (hD e e' hp (h e e' hp hl) x)⟩
    by_cases hak : a = k
    · exact keep fun _ _ _ hl => hak ▸ hl
    · rcases hj a k hak with hj | hj
      · rcases one_of_two f hak with h | h
        · exact keep fun e e' hp hl => h e e' (hP e e' hp) (hj e e' hp) hl
        · exact move fun e e' hp hl => h e e' (hP e e' hp) (hj e e' hp) hl
      · have hj : ∀ e e', P e e' → AgreeIn f e e' (others k a, [k, a]) := fun e e' hp => others_comm a k ▸ hj e e' hp
        rcases one_of_two f (Ne.symm hak) with h | h
        · exact move fun e e' hp hl => h e e' (hP e e' hp) (hj e e' hp) hl
        · exact keep fun e e' hp hl => h e e' (hP e e' hp) (hj e e' hp) hl

/-! ## Four fields -/

theorem none_needed (g : List (Leaf c)) (hg : g ∈ parts (Leaf.all c)) : (⟨g, [], none⟩ : Req c) ∈ requirements c :=
  List.mem_flatMap.mpr ⟨g, hg, List.mem_cons_self⟩

theorem all_parts {α : Type} (xs : List α) : xs ∈ parts xs := by
  have := filter_parts (fun _ => true) xs
  rwa [List.filter_eq_self.mpr fun _ _ => rfl] at this

/-- **No environment needs the last orders of two fields**, for two pairs of pieces, each of which agrees in every other order. -/
theorem never_both (h : Four c) (f : Leaf c → Field) {a b : Leaf c} (hab : a ≠ b) {d d' : Piece (Leaf c)}
    (he : ∀ o ∈ full c, o ≠ lastOf a → AgreeIn f e e' o) (ha : ¬ AgreeIn f e e' (lastOf a))
    (hd : ∀ o ∈ full c, o ≠ lastOf b → AgreeIn f d d' o) (hb : ¬ AgreeIn f d d' (lastOf b)) : False := by
  have asks : ∀ g ∈ parts (Leaf.all c), (g, []) ∈ full c := fun g hg => (REP47Groups.counts h).2.2.1 _ (all_good h _
      (none_needed g hg)).2.2.1
  have base : ∀ {x : Leaf c} {e e' : Piece (Leaf c)}, (∀ o ∈ full c, o ≠ lastOf x → AgreeIn f e e' o) → Base f e e' := fun hx =>
    ⟨hx _ (asks _ (all_parts _)) (fun h => nomatch congrArg Prod.snd h),
      fun y => hx _ (asks _ (filter_parts _ _)) fun h => nomatch congrArg Prod.snd h⟩
  have joint : ∀ {x : Leaf c} {e e' : Piece (Leaf c)}, (∀ o ∈ full c, o ≠ lastOf x → AgreeIn f e e' o) →
      AgreeIn f e e' (others a b, [a, b]) := fun hx =>
    hx _ (pair_facts h a a.mem_all b b.mem_all hab).1 fun h => nomatch congrArg (fun o => List.length (Prod.snd o)) h
  have last : ∀ x : Leaf c, lastOf x ∈ full c := fun x => (REP47Groups.counts h).2.2.1 _ (all_good h _
      (last_needed h x x.mem_all)).2.2.1
  rcases one_of_two f hab with hh | hh
  · exact ha (hh _ _ (base he) (joint he) (he _ (last b) fun h => hab (last_inj h).symm))
  · exact hb (hh _ _ (base hd) (joint hd) (hd _ (last a) fun h => hab (last_inj h)))

/-- **54 orders decide in each known environment.** They are the 57 without three of the four last orders. -/
theorem fifty_four (h : Four c) (f : Leaf c → Field) : ∃ F : List (Order c), F.length ≤ 54 ∧ ∀ e e' : Piece (Leaf c),
    (∀ o ∈ F, AgreeIn f e e' o) → ∀ {t : Ty} (cl : Tm [.shared .bit, .shared c] t),
      Agree (.letS (env f) (.letS e.tm cl)) (.letS (env f) (.letS e'.tm cl)) := by
  obtain ⟨F, hl, hF, hd⟩ := (minimum h).1
  let P : Piece (Leaf c) → Piece (Leaf c) → Prop := fun e e' => ∀ o ∈ minus F ((Leaf.all c).map lastOf), AgreeIn f e e' o
  have stays : ∀ {g t : List (Leaf c)}, t.length ≠ 1 → (g, t) ∈ F → (g, t) ∈ minus F ((Leaf.all c).map lastOf) := fun ht hF =>
    mem_minus.mpr ⟨hF, fun h => by
      obtain ⟨x, _, h⟩ := List.mem_map.mp h
      exact ht (congrArg (fun o => List.length (Prod.snd o)) h).symm⟩
  have hP : ∀ e e', P e e' → Base f e e' := fun e e' hp =>
    ⟨hp _ (stays Nat.zero_ne_one (always h hF hd (none_needed _ (all_parts _)))),
      fun y => hp _ (stays Nat.zero_ne_one (always h hF hd (none_needed _ (filter_parts _ _))))⟩
  have hj : ∀ a b, a ≠ b → (∀ e e', P e e' → AgreeIn f e e' (others a b, [a, b])) ∨
      ∀ e e', P e e' → AgreeIn f e e' (others a b, [b, a]) := fun a b hab =>
    (pair_in h hF hd (Nat.le_of_eq hl) hab).imp (fun hF _ _ hp => hp _ (stays (Nat.succ_ne_self 1) hF))
      fun hF _ _ hp => hp _ (stays (Nat.succ_ne_self 1) hF)
  obtain ⟨a, D, hall⟩ : ∃ a D, Leaf.all c = a :: D := by
    cases hc : Leaf.all c with
    | nil => exact nomatch (hc ▸ h : ([] : List (Leaf c)).length = 4)
    | cons a D => exact ⟨a, D, rfl⟩
  obtain ⟨k, _, hk⟩ := one_left f hP hj a D
  let gone : List (Leaf c) := (Leaf.all c).filter fun l => !decide (l = k)
  refine ⟨minus F (gone.map lastOf), ?_, fun e e' he _ cl => hd (env f) e.tm e'.tm (fun o ho => ?_) cl⟩
  · have hn : (Leaf.all c).Nodup := (before_facts h _ (all_parts _)).1
    have hg : gone.Nodup := hn.filter _
    have h₃ : 4 ≤ gone.length + 1 := h ▸ length_le_of_nodup (xs := k :: gone) hn fun l hl =>
      if e : l = k then List.mem_cons.mpr (.inl e) else List.mem_cons_of_mem _ (List.mem_filter.mpr
        ⟨hl, Bool.not_eq_true' _ ▸ decide_eq_false e⟩)
    have := minus_length (D := gone.map lastOf) (F := F) (List.pairwise_map.mpr (hg.imp fun h e => h (last_inj e))) fun o ho => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ho
      exact always h hF hd (last_needed h x x.mem_all)
    rw [List.length_map, hl] at this
    omega
  · have hp : P e e' := fun o ho => he o (mem_minus.mpr ⟨(mem_minus.mp ho).1, fun h' => (mem_minus.mp ho).2 (by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h'
      exact List.mem_map_of_mem x.mem_all)⟩)
    have hlast : AgreeIn f e e' (lastOf k) := he _ (mem_minus.mpr ⟨always h hF hd (last_needed h k k.mem_all), fun h' => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp h'
      have := (List.mem_filter.mp hx).2
      rw [last_inj e, decide_eq_true rfl] at this
      cases this⟩)
    by_cases hm : o ∈ (Leaf.all c).map lastOf
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact hk e e' hp hlast x (hall ▸ hx)
    · exact hp o (mem_minus.mpr ⟨ho, hm⟩)

end Known

/-! ## Which of the two -/

/-- The third field shows the coin `3`. If it is `false`, the first field tosses the coins `0`, `1` and `2` and shows whether the
first and the last of them differ, and the second field waits for the coin `2`. Otherwise the first field waits for the coin `0`,
and the second one shows the coin `1`. -/
def turnedFields : Fin 4 → Field :=
  four (.see 3 (.see 0 (also 1 (shows 2)) (also 1 (.see 2 (.out true) (.out false)))) (.wait 0)) (.see 3 (.wait 2)
      (shows 1)) (shows 3)
    (.out true)

/-- **Here the last order of the second field can go**, and each of the two shows both values after the other one in some state.
It takes three coins until the value of the first field is fixed. If the second field is read first, two more are enough on
average. (In units of `1/16`, for trees of height four at most.) -/
theorem turned :
    let S₀ := St.none.set 3 false
    let S₁ := St.none.set 3 true
    let A := (turnedFields 0).read
    let B := (turnedFields 1).read
    OpenA A B S₀ ∧ OpenB A B S₁ ∧ height (A S₀) ≤ 4 ∧ height (view A B S₀ (false, .leaf (.leaf false))) ≤ 4 ∧
      direct A S₀ 4 = 48 ∧ after A B S₀ 4 = 32 := by decide +kernel

/-! ## The control of step REP86 -/

namespace Wide

open Cleap.Tests.REP86Last.Wide (fields tossFirst askFirst)

/-- What is known of the coins, in the copy of the model with any number of them. -/
abbrev Seen : Type := Cleap.Tests.REP86Last.Wide.St

/-- What the first two fields do in the two states: the coin `0` is known, and all others are open. -/
abbrev A : Seen → Coins.Tree (Bool × Seen) := (fields 0).read
abbrev B : Seen → Coins.Tree (Bool × Seen) := (fields 1).read
def S₀ : Seen := (1, 0)
def S₁ : Seen := (1, 1)

/-- The first field shows both values after the second one in the first state, and the second one after the first one in the
second state. In the first state it takes four coins until the value of the first field is fixed, and three if the second field
is read first. (In units of `1/32`, for trees of height five at most.) -/
theorem apart_facts : ¬ Const Prod.fst (A S₀) ∧ OpenA A B S₀ ∧ ¬ Const Prod.fst (B S₁) ∧ OpenB A B S₁ ∧
    (height (A S₀) ≤ 5 ∧ height (view A B S₀ (false, .leaf (.leaf false))) ≤ 5) ∧ direct A S₀ 5 = 128 ∧ after A B S₀ 5 = 96 := by
  decide +kernel

/-- **The last order of the field `0` is needed there (`apart`), and that of the field `1` isn't**: two forms that agree if both
fields are asked for after the result, in both states, and in the last order of the field `0`, agree in that of the field `1`. -/
theorem apart_other {n n' : Coins.Tree (Bool × Coins.Tree (Coins.Tree Bool))} (h₀ : n.bind (view A B S₀) = n'.bind (view A B S₀))
    (h₁ : n.bind (view A B S₁) = n'.bind (view A B S₁)) (h : oneA n = oneA n') : oneB n = oneB n' := by
  obtain ⟨a, oa, b, ob, ⟨ha, hb⟩, hd, haf⟩ := apart_facts
  exact second_goes a oa (lt_from hb ha (show after A B S₀ 5 < direct A S₀ 5 by rw [haf, hd]; decide)) b ob h₀ h₁ h

/-- The two pieces of step REP86 as forms: they agree in both states, and differ in the last order of the field `0`. -/
def tossForm : Coins.Tree (Bool × Coins.Tree (Coins.Tree Bool)) :=
  .node (.leaf (false, .leaf (.leaf true))) (.leaf (false, .leaf (.leaf true)))
def askForm : Coins.Tree (Bool × Coins.Tree (Coins.Tree Bool)) :=
  .leaf (true, .node (.leaf (.leaf true)) (.leaf (.leaf true)))

theorem apart_forms : two 0 1 tossFirst = tossForm ∧ two 0 1 askFirst = askForm ∧
    tossForm.bind (view A B S₀) = askForm.bind (view A B S₀) ∧
    tossForm.bind (view A B S₁) = askForm.bind (view A B S₁) ∧ oneA tossForm ≠ oneA askForm ∧
      oneB tossForm = oneB askForm := by decide +kernel

end Wide

end Cleap.Tests.REP102One

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.Coins.LastOne.Ev.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.Ev.of
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.Ev.and' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.Ev.and
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.Ev.imp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.Ev.imp
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.Ev.succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.Ev.succ
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.Ev.elim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.Ev.elim
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.not_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.not_some
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.pick' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.pick
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.cost_leaf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.cost_leaf
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.cost_double' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.cost_double
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.doubles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.doubles
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.lt_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.lt_from
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.le_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.le_from
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.compare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.compare
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.gap_node' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.gap_node
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.gap_doubles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.gap_doubles
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.Const.right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.Const.right
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.gap_const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.gap_const
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.gap_keeps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.gap_keeps
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.Alike.const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.Alike.const
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.gap_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.gap_step
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.gap_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.gap_mono
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.gap_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.gap_strict
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.gap_late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.gap_late
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.keeps₁' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.keeps₁
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.show₁_leaf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.show₁_leaf
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.show₁_val' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.show₁_val
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.show₁_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.show₁_const
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.show₁_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.show₁_ge
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.show₁_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.show₁_gt
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.markA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.markA
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.keepsA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.keepsA
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.alike_late' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.alike_late
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.view_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.view_first
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.view_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.view_leaf
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.view_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.view_ge
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.view_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.view_gt
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.view_open' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.view_open
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.later_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.later_inj
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.first_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.first_inj
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.all_late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.all_late
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.node_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.node_later
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.first_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.first_goes
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.all_open' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.all_open
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.all_soon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.all_soon
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.keepsB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.keepsB
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.second_at_once' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.second_at_once
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.second_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.second_goes
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.size_node' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.size_node
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.size_doubles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.size_doubles
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.size_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.size_bind
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.size_results' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.size_results
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.size_most' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.size_most
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.closed_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.closed_goes
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.read_value' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.read_value
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.open_before' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.open_before
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.way_known' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.way_known
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.later_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.later_none
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.later_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.later_closed
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.closed_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.closed_last
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.some_or_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.some_or_all
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.before_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.before_append
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.one_of_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.one_of_last
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.some_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.some_append
/-- info: 'Cleap.Trace.Obs.Coins.LastOne.one_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastOne.one_goes
/-- info: 'Cleap.Tests.REP102One.moved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.moved
/-- info: 'Cleap.Tests.REP102One.mem_last_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.mem_last_iff
/-- info: 'Cleap.Tests.REP102One.others_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.others_comm
/-- info: 'Cleap.Tests.REP102One.Base.others' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.Base.others
/-- info: 'Cleap.Tests.REP102One.one_of_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.one_of_two
/-- info: 'Cleap.Tests.REP102One.one_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.one_left
/-- info: 'Cleap.Tests.REP102One.none_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.none_needed
/-- info: 'Cleap.Tests.REP102One.all_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.all_parts
/-- info: 'Cleap.Tests.REP102One.never_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.never_both
/-- info: 'Cleap.Tests.REP102One.fifty_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.fifty_four
/-- info: 'Cleap.Tests.REP102One.turned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.turned
/-- info: 'Cleap.Tests.REP102One.Wide.apart_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.Wide.apart_facts
/-- info: 'Cleap.Tests.REP102One.Wide.apart_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.Wide.apart_other
/-- info: 'Cleap.Tests.REP102One.Wide.apart_forms' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP102One.Wide.apart_forms
