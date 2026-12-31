import Cleap.Bridge.M204Bound
import Cleap.Bridge.M213Replay

/-!
# Cleap.Bridge.M213Fact: the fact that the search takes from the bound of an unknown (step M213, an experiment)

doc/TASK-LEAN-AFTER-1570.md M213; doc/reports/REPORT-M213.md. From a corner of a round (`M204Bound.Stand`), `Tab.bound j` looks for the largest value of the unknown `j`, and `State.add` divides what it says by the coefficient that is left.

* `Under`: every point in fractions has less than `B + 1` for the unknown `j`. This is said of the rows, before any search. `cap`: the row that says `j ≤ B`.
* `ends_shape`: how `Tab.bound` ends. `Stand.bounded`: at such an end the largest value is below `B + 1`. `Stand.unbounded`: the other end doesn't occur.
* `new_fact`: **the sum and its division are always made, and the new row implies `j ≤ B`**, whichever facts the search has added before.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M213Fact

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State Best start push lowest implied)
open Cleap.Bridge.M57Bits (numbers)
open Cleap.Bridge.M87Exact (Vec view)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M204Bound
open Cleap.Bridge.M80Support (part implied_iff)
open Cleap.Bridge.AbsCases (unit)
open Cleap.Bridge.M213Replay (summed fact)

variable {n j B : Nat} {gs : List Con} {st : State} {t u : Tab} {rows : List Row}

/-! ## What is asked of an unknown -/

/-- **No point in fractions has `B + 1` or more for the unknown `j`.** So in whole numbers it is at most `B`. -/
def Under (rows : List Row) (j B : Nat) : Prop := ∀ (Y : Nat → Int) (h : Int), 0 < h → (∀ k, 0 ≤ Y k) → (∀ r ∈ rows, side Y h r ≤ 0) → Y j < (B + 1 : Int) * h

/-- The row `j ≤ B`. -/
def cap (n j B : Nat) : Row := (unit n j 1, -(B : Int))

theorem cap_length (n j B : Nat) : (cap n j B).1.length = n := by
  show (unit n j 1).length = n
  induction n generalizing j with
  | zero => rfl
  | succ n ih => cases j with
    | zero => exact congrArg (· + 1) List.length_replicate
    | succ j => exact congrArg (· + 1) (ih j)

/-! ## The end of the search for a bound -/

/-- How `Tab.bound` ends: nothing lets the unknown grow, or something does and nothing stops it. -/
theorem ends_shape (j : Nat) : ∀ (fuel : Nat) {t : Tab} {b : Best} {k : Nat}, t.bound j fuel = (b, k) → match b with
    | .bounded u r => grows j u = none ∧ u.eqns.find? (·.owner == .unknown j) = some r
    | .unbounded u => (grows j u = none ∧ u.eqns.find? (·.owner == .unknown j) = none) ∨ ∃ q, grows j u = some q ∧ stops u q = none
    | .spent => True := by
  intro fuel
  induction fuel with
  | zero =>
    intro t b k e
    rw [bound_eq] at e
    cases h1 : grows j t with
    | none => cases h2 : t.eqns.find? (·.owner == .unknown j) with
      | none => rw [h1, h2] at e; cases e; exact .inl ⟨h1, h2⟩
      | some r => rw [h1, h2] at e; cases e; exact ⟨h1, h2⟩
    | some q => cases h3 : stops t q with
      | none => rw [h1] at e; dsimp only at e; rw [h3] at e; cases e; exact .inr ⟨q, h1, h3⟩
      | some p => rw [h1] at e; dsimp only at e; rw [h3] at e; cases e; trivial
  | succ fuel ih =>
    intro t b k e
    rw [bound_eq] at e
    cases h1 : grows j t with
    | none => cases h2 : t.eqns.find? (·.owner == .unknown j) with
      | none => rw [h1, h2] at e; cases e; exact .inl ⟨h1, h2⟩
      | some r => rw [h1, h2] at e; cases e; exact ⟨h1, h2⟩
    | some q => cases h3 : stops t q with
      | none => rw [h1] at e; dsimp only at e; rw [h3] at e; cases e; exact .inr ⟨q, h1, h3⟩
      | some p => rw [h1] at e; dsimp only at e; rw [h3] at e; exact ih e

/-- Where nothing stops a column, no equation has a number above 0 in it. -/
theorem stops_none {q : Nat} (h : stops t q = none) : ∀ r ∈ t.eqns, r.entries.getD q 0 ≤ 0 := by
  have key : ∀ (f : Option Eqn → Eqn → Option Eqn), (∀ b r, f b r = none → b = none ∧ r.entries.getD q 0 ≤ 0) → ∀ (es : List Eqn) (b : Option Eqn), es.foldl f b = none →
      b = none ∧ ∀ r ∈ es, r.entries.getD q 0 ≤ 0 := by
    intro f hf es
    induction es with
    | nil => exact fun b h => ⟨h, nofun⟩
    | cons e es ih =>
      intro b h
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨h3, h4⟩ := hf b e h1
      exact ⟨h3, fun r hr => by cases hr with | head => exact h4 | tail _ hr => exact h2 r hr⟩
  refine (key _ (fun b r h => ?_) t.eqns none h).2
  dsimp only at h
  split at h
  · next hx => exact ⟨h, hx⟩
  · cases b with
    | none => cases h
    | some b => dsimp only at h; split at h <;> cases h

/-! ## At the corner -/

/-- **What satisfies the table and has no wrong sign satisfies the facts.** -/
theorem _root_.Cleap.Bridge.M204Bound.Stand.under (S : Stand n gs st u) (H : Under (st.facts.map (·.2)) j B) {v : Src → Int} (a : At v u.den u) (low : ∀ s, v s ≤ 0) : -v (.unknown j) < (B + 1 : Int) * u.den := by
  refine H (fun k => -v (.unknown k)) u.den S.fit.real.good.pos (fun k => Int.neg_nonneg_of_nonpos (low _)) fun r hr => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
  rw [← S.fit.back v u.den a f hf]; exact low _

theorem corner_low (l : Low u) (s : Src) : value u s ≤ 0 := by
  unfold value
  split
  · next r e => exact Int.neg_nonpos_of_nonneg (l r (List.mem_of_find?_eq_some e))
  · exact Int.le_refl 0

/-- **The largest value is below `B + 1`.** -/
theorem _root_.Cleap.Bridge.M204Bound.Stand.bounded (S : Stand n gs st u) (H : Under (st.facts.map (·.2)) j B) {r : Eqn} (hr : r ∈ u.eqns) (ho : r.owner = .unknown j) : 0 ≤ r.const ∧ r.const < (B + 1 : Int) * u.den := by
  refine ⟨S.low r hr, ?_⟩
  have := S.under H (corner_at S.fit.real.clean S.fit.same) (corner_low S.low)
  rwa [← ho, value_owner S.fit.same hr, Int.neg_neg] at this

theorem across_add (v w : Src → Int) (T d : Int) : ∀ (cols : List Src) (z : List Int), across (fun s => v s + T * w s) d cols z = across v d cols z + T * across w 0 cols z := by
  have key : ∀ (z : List Int) (C D E : Nat → Vec), (∀ c, E c 0 = C c 0 + T * D c 0) → view E z 0 = view C z 0 + T * view D z 0 := by
    intro z
    induction z with
    | nil => intro C D E _; show (0 : Int) = 0 + T * 0; omega
    | cons x z ih =>
      intro C D E h
      show x * E 0 0 + view _ z 0 = x * C 0 0 + view _ z 0 + T * (x * D 0 0 + view _ z 0)
      rw [ih _ _ _ fun c => h (c + 1), h 0, Int.mul_add, Int.mul_add, Int.mul_left_comm x T]; omega
  intro cols z
  refine key z _ _ _ fun c => ?_
  cases e : cols[c]? with
  | none => rw [level_out e, level_out e, level_out e]; omega
  | some x => rw [level_at e, level_at e, level_at e]

/-- **Nothing goes on for ever**: a direction in which no name gets a wrong sign and `j` grows would leave the bound. -/
theorem _root_.Cleap.Bridge.M204Bound.Stand.no_ray (S : Stand n gs st u) (H : Under (st.facts.map (·.2)) j B) {w : Src → Int} (a : At w 0 u) (low : ∀ s, w s ≤ 0) : ¬ w (.unknown j) < 0 := fun grow => by
  have pos : (0 : Int) ≤ (B + 1 : Int) * u.den := Int.mul_nonneg (by omega) (Int.le_of_lt S.fit.real.good.pos)
  have c := corner_low S.low
  have b := corner_at S.fit.real.clean S.fit.same
  have := S.under H (v := fun s => value u s + (B + 1 : Int) * u.den * w s) (fun r hr => by
      have h1 := At.row a hr
      have h2 := At.row b hr
      show u.den * (value u r.owner + (B + 1 : Int) * u.den * w r.owner) + (r.const * u.den + across _ u.den u.columns r.entries) = 0
      rw [across_add, Int.mul_add, Int.mul_left_comm u.den]
      have h3 := congrArg ((B + 1 : Int) * u.den * ·) h1
      rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.mul_add] at h3
      omega)
    fun s => by
      have h1 := Int.mul_nonneg pos (Int.neg_nonneg_of_nonpos (low s)); rw [Int.mul_neg] at h1
      have := c s
      show value u s + (B + 1 : Int) * u.den * w s ≤ 0
      omega
  have h1 := Int.mul_le_mul_of_nonneg_left (show w (.unknown j) ≤ -1 by omega) pos
  have := c (.unknown j)
  omega

theorem _root_.Cleap.Bridge.M204Bound.Stand.unbounded (S : Stand n gs st u) (H : Under (st.facts.map (·.2)) j B) {fuel k : Nat} (e : t.bound j fuel = (.unbounded u, k)) : False := by
  rcases ends_shape j fuel e with ⟨h1, h2⟩ | ⟨q, h1, h2⟩
  · -- The unknown isn't in the table at all, so that it could be anything.
    have out : Src.unknown j ∉ u.columns := fun hm => by
      unfold grows at h1; rw [h2] at h1
      exact absurd (beq_self_eq_true _) (Bool.eq_false_iff.mp (List.findIdx?_eq_none_iff.mp h1 _ hm))
    refine S.no_ray H (w := fun s => if s = .unknown j then -1 else 0) (fun r hr => ?_) (fun s => by split <;> decide) (by rw [ite_eq_left rfl]; decide)
    show u.den * _ + (r.const * 0 + across _ 0 u.columns r.entries) = 0
    rw [across_zero _ fun x hx => ite_eq_right fun (e : x = .unknown j) => out (e ▸ hx)]
    show u.den * (if r.owner = .unknown j then -1 else 0) + _ = 0
    rw [ite_eq_right fun e => List.find?_eq_none.mp h2 r hr (beq_iff_eq.mpr e)]
    omega
  · have at_ : ∃ s, u.columns[q]? = some s ∧ along u q (.unknown j) < 0 := by
      unfold grows at h1
      split at h1
      · next r e =>
        have hr := List.mem_of_find?_eq_some e
        have ho : r.owner = .unknown j := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown j) e)
        have neg : r.entries.getD q 0 < 0 := of_decide_eq_true (M57Bits.enters_ok h1)
        have hq := column_lt S.fit.real.good hr (Int.ne_of_lt neg)
        exact ⟨_, List.getElem?_eq_getElem hq, by rw [← ho, along_owner S.fine hr]; exact neg⟩
      · have h := M204Bound.findIdx_at h1
        exact ⟨_, h, by rw [along_column S.fine h, ite_eq_left rfl]; have := S.fit.real.good.pos; omega⟩
    obtain ⟨s, hs, grow⟩ := at_
    refine S.no_ray H (along_at S.fine hs) (fun x => ?_) grow
    unfold along
    split
    · next r e => exact stops_none h2 r (List.mem_of_find?_eq_some e)
    · have := S.fit.real.good.pos
      split <;> omega

/-! ## The new fact -/

/-- The row that a bound gives, before its division: `g` times it is `den · j ≤ const`. -/
structure Raw (n j : Nat) (den const : Int) (r : Row) : Prop where
  width : r.1.length = n
  scale : ∃ g : Nat, 0 < g ∧ ∀ i, (g : Int) * vec r i = (if i = j + 1 then den else 0) - const * e0 i

theorem Raw.zero {den const : Int} {r : Row} (h : Raw n j den const r) {i : Nat} (hi : i ≠ j) : r.1.getD i 0 = 0 := by
  obtain ⟨g, hg, h⟩ := h.scale
  have := h (i + 1)
  rw [ite_eq_right fun e => hi (Nat.succ.inj e), show e0 (i + 1) = 0 from rfl, Int.mul_zero, Int.sub_zero] at this
  exact (Int.mul_eq_zero.mp this).resolve_left (by omega)

theorem firstLeft_free {d : Nat} : ∀ {cs : List Int} {i : Nat}, (∀ c ∈ cs, c % (d : Int) = 0) → firstLeft d cs i = none
  | [], _, _ => rfl
  | c :: cs, i, h => by
    unfold firstLeft
    rw [ite_eq_left (h c (.head _))]; exact firstLeft_free fun c hc => h c (.tail _ hc)

theorem cap_part (hj : j < n) (o : Option Nat) : part o (cap n j B) = match o with | none => -(B : Int) | some i => if i = j then 1 else 0 := by
  cases o with
  | none => rfl
  | some i => exact M95Reach.unit_getD n j 1 i hj

/-- **The division makes `j ≤ B` of it**, or something stronger. -/
theorem Raw.divide {den const : Int} {r : Row} (h : Raw n j den const r) (hj : j < n) (pos : 0 < den) (hc : const < (B + 1 : Int) * den) :
    0 < r.1.getD j 0 ∧ (∀ c ∈ r.1, c % r.1.getD j 0 = 0) ∧ implied (cap n j B) (divide (r.1.getD j 0).toNat r) = true := by
  obtain ⟨g, hg, hs⟩ := h.scale
  have hg : (0 : Int) < g := Int.ofNat_lt.mpr hg
  have h1 : (g : Int) * r.1.getD j 0 = den := by
    have := hs (j + 1)
    rwa [ite_eq_left rfl, show e0 (j + 1) = 0 from rfl, Int.mul_zero, Int.sub_zero] at this
  have h2 : (g : Int) * r.2 = -const := by
    have := hs 0
    rw [ite_eq_right (Nat.succ_ne_zero j).symm, show e0 0 = 1 from rfl, Int.mul_one, Int.zero_sub] at this
    exact this
  have hd : 0 < r.1.getD j 0 := Int.not_le.mp fun c => by have := Int.mul_nonneg (Int.le_of_lt hg) (Int.neg_nonneg_of_nonpos c); rw [Int.mul_neg] at this; omega
  refine ⟨hd, fun c hc => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
    have e : r.1.getD i 0 = c := (List.getD_eq_getElem?_getD ..).trans (congrArg (Option.getD · 0) hi)
    by_cases hij : i = j
    · subst hij; rw [← e, Int.emod_self]
    · rw [← e, h.zero hij, Int.zero_emod]
  · have cast : ((r.1.getD j 0).toNat : Int) = r.1.getD j 0 := Int.toNat_of_nonneg (Int.le_of_lt hd)
    refine (implied_iff ((cap_length n j B).trans (h.width.symm.trans (List.length_map ..).symm))).mpr fun o => ?_
    rw [cap_part hj]
    cases o with
    | none =>
      show -(B : Int) ≤ -(-r.2 / ((r.1.getD j 0).toNat : Int))
      rw [cast]
      -- `-r.2 < (B + 1) · d`, since `g` times this is known.
      have h3 : -r.2 < (B + 1 : Int) * r.1.getD j 0 := Int.lt_of_mul_lt_mul_left (a := (g : Int)) (by rw [Int.mul_neg, h2, Int.mul_left_comm, h1]; omega) (Int.le_of_lt hg)
      have := Int.ediv_lt_of_lt_mul hd h3
      omega
    | some i =>
      show _ ≤ (r.1.map (· / ((r.1.getD j 0).toNat : Int))).getD i 0
      rw [getD_map (· / ((r.1.getD j 0).toNat : Int)) (Int.zero_ediv _), cast]
      dsimp only
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, Int.ediv_self (Int.ne_of_gt hd)]; exact Int.le_refl 1
      · rw [ite_eq_right hij, h.zero hij, Int.zero_ediv]; exact Int.le_refl 0

/-- What `summed` gives: the row that the parts add up to, with its name. -/
theorem summed_some {ls : List Line} {ps : List (Int × Src)} {row : Row} (h : total n (say n gs ls) ps = .ok row) (names : ∀ p ∈ ps, ∃ r, say n gs ls p.2 = .ok r) :
    ∃ ls' s r, summed n gs ls ps = some (ls', s, r) ∧ say n gs ls' s = .ok r ∧ (total n (say n gs ls) ps = .ok r ∨ ∃ s, ps = [(1, s)] ∧ say n gs ls s = .ok r) := by
  unfold summed
  split
  · next s =>
    obtain ⟨r, hr⟩ := names _ (.head _)
    rw [show M23Round.find n gs ls ls.length s = .ok r from hr]
    exact ⟨_, _, _, rfl, hr, .inr ⟨s, rfl, hr⟩⟩
  · have hp : push n gs ls (.sum ps) = some (ls ++ [⟨.sum ps, row⟩], .line ls.length, row) := by
      unfold push; rw [show derive n (M23Round.find n gs ls ls.length) (.sum ps) = .ok row from h]
    exact ⟨_, _, _, hp, (push_say hp).2.2, .inl h⟩

/-- **The sum and its division are always made, and the new row implies `j ≤ B`.** `st₀` is the state that the round began with, and `st` the state by now. -/
theorem new_fact {st₀ : State} (told : Told n gs st) (long : Longer st₀ st) (S : Stand n gs st₀ u) (H : Under (st₀.facts.map (·.2)) j B) (hj : j < n) {r : Eqn} (hr : r ∈ u.eqns)
    (ho : r.owner = .unknown j) (none_ : u.enters r (· < 0) = none) :
    ∃ ls s row, fact n gs st.lines (lowest (u.parts r)) (fun row => (row.1.getD j 0).toNat) = some (ls, s, row) ∧ row.1.length = n ∧ implied (cap n j B) row = true := by
  let ρ := meaning n gs st₀
  have real : Real n gs st ρ u := S.fit.real.longer long
  have known : ∀ p ∈ u.parts r, 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
    have hz := List.of_mem_zip (List.mem_filter.mp hp).1
    exact ⟨M162Clash.enters_none (real.good.wide r hr) none_ _ hz.1, real.columns _ hz.2⟩
  have low : ∀ p ∈ lowest (u.parts r), 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
    obtain ⟨q, hq, e⟩ := lowest_names _ p hp
    exact ⟨M187Enough.lowest_nonneg (fun p hp => (known p hp).1) p hp, e ▸ (known q hq).2⟩
  obtain ⟨row, h⟩ := M187Enough.total_ok (n := n) fun p hp => (⟨(low p hp).1, (low p hp).2.imp fun _ h => h.1⟩ : 0 ≤ p.1 ∧ ∃ r, say n gs st.lines p.2 = .ok r)
  obtain ⟨ls, s, sum, h1, h2, h3⟩ := summed_some h fun p hp => (low p hp).2.imp fun _ h => h.1
  obtain ⟨g, hg, h4⟩ := lowest_combine (u.parts r)
  have raw : Raw n j u.den r.const sum := ⟨h3.elim (fun h => M80Support.total_wide (fun _ _ => say_even told.even) h) (fun ⟨s, _, h⟩ => say_even told.even h), g, hg, fun i => by
    rw [sum_vec told (ρ := ρ) (fun p hp r' e' => by obtain ⟨_, a, b⟩ := (low p hp).2; rw [a] at e'; cases e'; exact b) h3 i, h4, real.says.parts real.good.wide hr i, ho]
    have : ρ (.unknown j) = vec (unit n j (-1), 0) := by show meaning n gs st₀ _ = _; unfold meaning; rw [say_unknown hj]
    rw [this, unit_vec]
    by_cases e : i = j + 1
    · rw [ite_eq_left ⟨e, hj⟩, ite_eq_left e, Int.mul_neg, Int.mul_one, Int.neg_neg]
    · rw [ite_eq_right fun h => e h.1, ite_eq_right e, Int.mul_zero]; rfl⟩
  have c := (S.bounded H hr ho).2
  obtain ⟨d1, d2, d3⟩ := raw.divide hj real.good.pos c
  have cast : ((sum.1.getD j 0).toNat : Int) = sum.1.getD j 0 := Int.toNat_of_nonneg (Int.le_of_lt d1)
  have wide : (divide (sum.1.getD j 0).toNat sum).1.length = n := (List.length_map ..).trans raw.width
  unfold fact
  rw [h1]
  show ∃ ls' s' row, (if (sum.1.getD j 0).toNat ≤ 1 then _ else _) = _ ∧ _
  by_cases one : (sum.1.getD j 0).toNat ≤ 1
  · rw [ite_eq_left one]
    refine ⟨_, _, _, rfl, raw.width, ?_⟩
    have e : divide (sum.1.getD j 0).toNat sum = sum := by
      rw [show (sum.1.getD j 0).toNat = 1 by omega]
      show (sum.1.map (· / ((1 : Nat) : Int)), -(-sum.2 / ((1 : Nat) : Int))) = sum
      rw [show ((1 : Nat) : Int) = 1 from rfl, Int.ediv_one, Int.neg_neg, List.map_congr_left (g := id) fun x _ => Int.ediv_one x, List.map_id]
    rwa [e] at d3
  · rw [ite_eq_right one]
    have hp : push n gs ls (.div (sum.1.getD j 0).toNat s) = some (ls ++ [⟨.div (sum.1.getD j 0).toNat s, divide (sum.1.getD j 0).toNat sum⟩], .line ls.length, divide (sum.1.getD j 0).toNat sum) := by
      unfold push
      have : derive n (M23Round.find n gs ls ls.length) (.div (sum.1.getD j 0).toNat s) = .ok (divide (sum.1.getD j 0).toNat sum) := by
        show (if (sum.1.getD j 0).toNat = 0 then _ else _) = _
        rw [ite_eq_right (by omega), show M23Round.find n gs ls ls.length s = .ok sum from h2]
        dsimp only
        rw [firstLeft_free fun c hc => by rw [cast]; exact d2 c hc]
      rw [this]
    exact ⟨_, _, _, hp, wide, d3⟩

/-! ## The state after it -/

/-- Some fact of the state implies `j ≤ B`. -/
def Capped (n j B : Nat) (st : State) : Prop := ∃ f ∈ st.facts, implied (cap n j B) f.2 = true

/-- **After the bound the state has such a fact**, if there is room for one more. -/
theorem capped_add {parts : List (Int × Src)} {d : Row → Nat} {limit : Nat} (even : ∀ f ∈ st.facts, f.2.1.length = n) (room : st.facts.length < limit)
    (h : ∃ ls s row, fact n gs st.lines parts d = some (ls, s, row) ∧ row.1.length = n ∧ implied (cap n j B) row = true) : Capped n j B (st.add n gs limit parts d) := by
  obtain ⟨ls, s, row, h, wide, hi⟩ := h
  rw [M213Replay.add_eq, h]
  dsimp only
  split
  · next old =>
    obtain ⟨f, hf, hi'⟩ := List.any_eq_true.mp old
    exact ⟨f, hf, (implied_iff ((cap_length ..).trans (even f hf).symm)).mpr fun o =>
      Int.le_trans ((implied_iff ((cap_length ..).trans wide.symm)).mp hi o) ((implied_iff (wide.trans (even f hf).symm)).mp hi' o)⟩
  · rw [ite_eq_right (Nat.not_le.mpr room)]
    exact ⟨(s, row), List.mem_append_right _ (.head _), hi⟩

end Cleap.Bridge.M213Fact
