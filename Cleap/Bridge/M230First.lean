import Cleap.Bridge.M223Rounds

/-!
# Cleap.Bridge.M230First: every first bound comes in the first round (step M230, an experiment)

doc/TASK-LEAN-AFTER-1702.md M230; doc/reports/REPORT-M230.md. Step M223 lets the numbers of the facts grow with each round. Here is why the numbers of the bounds don't.

* `Ray`: a direction in which every row still holds, and the unknown `j` grows. `ray_or_under`: **if the rows have a solution in fractions, an unknown has a ray or a bound**, and the bound is no larger than the first round's tables allow.
* `Follows`: each direction of the guards is one of the facts. `made_ray`: **a new fact loses none**, since it is a sum of facts, divided and rounded. So an unknown without a bound in the guards never gets one, as long as there is a solution in fractions.
* `bound_exact`: the fact of a bound is exactly the row `j ≤ q`, and `q` is no larger than any bound that the facts had already.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M230First

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State Best start push lowest implied)
open Cleap.Bridge.M87Exact (Vec view)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M97Rounds (size_iff)
open Cleap.Bridge.M113Look (small small_size InRound)
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M162Clash (sides start_at side_unit)
open Cleap.Bridge.M204Bound
open Cleap.Bridge.AbsCases (unit lin2)
open Cleap.Bridge.M213Replay (fact)
open Cleap.Bridge.M213Fact
open Cleap.Bridge.M213Second (inRound_bound inRound_settle side_cap)
open Cleap.Bridge.M223Steps (way settle_decides)

variable {n j b : Nat} {gs : List Con} {st st₀ : State} {t u : Tab} {rows : List Row}

/-! ## Directions -/

/-- **A direction in which the rows hold for ever and the unknown `j` grows.** -/
def Ray (rows : List Row) (j : Nat) : Prop := ∃ Y : Nat → Int, (∀ k, 0 ≤ Y k) ∧ 0 < Y j ∧ ∀ r ∈ rows, side Y 0 r ≤ 0

/-- **Every direction of the rows is one of the facts.** -/
def Follows (rows : List Row) (facts : List (Src × Row)) : Prop := ∀ Y : Nat → Int, (∀ k, 0 ≤ Y k) → (∀ r ∈ rows, side Y 0 r ≤ 0) → ∀ f ∈ facts, side Y 0 f.2 ≤ 0

theorem side_plus (Y : Nat → Int) (h m : Int) {r t : Row} (e : r.1.length = t.1.length) : side Y h (plus m r t) = m * side Y h r + side Y h t := by
  have key : ∀ (xs ys : List Int) (C : Nat → Vec), xs.length = ys.length → view C (lin2 m xs 1 ys) 0 = m * view C xs 0 + view C ys 0 := by
    intro xs
    induction xs with
    | nil => intro ys C e; cases ys with | nil => show (0 : Int) = m * 0 + 0; omega | cons => cases e
    | cons x xs ih =>
      intro ys C e
      cases ys with
      | nil => cases e
      | cons y ys =>
        show (m * x + 1 * y) * C 0 0 + view _ (lin2 m xs 1 ys) 0 = m * (x * C 0 0 + view _ xs 0) + (y * C 0 0 + view _ ys 0)
        rw [ih ys _ (Nat.succ.inj e), Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_assoc]; omega
  show (m * r.2 + t.2) * h + view (fun i => place Y h (i + 1)) (lin2 m r.1 1 t.1) 0 = m * (r.2 * h + view _ r.1 0) + (t.2 * h + view _ t.1 0)
  rw [key _ _ _ e, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega

theorem side_far (Y : Nat → Int) (r : Row) : side Y 0 r = view (fun i => place Y 0 (i + 1)) r.1 0 := by
  show r.2 * 0 + view _ r.1 0 = _; rw [Int.mul_zero, Int.zero_add]

/-- **A division keeps a direction**: each coefficient is rounded down. -/
theorem side_divide {Y : Nat → Int} (hY : ∀ k, 0 ≤ Y k) (d : Nat) {r : Row} (h : side Y 0 r ≤ 0) : side Y 0 (divide d r) ≤ 0 := by
  rw [side_far] at h ⊢
  by_cases hd : d = 0
  · refine Int.le_of_eq (M87Exact.view_zeros 0 _ _ fun x hx => ?_)
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    rw [hd]; exact Int.ediv_zero y
  · have key : ∀ (xs : List Int) (C : Nat → Vec), (∀ c, 0 ≤ C c 0) → (d : Int) * view C (xs.map (· / (d : Int))) 0 ≤ view C xs 0 := by
      intro xs
      induction xs with
      | nil => intro C _; show (d : Int) * 0 ≤ 0; omega
      | cons x xs ih =>
        intro C hC
        have h1 := ih (fun c => C (c + 1)) fun c => hC (c + 1)
        have h2 := Int.mul_le_mul_of_nonneg_right (Int.mul_ediv_self_le (x := x) (k := (d : Int)) (by omega)) (hC 0)
        show (d : Int) * (x / (d : Int) * C 0 0 + view _ (xs.map (· / (d : Int))) 0) ≤ x * C 0 0 + view _ xs 0
        rw [Int.mul_add, ← Int.mul_assoc]; omega
    have h1 := key r.1 (fun i => place Y 0 (i + 1)) hY
    refine Int.not_lt.mp fun c => ?_
    have h2 := Int.mul_pos (show (0 : Int) < d by omega) c
    have h1 : (d : Int) * view (fun i => place Y 0 (i + 1)) (divide d r).1 0 ≤ _ := h1
    omega

theorem total_ray {Y : Nat → Int} {look : Src → Except Why Row} (wide : ∀ s r, look s = .ok r → r.1.length = n) : ∀ {ps : List (Int × Src)} {row : Row},
    (∀ p ∈ ps, ∀ r, look p.2 = .ok r → side Y 0 r ≤ 0) → total n look ps = .ok row → side Y 0 row ≤ 0
  | [], row, _, e => by
    cases e
    rw [side_far]
    exact Int.le_of_eq (M87Exact.view_zeros 0 _ _ fun x hx => List.eq_of_mem_replicate hx)
  | (m, s) :: ps, row, h, e => by
    unfold total at e
    split at e
    · cases e
    · next pos =>
      split at e
      · next r u h1 h2 =>
        cases e
        rw [side_plus Y 0 m ((wide _ _ h1).trans (M80Support.total_wide wide h2).symm)]
        have a := Int.mul_nonneg (Int.not_lt.mp pos) (Int.neg_nonneg_of_nonpos (h (m, s) (.head _) r h1))
        rw [Int.mul_neg] at a
        have := total_ray wide (fun p hp => h p (.tail _ hp)) h2
        omega
      · cases e
      · cases e

/-- **What is made of rows that keep a direction keeps it too.** -/
theorem made_ray {Y : Nat → Int} (hY : ∀ k, 0 ≤ Y k) (told : Told n gs st) {ps : List (Int × Src)} {d : Row → Nat} {r : Row} (h : ∀ p ∈ ps, ∀ r, say n gs st.lines p.2 = .ok r → side Y 0 r ≤ 0)
    (made : Made n gs st.lines ps d r) : side Y 0 r ≤ 0 := by
  obtain ⟨sum, h1, h2⟩ := made
  have hs : side Y 0 sum ≤ 0 := h1.elim (total_ray (fun _ _ => say_even told.even) h) fun ⟨s, e, h1⟩ => h (1, s) (e ▸ .head _) sum h1
  rcases h2 with ⟨_, rfl⟩ | rfl
  · exact hs
  · exact side_divide hY _ hs

/-- A name of the round keeps every direction of its facts. -/
theorem name_ray {Y : Nat → Int} (hY : ∀ k, 0 ≤ Y k) (told : Told n gs st₀) (long : Longer st₀ st) (hf : ∀ f ∈ st₀.facts, side Y 0 f.2 ≤ 0) {s : Src} (hs : s ∈ M187Enough.all n st₀) {r : Row}
    (e : say n gs st.lines s = .ok r) : side Y 0 r ≤ 0 := by
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    have hj := List.mem_range.mp hj
    rw [say_unknown hj] at e; cases e
    rw [side_unit Y 0 hj]; exact Int.neg_nonpos_of_nonneg (hY j)
  · obtain ⟨f, hm, rfl⟩ := List.mem_map.mp hs
    rw [long.say (told.facts f hm)] at e; cases e
    exact hf f hm

/-! ## A ray or a bound -/

/-- The end of the search for a bound, if nothing stops the unknown, is a ray of the facts. -/
theorem unbounded_ray (S : Stand n gs st u) {fuel k : Nat} (e : t.bound j fuel = (.unbounded u, k)) : Ray (st.facts.map (·.2)) j := by
  have of_dir : ∀ w : Src → Int, At w 0 u → (∀ s, w s ≤ 0) → w (.unknown j) < 0 → Ray (st.facts.map (·.2)) j := fun w a low grow =>
    ⟨fun k => -w (.unknown k), fun k => Int.neg_nonneg_of_nonpos (low _), Int.neg_pos_of_neg grow, fun r hr => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
      rw [← S.fit.back w 0 a f hf]; exact low _⟩
  rcases ends_shape j fuel e with ⟨h1, h2⟩ | ⟨q, h1, h2⟩
  · have out : Src.unknown j ∉ u.columns := fun hm => by
      unfold grows at h1; rw [h2] at h1
      exact absurd (beq_self_eq_true _) (Bool.eq_false_iff.mp (List.findIdx?_eq_none_iff.mp h1 _ hm))
    refine of_dir (fun s => if s = .unknown j then -1 else 0) (fun r hr => ?_) (fun s => by split <;> decide) (by rw [ite_eq_left rfl]; decide)
    show u.den * _ + (r.const * 0 + across _ 0 u.columns r.entries) = 0
    rw [across_zero _ fun x hx => ite_eq_right fun (e : x = .unknown j) => out (e ▸ hx)]
    show u.den * (if r.owner = .unknown j then -1 else 0) + _ = 0
    rw [ite_eq_right fun e => List.find?_eq_none.mp h2 r hr (beq_iff_eq.mpr e)]
    omega
  · obtain ⟨s, hs, grow⟩ : ∃ s, u.columns[q]? = some s ∧ along u q (.unknown j) < 0 := by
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
    refine of_dir _ (along_at S.fine hs) (fun x => ?_) grow
    unfold along
    split
    · next r e => exact stops_none h2 r (List.mem_of_find?_eq_some e)
    · have := S.fit.real.good.pos
      split <;> omega

/-- The numbers of an unknown are those of the point, also if a fact has its name. -/
theorem sides_unknown (told : Told n gs st) (Y : Nat → Int) (h : Int) (hj : j < n) : sides n Y h st.facts (.unknown j) = -Y j := by
  cases e : st.facts.find? (·.1 == .unknown j) with
  | none => unfold sides; rw [e]; exact ite_eq_left hj
  | some x =>
    have ho : x.1 = .unknown j := beq_iff_eq.mp (List.find?_some (p := fun y : Src × Row => y.1 == .unknown j) e)
    have h1 := told.facts x (List.mem_of_find?_eq_some e)
    rw [ho, say_unknown hj] at h1
    unfold sides; rw [e]
    show side Y h x.2 = _
    rw [← Except.ok.inj h1]; exact side_unit Y h hj

theorem sides_low {Y : Nat → Int} {h : Int} (hY : ∀ k, 0 ≤ Y k) {facts : List (Src × Row)} (hf : ∀ r ∈ facts.map (·.2), side Y h r ≤ 0) (s : Src) : sides n Y h facts s ≤ 0 := by
  unfold sides
  split
  · next x e => exact hf _ (List.mem_map_of_mem (List.mem_of_find?_eq_some e))
  · split
    · exact Int.neg_nonpos_of_nonneg (hY _)
    · exact Int.le_refl 0
  · exact Int.le_refl 0

/-- **The other end is a bound**: the constant of the unknown's equation, divided by the denominator. -/
theorem bounded_under (told : Told n gs st) (hj : j < n) {fuel₀ k₀ fuel k : Nat} {u₀ : Tab} (e₀ : (start n st.facts).settle fuel₀ = (.reached u₀, k₀)) {r : Eqn} (e : u₀.bound j fuel = (.bounded u r, k)) :
    0 ≤ r.const ∧ Under (st.facts.map (·.2)) j (r.const / u.den).toNat := by
  have S := Stand.settle told e₀
  have S' : Stand n gs st u ∧ r ∈ u.eqns ∧ r.owner = .unknown j := by have := S.bound j fuel; rwa [e] at this
  obtain ⟨S', hr, ho⟩ := S'
  have pos := S'.fit.real.good.pos
  have c0 := S'.low r hr
  refine ⟨c0, fun Y h hh hY hf => ?_⟩
  have path : M162Corner.At (sides n Y h st.facts) h u := by
    have h1 := M97Rounds.settle_keeps (P := fun t => M87Exact.Good t ∧ At (sides n Y h st.facts) h t) (fun t p q ⟨g, a⟩ hp nz => ⟨g.pivot hp nz, a.forth g hp nz⟩) fuel₀
      ⟨M87Exact.start_good told.even.facts, start_at told Y h⟩ e₀
    have h2 := M162Corner.bound_keeps (j := j) (P := fun t => M87Exact.Good t ∧ At (sides n Y h st.facts) h t) (fun t p q ⟨g, a⟩ hp nz _ _ => ⟨g.pivot hp (Int.ne_of_gt nz), a.forth g hp (Int.ne_of_gt nz)⟩) fuel h1
    rw [e] at h2
    exact h2.1.2
  have shape := ends_shape j fuel e
  have none_ : u.enters r (· < 0) = none := by have h := shape.1; unfold grows at h; rw [shape.2] at h; exact h
  have h1 := At.row path hr
  rw [ho, sides_unknown told Y h hj, Int.mul_neg] at h1
  have h2 := M162Clash.view_below 0 r.entries (fun c => level (sides n Y h st.facts) h u.columns (c + 1)) (M162Clash.enters_none (S'.fit.real.good.wide r hr) none_) fun c => by
    show (u.columns.map (sides n Y h st.facts)).getD c 0 ≤ 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases u.columns[c]? with
    | none => exact Int.le_refl 0
    | some s => exact sides_low hY hf s
  have h1 : -(u.den * Y j) + (r.const * h + view (fun c => level (sides n Y h st.facts) h u.columns (c + 1)) r.entries 0) = 0 := h1
  -- `den · Y j ≤ const · h < den · (q + 1) · h`
  have q0 : 0 ≤ r.const / u.den := Int.ediv_nonneg c0 (Int.le_of_lt pos)
  rw [Int.toNat_of_nonneg q0]
  have h3 : r.const < u.den * (r.const / u.den + 1) := by
    have := Int.lt_mul_ediv_self_add (x := r.const) pos
    rw [Int.mul_add, Int.mul_one]; exact this
  have h4 := Int.mul_lt_mul_of_pos_right h3 hh
  rw [Int.mul_assoc] at h4
  exact Int.lt_of_mul_lt_mul_left (a := u.den) (by omega) (Int.le_of_lt pos)

/-- **If the facts have a solution in fractions, each unknown has a ray or a bound**, and the bound is a number that the tables of this round have room for. -/
theorem ray_or_under (told : Told n gs st) (hs : small b n st.facts = true) (free : ¬ Against (st.facts.map (·.2))) (hj : j < n) :
    Ray (st.facts.map (·.2)) j ∨ ∃ q, q ≤ 2 ^ (b * (n + 1)) - 1 ∧ Under (st.facts.map (·.2)) j q := by
  rcases settle_decides told (Nat.le_refl (way n st.facts.length)) with ⟨_, _, _, -, a⟩ | ⟨u₀, k₀, e₀, -⟩
  · exact absurd a free
  have S := Stand.settle told e₀
  have r₀ := inRound_bound (inRound_settle e₀) j (way n st.facts.length)
  have S' := S.bound j (way n st.facts.length)
  have ends := S.bound_ends (j := j) (fuel := way n st.facts.length) (by unfold way; omega)
  match e : u₀.bound j (way n st.facts.length) with
  | (.spent, k) => exact absurd e (ends k)
  | (.unbounded u, k) => rw [e] at S'; exact .inl (unbounded_ray S' e)
  | (.bounded u r, k) =>
    rw [e] at r₀ S'
    obtain ⟨c0, H⟩ := bounded_under told hj e₀ e
    refine .inr ⟨_, ?_, H⟩
    have h1 := size_iff.mp (small_size hs r₀.1) r.const (.tail _ (List.mem_flatMap.mpr ⟨r, r₀.2.1, .head _⟩))
    have h2 := Int.natAbs_ediv_le_natAbs r.const u.den
    omega

/-! ## The fact of a bound -/

/-- What the sum and its division make of an equation of the unknown `j`. -/
theorem raw_exact {den const : Int} {r : Row} (h : Raw n j den const r) (hj : j < n) (pos : 0 < den) (c0 : 0 ≤ const) :
    ∃ q : Nat, (if (r.1.getD j 0).toNat ≤ 1 then r else divide (r.1.getD j 0).toNat r) = cap n j q ∧ ∀ B : Nat, const < (B + 1 : Int) * den → q ≤ B := by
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
  have k0 : 0 ≤ -r.2 := Int.not_lt.mp fun c => by have := Int.mul_pos hg (show 0 < r.2 by omega); omega
  have cast : ((r.1.getD j 0).toNat : Int) = r.1.getD j 0 := Int.toNat_of_nonneg (Int.le_of_lt hd)
  have whole : (if (r.1.getD j 0).toNat ≤ 1 then r else divide (r.1.getD j 0).toNat r) = divide (r.1.getD j 0).toNat r := by
    split
    · rw [show (r.1.getD j 0).toNat = 1 by omega]
      show r = (r.1.map (· / ((1 : Nat) : Int)), -(-r.2 / ((1 : Nat) : Int)))
      rw [show ((1 : Nat) : Int) = 1 from rfl, Int.ediv_one, Int.neg_neg, List.map_congr_left (g := id) fun x _ => Int.ediv_one x, List.map_id]
    · rfl
  refine ⟨(-r.2 / r.1.getD j 0).toNat, ?_, fun B hB => ?_⟩
  · rw [whole]
    refine Prod.ext (List.ext_getElem? fun i => ?_) ?_
    · show (r.1.map (· / ((r.1.getD j 0).toNat : Int)))[i]? = (unit n j 1)[i]?
      have l1 : (r.1.map (· / ((r.1.getD j 0).toNat : Int))).length = n := (List.length_map ..).trans h.width
      have l2 : (unit n j 1).length = n := cap_length n j 0
      by_cases hi : i < n
      · rw [List.getElem?_eq_getElem (l1.symm ▸ hi), List.getElem?_eq_getElem (l2.symm ▸ hi)]
        refine congrArg some ?_
        have e1 := getD_map (· / ((r.1.getD j 0).toNat : Int)) (Int.zero_ediv _) r.1 i
        have e2 := M95Reach.unit_getD n j 1 i hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l1.symm ▸ hi)] at e1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l2.symm ▸ hi)] at e2
        refine Eq.trans e1 (Eq.trans ?_ e2.symm)
        rw [cast]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl, Int.ediv_self (Int.ne_of_gt hd)]
        · rw [ite_eq_right hij, h.zero hij, Int.zero_ediv]
      · rw [List.getElem?_eq_none (l1.symm ▸ Nat.not_lt.mp hi), List.getElem?_eq_none (l2.symm ▸ Nat.not_lt.mp hi)]
    · show -(-r.2 / ((r.1.getD j 0).toNat : Int)) = -(((-r.2 / r.1.getD j 0).toNat : Nat) : Int)
      rw [cast, Int.toNat_of_nonneg (Int.ediv_nonneg k0 (Int.le_of_lt hd))]
  · have h3 : -r.2 < (B + 1 : Int) * r.1.getD j 0 := Int.lt_of_mul_lt_mul_left (a := (g : Int)) (by rw [Int.mul_neg, h2, Int.mul_left_comm, h1]; omega) (Int.le_of_lt hg)
    have := Int.ediv_lt_of_lt_mul hd h3
    omega

/-- **The fact of a bound is exactly the row `j ≤ q`**, and `q` is no larger than any bound that the round's facts have. `st₀` is the state that the round began with. -/
theorem bound_exact (told : Told n gs st) (long : Longer st₀ st) (S : Stand n gs st₀ u) (hj : j < n) {r : Eqn} (hr : r ∈ u.eqns) (ho : r.owner = .unknown j) (none_ : u.enters r (· < 0) = none)
    {ls : List Line} {x : Src × Row} (e : fact n gs st.lines (lowest (u.parts r)) (fun row => (row.1.getD j 0).toNat) = some (ls, x)) :
    ∃ q : Nat, x.2 = cap n j q ∧ ∀ B, Under (st₀.facts.map (·.2)) j B → q ≤ B := by
  let ρ := meaning n gs st₀
  have real : Real n gs st ρ u := S.fit.real.longer long
  have low : ∀ p ∈ lowest (u.parts r), 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
    have known : ∀ p ∈ u.parts r, 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
      have hz := List.of_mem_zip (List.mem_filter.mp hp).1
      exact ⟨M162Clash.enters_none (real.good.wide r hr) none_ _ hz.1, real.columns _ hz.2⟩
    obtain ⟨q, hq, e⟩ := lowest_names _ p hp
    exact ⟨M187Enough.lowest_nonneg (fun p hp => (known p hp).1) p hp, e ▸ (known q hq).2⟩
  obtain ⟨row, h⟩ := M187Enough.total_ok (n := n) fun p hp => (⟨(low p hp).1, (low p hp).2.imp fun _ h => h.1⟩ : 0 ≤ p.1 ∧ ∃ r, say n gs st.lines p.2 = .ok r)
  obtain ⟨ls', s, sum, h1, h2, h3⟩ := summed_some h fun p hp => (low p hp).2.imp fun _ h => h.1
  obtain ⟨g, hg, h4⟩ := lowest_combine (u.parts r)
  have raw : Raw n j u.den r.const sum := ⟨h3.elim (fun h => M80Support.total_wide (fun _ _ => say_even told.even) h) (fun ⟨s, _, h⟩ => say_even told.even h), g, hg, fun i => by
    rw [sum_vec told (ρ := ρ) (fun p hp r' e' => by obtain ⟨_, a, b⟩ := (low p hp).2; rw [a] at e'; cases e'; exact b) h3 i, h4, real.says.parts real.good.wide hr i, ho]
    have : ρ (.unknown j) = vec (unit n j (-1), 0) := by show meaning n gs st₀ _ = _; unfold meaning; rw [say_unknown hj]
    rw [this, unit_vec]
    by_cases e : i = j + 1
    · rw [ite_eq_left ⟨e, hj⟩, ite_eq_left e, Int.mul_neg, Int.mul_one, Int.neg_neg]
    · rw [ite_eq_right fun h => e h.1, ite_eq_right e, Int.mul_zero]; rfl⟩
  obtain ⟨q, e1, e2⟩ := raw_exact raw hj real.good.pos (S.low r hr)
  refine ⟨q, ?_, fun B H => e2 B (S.bounded H hr ho).2⟩
  rw [← e1]
  unfold fact at e
  rw [h1] at e
  have e : (if (sum.1.getD j 0).toNat ≤ 1 then some (ls', s, sum) else push n gs ls' (.div (sum.1.getD j 0).toNat s)) = some (ls, x) := e
  split at e
  · next c => rw [ite_eq_left c]; cases e; rfl
  · next c =>
    rw [ite_eq_right c]
    have := (push_say (s := x.1) (r := x.2) e).1
    unfold derive at this
    dsimp only at this
    rw [ite_eq_right (by omega), h2] at this
    dsimp only at this
    split at this
    · cases this
    · exact (Except.ok.inj this).symm

/-- **And with a ray there is none**, in any round. -/
theorem cap_ray {Y : Nat → Int} (hj : j < n) (grow : 0 < Y j) (q : Nat) : ¬ side Y 0 (cap n j q) ≤ 0 := by
  rw [side_cap hj, Int.mul_zero]; omega

end Cleap.Bridge.M230First
