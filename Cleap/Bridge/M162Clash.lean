import Cleap.Bridge.M162Found

/-!
# Cleap.Bridge.M162Clash: more facts can't hide a contradiction that is there (step M162)

doc/TASK-LEAN-AFTER-1258.md M162; doc/reports/REPORT-M162.md. Step M155 lost a contradiction because longer sums brought other facts. What can and what can't be lost that way?

* `At.forth`: numbers that satisfy a table satisfy it after a pivot. Together with `M162Corner.At.back`, **a pivot changes nothing about what a table says**.
* `clash_against`: where a round ends in a contradiction, no fractions of 0 or more satisfy its facts.
* `Against.over`, `clash_kept`: that stays so for all facts that imply these. So a round that has them, and whatever others, **never reaches a corner**: it ends in a contradiction, or a
  limit stops it.

So a contradiction of the *facts* isn't lost by more facts. What a full list can lose is a fact that isn't there yet, such as a division (`M155Lost.crowd_lost`), and a point can be lost
because another corner isn't whole. **Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M162Clash

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound hiding find rounds Limits Work
open Cleap.Bridge.M57Bits (numbers)
open Cleap.Bridge.M87Exact
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M162Corner

variable {n : Nat} {gs : List Con} {t : Tab} {v : Src → Int} {h : Int}

/-- **Forward over a pivot.** -/
theorem _root_.Cleap.Bridge.M162Corner.At.forth (g : Good t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) (a : At v h t) : At v h (t.pivot p q) := by
  have hq := column_lt g hp ha
  have hq' : q + 1 < (numbers p).length := by show _ < p.entries.length + 1; rw [g.wide p hp]; exact Nat.succ_lt_succ hq
  have ea : (numbers p).getD (q + 1) 0 = p.entries.getD q 0 := rfl
  have change := fun z => view_change (fun _ => v p.owner) 0 z (level v h t.columns) (level v h (t.columns.set q p.owner)) (q + 1) (level_set v h p.owner hq)
  have old : level v h t.columns (q + 1) 0 = v (t.columns.getD q p.owner) := by
    show (t.columns.map v).getD q 0 = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]; rfl
  have own := a p hp
  intro r hr
  obtain ⟨s, _, hd, hr⟩ := pivot_row hr
  have hc : level v h (t.pivot p q).columns = level v h (t.columns.set q p.owner) := rfl
  rw [hd, hc]
  rcases hr with ⟨u, _, _, ho, hn⟩ | ⟨u, hu, _, ho, hn⟩
  · rw [hn, view_scale, ho, view_set _ _ _ _ _ hq', change, level_set v h p.owner hq, ite_eq_left rfl, ea, old, Int.mul_assoc, ← Int.mul_add, Int.mul_sub, Int.sub_mul]
    exact Int.mul_eq_zero.mpr (.inr (by omega))
  · have hu' := a u hu
    have h3 := view_elim g.whole (List.mem_map_of_mem hp) (List.mem_map_of_mem hu) (congrArg (· + 1) ((g.wide u hu).trans (g.wide p hp).symm)) hq'
      (level v h (t.columns.set q p.owner)) 0
    rw [change (numbers p), change (numbers u), level_set v h p.owner hq, ite_eq_left rfl, ea, old,
      show view (level v h t.columns) (numbers p) 0 = -(t.den * v p.owner) by omega, show view (level v h t.columns) (numbers u) 0 = -(t.den * v u.owner) by omega] at h3
    rw [hn, view_scale, ho, Int.mul_assoc, ← Int.mul_add]
    refine Int.mul_eq_zero.mpr (.inr ((Int.mul_eq_zero.mp ?_).resolve_left (Int.ne_of_gt g.pos)))
    rw [Int.mul_add, h3]
    generalize p.entries.getD q 0 = a, (numbers u).getD (q + 1) 0 = b
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.mul_left_comm a b, Int.mul_left_comm a t.den, Int.mul_left_comm b t.den]
    omega

/-! ## Where a round ends in a contradiction -/

/-- No column may enter where no entry is negative. -/
theorem enters_none {p : Eqn} (w : p.entries.length = t.columns.length) (e : t.enters p (· < 0) = none) : ∀ x ∈ p.entries, 0 ≤ x := by
  have key : ∀ (l : List ((Src × Int) × Nat)) (f : Option (Src × Nat) → (Src × Int) × Nat → Option (Src × Nat)), (∀ b x, f b x = none → b = none ∧ 0 ≤ x.1.2) → ∀ b, l.foldl f b = none →
      b = none ∧ ∀ x ∈ l, 0 ≤ x.1.2 := by
    intro l f hf
    induction l with
    | nil => exact fun b h => ⟨h, nofun⟩
    | cons a l ih =>
      intro b h
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨h3, h4⟩ := hf b a h1
      exact ⟨h3, fun x hx => by cases hx with | head => exact h4 | tail _ hx => exact h2 x hx⟩
  intro x hx
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  have hl : i < t.columns.length := w ▸ (List.getElem?_eq_some_iff.mp hi).1
  have hz : (t.columns.zip p.entries)[i]? = some (t.columns[i], x) := by rw [List.getElem?_zip_eq_some]; exact ⟨List.getElem?_eq_getElem hl, hi⟩
  unfold Tab.enters at e
  exact (key _ _ (fun b y h => by
    obtain ⟨⟨s, z⟩, j⟩ := y
    dsimp only at h ⊢
    split at h
    · next c => exact ⟨h, Int.not_lt.mp fun l => by rw [decide_eq_true l] at c; cases c⟩
    · split at h
      · split at h <;> cases h
      · cases h) none (Option.map_eq_none_iff.mp e)).2 _ (List.mk_mem_zipIdx_iff_getElem?.mpr hz)

/-- What a clash is, with what every table on the way has. -/
theorem settle_clash {P : Tab → Prop} (step : ∀ t p q, P t → p ∈ t.eqns → p.entries.getD q 0 ≠ 0 → P (t.pivot p q)) :
    ∀ (fuel : Nat) {t u : Tab} {r : Eqn} {k : Nat}, P t → t.settle fuel = (.clash u r, k) → P u ∧ r ∈ u.eqns ∧ r.const < 0 ∧ u.enters r (· < 0) = none := by
  have worst : ∀ {t : Tab} {f : Option Eqn → Eqn → Option Eqn} {p : Eqn}, (∀ b r a, f b r = some a → b = some a ∨ (r = a ∧ r.const < 0)) → t.eqns.foldl f none = some p → p ∈ t.eqns ∧ p.const < 0 :=
    fun {t f p} hf h => M57Bits.foldl_some (P := fun p => p ∈ t.eqns ∧ p.const < 0) (fun b r hr hb a ha => (hf b r a ha).elim (hb a) fun e => e.1 ▸ ⟨hr, e.2⟩) (b := none)
      (fun _ h => nomatch h) p h
  intro fuel
  induction fuel with
  | zero =>
    intro t u r k h e
    unfold Tab.settle at e
    dsimp only at e
    revert e
    generalize e1 : t.eqns.foldl _ _ = bad
    cases bad with
    | none => intro e; cases e
    | some p =>
      obtain ⟨hp, neg⟩ := worst (fun b r a h => by
        split at h
        · exact .inl h
        · next c =>
          split at h
          · split at h
            · cases h; exact .inr ⟨rfl, Int.not_le.mp c⟩
            · exact .inl h
          · cases h; exact .inr ⟨rfl, Int.not_le.mp c⟩) e1
      dsimp only
      cases e2 : t.enters p (· < 0) with
      | none => intro e; cases e; exact ⟨h, hp, neg, e2⟩
      | some q => intro e; cases e
  | succ fuel ih =>
    intro t u r k h e
    unfold Tab.settle at e
    dsimp only at e
    revert e
    generalize e1 : t.eqns.foldl _ _ = bad
    cases bad with
    | none => intro e; cases e
    | some p =>
      obtain ⟨hp, neg⟩ := worst (fun b r a h => by
        split at h
        · exact .inl h
        · next c =>
          split at h
          · split at h
            · cases h; exact .inr ⟨rfl, Int.not_le.mp c⟩
            · exact .inl h
          · cases h; exact .inr ⟨rfl, Int.not_le.mp c⟩) e1
      dsimp only
      cases e2 : t.enters p (· < 0) with
      | none => intro e; cases e; exact ⟨h, hp, neg, e2⟩
      | some q =>
        have nz : p.entries.getD q 0 ≠ 0 := by have := of_decide_eq_true (M57Bits.enters_ok e2); omega
        intro e; exact ih (step t p q h hp nz) e

theorem view_below (i : Nat) : ∀ (xs : List Int) (C : Nat → Vec), (∀ x ∈ xs, 0 ≤ x) → (∀ c, C c i ≤ 0) → view C xs i ≤ 0
  | [], _, _, _ => Int.le_refl 0
  | x :: xs, C, hx, hc => by
    have h1 := Int.mul_nonneg (hx x (.head _)) (Int.neg_nonneg_of_nonpos (hc 0))
    have h2 := view_below i xs (fun c => C (c + 1)) (fun x h => hx x (.tail _ h)) fun c => hc (c + 1)
    rw [Int.mul_neg] at h1
    show x * C 0 i + view _ xs i ≤ 0
    omega

/-- The numbers of the names at `Y / h`, times `h`: an unknown's row `0 ≤ y` gives `-Y`, and a fact what its left side is. -/
def sides (n : Nat) (Y : Nat → Int) (h : Int) (facts : List (Src × Row)) (s : Src) : Int := match (facts.find? (·.1 == s)), s with
  | some x, _ => side Y h x.2
  | none, .unknown j => if j < n then -Y j else 0
  | none, _ => 0

theorem side_unit (Y : Nat → Int) (h : Int) {j : Nat} (hj : j < n) : side Y h (Cleap.Bridge.AbsCases.unit n j (-1), 0) = -Y j := by
  have key : ∀ (n j : Nat) (C : Nat → Vec), j < n → view C (Cleap.Bridge.AbsCases.unit n j (-1)) 0 = -C j 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ h => nomatch h
    | succ n ih =>
      intro j C hj
      cases j with
      | zero =>
        show -1 * C 0 0 + view (fun c => C (c + 1)) (List.replicate n 0) 0 = -C 0 0
        rw [view_zeros 0 _ _ fun x hx => List.eq_of_mem_replicate hx]; omega
      | succ j =>
        show 0 * C 0 0 + view (fun c => C (c + 1)) (Cleap.Bridge.AbsCases.unit n j (-1)) 0 = _
        rw [ih j _ (Nat.lt_of_succ_lt_succ hj), Int.zero_mul, Int.zero_add]
  show 0 * h + view (fun c => place Y h (c + 1)) _ 0 = _
  rw [key n j _ hj, Int.zero_mul, Int.zero_add]; rfl

/-- **The first table is true at every numbers for the unknowns.** -/
theorem start_at {st : State} (told : Told n gs st) (Y : Nat → Int) (h : Int) : At (sides n Y h st.facts) h (M30Bound.start n st.facts) := by
  have named : ∀ x ∈ st.facts, sides n Y h st.facts x.1 = side Y h x.2 := fun x hx => by
    unfold sides
    cases e : st.facts.find? (·.1 == x.1) with
    | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp e x hx)
    | some x' =>
      have ho : x'.1 = x.1 := beq_iff_eq.mp (List.find?_some (p := fun y : Src × Row => y.1 == x.1) e)
      have h1 := told.facts x' (List.mem_of_find?_eq_some e)
      rw [ho, told.facts x hx] at h1
      show side Y h x'.2 = _
      rw [Except.ok.inj h1]
  have free : ∀ j, j < n → sides n Y h st.facts (.unknown j) = -Y j := fun j hj => by
    cases e : st.facts.find? (·.1 == .unknown j) with
    | none => unfold sides; rw [e]; exact ite_eq_left hj
    | some x =>
      have ho : x.1 = .unknown j := beq_iff_eq.mp (List.find?_some (p := fun y : Src × Row => y.1 == .unknown j) e)
      have hx := List.mem_of_find?_eq_some e
      have h1 := told.facts x hx
      rw [ho, say_unknown hj] at h1
      rw [← ho, named x hx, ← Except.ok.inj h1]; exact side_unit Y h hj
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have hn : x.2.1.length = n := told.even.facts _ hx
  have e := view_neg 0 x.2.1 (fun c => place Y h (c + 1)) (fun c => level (sides n Y h st.facts) h ((List.range n).map .unknown) (c + 1)) fun c hc => by
    show (((List.range n).map .unknown).map (sides n Y h st.facts)).getD c 0 = -Y c
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range (hn ▸ hc)]
    exact free c (hn ▸ hc)
  show 1 * sides n Y h st.facts x.1 + (-x.2.2 * h + view (fun c => level (sides n Y h st.facts) h ((List.range n).map .unknown) (c + 1)) x.2.1 0) = 0
  rw [e, named x hx, Int.neg_mul]
  show 1 * (x.2.2 * h + view (fun c => place Y h (c + 1)) x.2.1 0) + _ = 0
  omega

/-- **Where a round ends in a contradiction, no fractions satisfy its facts.** The row that shows it has a constant below 0 and nothing that could lift it. -/
theorem clash_against {st : State} (told : Told n gs st) {fuel k : Nat} {u : Tab} {r : Eqn} (e : (M30Bound.start n st.facts).settle fuel = (.clash u r, k)) : Against (st.facts.map (·.2)) := by
  intro Y h hh hY hf
  have low : ∀ s, sides n Y h st.facts s ≤ 0 := fun s => by
    unfold sides
    split
    · next x e => exact hf _ (List.mem_map_of_mem (List.mem_of_find?_eq_some e))
    · split
      · exact Int.neg_nonpos_of_nonneg (hY _)
      · exact Int.le_refl 0
    · exact Int.le_refl 0
  obtain ⟨⟨g, a⟩, hr, neg, none⟩ := settle_clash (P := fun t => Good t ∧ At (sides n Y h st.facts) h t) (fun t p q ⟨g, a⟩ hp nz => ⟨g.pivot hp nz, a.forth g hp nz⟩) fuel
    ⟨start_good told.even.facts, start_at told Y h⟩ e
  have h1 : u.den * sides n Y h st.facts r.owner + (r.const * h + view (fun c => level (sides n Y h st.facts) h u.columns (c + 1)) r.entries 0) = 0 := a r hr
  have h2 := view_below 0 r.entries (fun c => level (sides n Y h st.facts) h u.columns (c + 1)) (enters_none (g.wide r hr) none) fun c => by
    show (u.columns.map (sides n Y h st.facts)).getD c 0 ≤ 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases u.columns[c]? with
    | none => exact Int.le_refl 0
    | some s => exact low s
  have h3 := Int.mul_nonneg (Int.le_of_lt g.pos) (Int.neg_nonneg_of_nonpos (low r.owner))
  have h4 := Int.mul_pos (Int.neg_pos_of_neg neg) hh
  rw [Int.mul_neg] at h3
  rw [Int.neg_mul] at h4
  omega

/-! ## More facts -/

theorem side_mono {Y : Nat → Int} {h : Int} (hh : 0 < h) (hY : ∀ j, 0 ≤ Y j) {r r' : Row} (hl : r.1.length = r'.1.length) (i : implied r r' = true) : side Y h r ≤ side Y h r' := by
  have h1 := Bool.and_eq_true_iff.mp i
  have key : ∀ (xs ys : List Int) (C : Nat → Vec), xs.length = ys.length → (∀ c, 0 ≤ C c 0) → ((xs.zip ys).all fun (a, b) => a ≤ b) = true → view C xs 0 ≤ view C ys 0 := by
    intro xs
    induction xs with
    | nil => intro ys C hl _ _; cases ys with | nil => exact Int.le_refl _ | cons => cases hl
    | cons x xs ih =>
      intro ys C hl hC ha
      cases ys with
      | nil => cases hl
      | cons y ys =>
        have ha := Bool.and_eq_true_iff.mp ha
        have := Int.mul_le_mul_of_nonneg_right (of_decide_eq_true ha.1) (hC 0)
        have := ih ys (fun c => C (c + 1)) (Nat.succ.inj hl) (fun c => hC (c + 1)) ha.2
        show x * C 0 0 + view _ xs 0 ≤ y * C 0 0 + view _ ys 0
        omega
  have h2 := key r.1 r'.1 (fun c => place Y h (c + 1)) hl hY h1.2
  have h3 := Int.mul_le_mul_of_nonneg_right (of_decide_eq_true h1.1) (Int.le_of_lt hh)
  show r.2 * h + view (fun c => place Y h (c + 1)) r.1 0 ≤ r'.2 * h + view (fun c => place Y h (c + 1)) r'.1 0
  omega

/-- **What contradicts itself does so with stronger facts too**, and with any others beside them. -/
theorem _root_.Cleap.Bridge.M162Corner.Against.over {fs fs' : List (Src × Row)} (a : Against (fs.map (·.2))) (h1 : ∀ x ∈ fs, x.2.1.length = n) (h2 : ∀ x ∈ fs', x.2.1.length = n)
    (o : M80Search.Over fs fs') : Against (fs'.map (·.2)) := fun Y h hh hY hf => a Y h hh hY fun r hr => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨x', hx', i⟩ := o x hx
  exact Int.le_trans (side_mono hh hY ((h1 x hx).trans (h2 x' hx').symm) i) (hf _ (List.mem_map_of_mem hx'))

/-- **A round that has the facts of a contradiction never reaches a corner**, whatever other facts it has and in whatever order. So it finds a contradiction itself, or a limit stops it. -/
theorem clash_kept {st st' : State} (told : Told n gs st) (told' : Told n gs st') (o : M80Search.Over st.facts st'.facts) {fuel k : Nat} {u : Tab} {r : Eqn}
    (e : (M30Bound.start n st.facts).settle fuel = (.clash u r, k)) {fuel' k' : Nat} {u' : Tab} : (M30Bound.start n st'.facts).settle fuel' ≠ (.reached u', k') :=
  no_corner told' ((clash_against told e).over told.even.facts told'.even.facts o)

end Cleap.Bridge.M162Clash
