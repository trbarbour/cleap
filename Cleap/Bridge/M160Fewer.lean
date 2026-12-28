import Cleap.Bridge.M125Lazy

/-!
# Cleap.Bridge.M160Fewer: the named rows alone show the contradiction again (step M160, an experiment)

doc/TASK-LEAN-AFTER-1201.md M160; doc/reports/REPORT-M160.md. Step M109 names the rows behind a contradiction of step M53. **Here the same search, on these rows alone, shows a contradiction again.** So the names are enough
to find a derivation again, and nothing else has to be kept. No rule of the library and no table reads this module.

* `Like`: two rows that are the same up to positive factors. The search on fewer rows takes unknowns out with smaller common multiples, so its rows are like the ones of the search on all rows, not equal to them.
  `cut_like`, `join_like`: this stays so through a link, also for a condition on remainders.
* `Some_`: a list with some of the things of another one, in their order. `needs_fewer`: what a link leaves of fewer rows is some of what it leaves of all. `need_copy`: what comes from the named rows is there.
* `go_never`: a row that can't hold is still one at the end, whatever is taken out. The search on fewer rows can meet one earlier.
* `go_fewer`, **`named_show`**: the search on the named rows, in the order in which they stand, shows a contradiction with the same limit and the same order of unknowns.
-/

namespace Cleap.Bridge.M160Fewer

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box (Row)
open Cleap.Bridge.M29Range (Parts without)
open Cleap.Bridge.M35Chain (leaves without_idxOf)
open Cleap.Bridge.M36Even (Need join even ceil needs)
open Cleap.Bridge.M44Scale (scale scaleRow factor common common_pos dvd_common cAt_scale Left takeOutAny takeOutAny_ok takeOutAny_total)
open Cleap.Bridge.M53Mixed (Chain Outcome run go step resultOf rowsOnly rowsOnly_some rowsOnly_none needs_length)
open Cleap.Bridge.M88Plan (cut coef split_entries scaled_sign distinct mem_distinct)
open Cleap.Bridge.M89Stop (never never_iff)
open Cleap.Bridge.M109Parents (firstRow refused at_first first_none chosen mem_chosen support columns back)
open Cleap.Bridge.M125Lazy (shows shows_eq)

/-! ## Fewer things, each one like its original -/

/-- `as` has some of the things in `bs`, in their order, and each one is related to its original. -/
inductive Some_ {α β : Type} (P : α → β → Prop) : List α → List β → Prop where
  | nil : Some_ P [] []
  | skip {as : List α} {bs : List β} (b : β) (h : Some_ P as bs) : Some_ P as (b :: bs)
  | keep {a : α} {b : β} {as : List α} {bs : List β} (hp : P a b) (h : Some_ P as bs) : Some_ P (a :: as) (b :: bs)

namespace Some_

variable {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {as as' : List α} {bs bs' : List β}

theorem length (h : Some_ P as bs) : as.length ≤ bs.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | skip _ _ ih => exact Nat.le_succ_of_le ih
  | keep _ _ ih => exact Nat.succ_le_succ ih

theorem empty : ∀ bs : List β, Some_ P [] bs
  | [] => .nil
  | b :: bs => .skip b (empty bs)

theorem append (h : Some_ P as bs) (h' : Some_ P as' bs') : Some_ P (as ++ as') (bs ++ bs') := by
  induction h with
  | nil => exact h'
  | skip b _ ih => exact .skip b ih
  | keep hp _ ih => exact .keep hp ih

theorem map {f : α → γ} {g : β → δ} (h : Some_ P as bs) (hf : ∀ a b, b ∈ bs → P a b → Q (f a) (g b)) : Some_ Q (as.map f) (bs.map g) := by
  induction h with
  | nil => exact .nil
  | skip b _ ih => exact .skip _ (ih fun a b hb => hf a b (.tail _ hb))
  | keep hp _ ih => exact .keep (hf _ _ (.head _) hp) (ih fun a b hb => hf a b (.tail _ hb))

theorem filter {p : α → Bool} {q : β → Bool} (h : Some_ P as bs) (hf : ∀ a b, P a b → p a = q b) : Some_ P (as.filter p) (bs.filter q) := by
  induction h with
  | nil => exact .nil
  | skip b _ ih =>
    rw [List.filter_cons]
    split
    · exact .skip b ih
    · exact ih
  | keep hp _ ih =>
    rw [List.filter_cons, List.filter_cons, hf _ _ hp]
    split
    · exact .keep hp ih
    · exact ih

theorem flatMap {f : α → List γ} {g : β → List δ} (h : Some_ P as bs) (hf : ∀ a b, P a b → Some_ Q (f a) (g b)) : Some_ Q (as.flatMap f) (bs.flatMap g) := by
  induction h with
  | nil => exact .nil
  | skip b _ ih => rw [List.flatMap_cons]; exact (empty (g b)).append ih
  | keep hp _ ih => rw [List.flatMap_cons, List.flatMap_cons]; exact (hf _ _ hp).append ih

end Some_

/-! ## Rows with proportional numbers -/

/-- The numbers of both rows are proportional, with positive factors. -/
def Like (r s : Row) : Prop := ∃ f g : Nat, 0 < f ∧ 0 < g ∧ scale f r = scale g s

theorem Like.refl (r : Row) : Like r r := ⟨1, 1, Nat.one_pos, Nat.one_pos, rfl⟩

/-- **Proportional rows can't hold together.** -/
theorem Like.never {r s : Row} (h : Like r s) : never r = never s := by
  obtain ⟨f, g, hf, hg, e⟩ := h
  refine Bool.eq_iff_iff.mpr ?_
  rw [never_iff, never_iff]
  exact forall_congr' fun y => not_congr ((M44Scale.scale_iff hf r y).symm.trans ((by rw [e] : _ ↔ _).trans (M44Scale.scale_iff hg s y)))

theorem Like.at_ {r s : Row} {f g : Nat} (e : scale f r = scale g s) (i : Nat) : (f : Int) * cAt r.1 i = g * cAt s.1 i := by
  rw [← cAt_scale, ← cAt_scale]
  exact congrArg (fun r : Row => cAt r.1 i) e

theorem sign_of {f g : Nat} (hf : 0 < f) (hg : 0 < g) {x y : Int} (e : (f : Int) * x = g * y) : (x = 0 ↔ y = 0) ∧ (x < 0 ↔ y < 0) ∧ (0 < x ↔ 0 < y) := by
  have hf : (0 : Int) < f := Int.natCast_pos.mpr hf
  have hg : (0 : Int) < g := Int.natCast_pos.mpr hg
  rcases Int.lt_trichotomy x 0 with h | h | h <;> rcases Int.lt_trichotomy y 0 with h' | h' | h'
  · exact ⟨iff_of_false (by omega) (by omega), iff_of_true h h', iff_of_false (by omega) (by omega)⟩
  · have := Int.mul_neg_of_pos_of_neg hf h; rw [e, h', Int.mul_zero] at this; exfalso; omega
  · have := Int.mul_neg_of_pos_of_neg hf h; have := Int.mul_pos hg h'; exfalso; omega
  · have := Int.mul_neg_of_pos_of_neg hg h'; rw [← e, h, Int.mul_zero] at this; exfalso; omega
  · exact ⟨iff_of_true h h', iff_of_false (by omega) (by omega), iff_of_false (by omega) (by omega)⟩
  · have := Int.mul_pos hg h'; rw [← e, h, Int.mul_zero] at this; exfalso; omega
  · have := Int.mul_neg_of_pos_of_neg hg h'; have := Int.mul_pos hf h; exfalso; omega
  · have := Int.mul_pos hf h; rw [e, h', Int.mul_zero] at this; exfalso; omega
  · exact ⟨iff_of_false (by omega) (by omega), iff_of_false (by omega) (by omega), iff_of_true h h'⟩

theorem scale_scale (a b : Nat) (r : Row) : scale a (scale b r) = scale (a * b) r := by
  unfold scale
  rw [List.map_map]
  exact Prod.ext (List.map_congr_left fun c _ => by show (a : Int) * (b * c) = _; rw [Int.natCast_mul, Int.mul_assoc]) (by show (a : Int) * (b * r.2) = _; rw [Int.natCast_mul, Int.mul_assoc])

theorem cut_scale (a d i : Nat) (r : Row) : scale a (cut d i r) = (without i (scale a (scaleRow d i r)).1, (scale a (scaleRow d i r)).2) := by
  unfold cut scale
  dsimp only
  rw [M35Chain.without_map]

/-- **After a link**, rows with the unknown are proportional by the two magnitudes, all in the same way. -/
theorem cut_like {d e i : Nat} (hd : 0 < d) (he : 0 < e) {r s : Row} (h : Like r s) (h1 : (cAt r.1 i).natAbs ∣ d) (h2 : (cAt s.1 i).natAbs ∣ e) (h0 : cAt r.1 i ≠ 0) :
    scale e (cut d i r) = scale d (cut e i s) := by
  obtain ⟨f, g, hf, hg, eq⟩ := h
  have hs : cAt s.1 i ≠ 0 := fun h => h0 ((sign_of hf hg (Like.at_ eq i)).1.mpr h)
  rw [cut_scale, cut_scale]
  refine congrArg (fun r : Row => (without i r.1, r.2)) ?_
  -- `f |a| = g |b|`, and the factors are `d / |a|` and `e / |b|`
  have hab : f * (cAt r.1 i).natAbs = g * (cAt s.1 i).natAbs := by
    have := congrArg Int.natAbs (Like.at_ eq i)
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
  have ha := Int.natAbs_pos.mpr h0
  have hb := Int.natAbs_pos.mpr hs
  unfold scaleRow factor
  rw [ite_eq_right h0, ite_eq_right hs, scale_scale, scale_scale]
  generalize (cAt r.1 i).natAbs = a at *
  generalize (cAt s.1 i).natAbs = b at *
  obtain ⟨x, rfl⟩ := h1
  obtain ⟨y, rfl⟩ := h2
  rw [Nat.mul_div_cancel_left _ ha, Nat.mul_div_cancel_left _ hb]
  -- `b y x r = a x y s`, since `f a = g b` and `f r = g s`
  have cancel : ∀ {u v : Int}, (f : Int) * u = g * v → ((b * y * x : Nat) : Int) * u = ((a * x * y : Nat) : Int) * v := fun {u v} huv => by
    refine Int.eq_of_mul_eq_mul_left (a := (f : Int)) (by omega) ?_
    have hab' : (f : Int) * a = g * b := by exact_mod_cast hab
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    calc (f : Int) * (b * y * x * u) = b * y * x * (f * u) := by ac_rfl
      _ = b * y * x * (g * v) := by rw [huv]
      _ = g * b * (x * y * v) := by ac_rfl
      _ = f * a * (x * y * v) := by rw [hab']
      _ = f * (a * x * y * v) := by ac_rfl
  have hl : r.1.length = s.1.length := by
    have := congrArg (fun r : Row => r.1.length) eq
    exact (List.length_map _).symm.trans (this.trans (List.length_map _))
  unfold scale at eq ⊢
  obtain ⟨e1, e2⟩ := Prod.mk.inj eq
  refine Prod.ext ?_ (cancel e2)
  refine List.ext_getElem (by rw [List.length_map, List.length_map]; exact hl) fun j hj hj' => ?_
  rw [List.getElem_map, List.getElem_map]
  refine cancel ?_
  have := congrArg (·[j]?) e1
  rw [List.length_map] at hj hj'
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at this
  exact Option.some.inj this

/-- Rows without the unknown stay as they are. -/
theorem free_like {d e i : Nat} {r s : Row} (h : Like r s) (h0 : cAt r.1 i = 0) : Like (cut d i r) (cut e i s) := by
  obtain ⟨f, g, hf, hg, eq⟩ := h
  refine ⟨f, g, hf, hg, ?_⟩
  have hs := (sign_of hf hg (Like.at_ eq i)).1.mp h0
  rw [cut_scale, cut_scale]
  refine congrArg (fun r : Row => (without i r.1, r.2)) ?_
  unfold scaleRow factor
  rw [ite_eq_left h0, ite_eq_left hs, M44Scale.scale_one, M44Scale.scale_one, eq]

/-! ## What a link leaves -/

/-- Rows that are proportional, or conditions on remainders both. -/
def LikeNeed : Need → Need → Prop
  | .row r, .row s => Like r s
  | .parity .., .parity .. => True
  | _, _ => False

theorem even_like {d e : Nat} (hd : 0 < d) (he : 0 < e) {r s : Row} (h : scale e r = scale d s) : even d r = even e s := by
  have hd : (0 : Int) < d := Int.natCast_pos.mpr hd
  have he : (0 : Int) < e := Int.natCast_pos.mpr he
  have key : ∀ {u v : Int}, (e : Int) * u = d * v → (u % (d : Int) == 0) = (v % (e : Int) == 0) := fun {u v} h => by
    refine Bool.eq_iff_iff.mpr ?_
    rw [beq_iff_eq, beq_iff_eq]
    constructor
    · intro hu
      obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero hu
      refine Int.emod_eq_zero_of_dvd ⟨t, Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd) ?_⟩
      rw [← h]; ac_rfl
    · intro hv
      obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero hv
      refine Int.emod_eq_zero_of_dvd ⟨t, Int.eq_of_mul_eq_mul_left (Int.ne_of_gt he) ?_⟩
      rw [h]; ac_rfl
  unfold even
  obtain ⟨xs, a⟩ := r
  obtain ⟨ys, b⟩ := s
  replace h : xs.map ((e : Int) * ·) = ys.map ((d : Int) * ·) := (Prod.mk.inj h).1
  dsimp only
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih => cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨h1, h2⟩ := List.cons.inj h
      rw [List.all_cons, List.all_cons, key h1, ih ys h2]

theorem ceil_like {d e : Nat} (hd : 0 < d) (he : 0 < e) {u v : Int} (h : (e : Int) * u = d * v) : ceil d u = ceil e v := by
  unfold ceil
  have hd : (0 : Int) < d := Int.natCast_pos.mpr hd
  have he : (0 : Int) < e := Int.natCast_pos.mpr he
  have h1 : -u / (d : Int) = (e * -u) / (e * d) := (Int.mul_ediv_mul_of_pos _ _ he).symm
  have h2 : -v / (e : Int) = (d * -v) / (d * e) := (Int.mul_ediv_mul_of_pos _ _ hd).symm
  rw [h1, h2, Int.mul_neg, Int.mul_neg, h, Int.mul_comm (e : Int) d]

theorem plus_like {a b : Int} : ∀ {xs ys us vs : List Int}, xs.map (a * ·) = us.map (b * ·) → ys.map (a * ·) = vs.map (b * ·) →
    (M29Range.plus xs ys).map (a * ·) = (M29Range.plus us vs).map (b * ·) := by
  intro xs ys us vs h h'
  have key : ∀ (c : Int) (xs ys : List Int), (M29Range.plus xs ys).map (c * ·) = M29Range.plus (xs.map (c * ·)) (ys.map (c * ·)) := fun c xs => by
    induction xs with
    | nil => intro ys; cases ys <;> rfl
    | cons x xs ih => intro ys; cases ys with
      | nil => rfl
      | cons y ys =>
        show c * (x + y) :: _ = (c * x + c * y) :: _
        rw [Int.mul_add]; exact congrArg _ (ih ys)
  rw [key, key, h, h']

theorem join_like {d e : Nat} (hd : 0 < d) (he : 0 < e) {l u l' u' : Row} (h1 : scale e l = scale d l') (h2 : scale e u = scale d u') : LikeNeed (join d l u) (join e l' u') := by
  have hl := (Prod.mk.inj h1).2
  have hu := (Prod.mk.inj h2).2
  have cl := (Prod.mk.inj h1).1
  have cu := (Prod.mk.inj h2).1
  unfold join
  rw [even_like hd he h1, even_like hd he h2]
  split
  · refine ⟨e, d, he, hd, Prod.ext (plus_like cl cu) ?_⟩
    show (e : Int) * (d * ceil d l.2 + u.2) = d * (e * ceil e l'.2 + u'.2)
    rw [ceil_like hd he hl, Int.mul_add, Int.mul_add, hu]
    congr 1; ac_rfl
  · split
    · refine ⟨e, d, he, hd, Prod.ext (plus_like cl cu) ?_⟩
      show (e : Int) * (l.2 + d * ceil d u.2) = d * (l'.2 + e * ceil e u'.2)
      rw [ceil_like hd he hu, Int.mul_add, Int.mul_add, hl]
      congr 1; ac_rfl
    · trivial

variable {n limit i : Nat} {order : List Nat} {rows fewer : List Row}

/-- What step M44 leaves, by the sign of the unknown. -/
theorem parts_of {l : Left} (h : takeOutAny n i rows = .ok l) : 0 < l.magnitude ∧ (∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ l.magnitude) ∧
    l.parts.free = (rows.filter fun r => decide (cAt r.1 i = 0)).map (cut l.magnitude i) ∧
    l.parts.lowers = (rows.filter fun r => decide (cAt r.1 i < 0)).map (cut l.magnitude i) ∧
    l.parts.uppers = (rows.filter fun r => decide (0 < cAt r.1 i)).map (cut l.magnitude i) := by
  obtain ⟨hd, -, hs⟩ := takeOutAny_ok h
  rw [← hd] at hs
  have hp : 0 < l.magnitude := hd ▸ common_pos i rows
  have hdv : ∀ r ∈ rows, cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ l.magnitude := hd ▸ dvd_common
  obtain ⟨h1, h2, h3⟩ := split_entries (k := 0) hp hdv hs
  have key : ∀ (p : Row → Bool) (rows : List Row) (k : Nat), ((rows.zipIdx k).filter fun x => p x.1).map (fun x => cut l.magnitude i x.1) = (rows.filter p).map (cut l.magnitude i) := fun p rows => by
    induction rows with
    | nil => exact fun _ => rfl
    | cons r rows ih =>
      intro k
      rw [List.zipIdx_cons, List.filter_cons, List.filter_cons]
      dsimp only
      split
      · rw [List.map_cons, List.map_cons, ih]
      · exact ih _
  exact ⟨hp, hdv, h1.trans (key (fun r => decide (cAt r.1 i = 0)) rows 0), h2.trans (key (fun r => decide (cAt r.1 i < 0)) rows 0), h3.trans (key (fun r => decide (0 < cAt r.1 i)) rows 0)⟩

theorem mem_part {d : Nat} {p : Row → Bool} {s : Row} : s ∈ (rows.filter p).map (cut d i) ↔ ∃ r ∈ rows, p r = true ∧ cut d i r = s := by
  rw [List.mem_map]
  exact ⟨fun ⟨r, h, e⟩ => ⟨r, (List.mem_filter.mp h).1, (List.mem_filter.mp h).2, e⟩, fun ⟨r, h1, h2, e⟩ => ⟨r, List.mem_filter.mpr ⟨h1, h2⟩, e⟩⟩

theorem Like.sign {r s : Row} (h : Like r s) (i : Nat) : (cAt r.1 i = 0 ↔ cAt s.1 i = 0) ∧ (cAt r.1 i < 0 ↔ cAt s.1 i < 0) ∧ (0 < cAt r.1 i ↔ 0 < cAt s.1 i) :=
  let ⟨_, _, hf, hg, e⟩ := h
  sign_of hf hg (Like.at_ e i)

/-- **Fewer rows leave fewer needs**, each one like its original. -/
theorem needs_fewer {l l' : Left} (h : takeOutAny n i rows = .ok l) (h' : takeOutAny n i fewer = .ok l') (hs : Some_ Like fewer rows) : Some_ LikeNeed l'.needs l.needs := by
  obtain ⟨hp, hd, h1, h2, h3⟩ := parts_of h
  obtain ⟨hp', hd', h1', h2', h3'⟩ := parts_of h'
  -- the divisibility goes along with each row
  have hs : Some_ (fun r s => Like r s ∧ (cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ l'.magnitude) ∧ (cAt s.1 i ≠ 0 → (cAt s.1 i).natAbs ∣ l.magnitude)) fewer rows := by
    clear h h' h1 h2 h3 h1' h2' h3'
    induction hs with
    | nil => exact .nil
    | skip b _ ih => exact .skip b (ih (fun r hr => hd r (.tail _ hr)) hd')
    | keep hl _ ih => exact .keep ⟨hl, hd' _ (.head _), hd _ (.head _)⟩ (ih (fun r hr => hd r (.tail _ hr)) fun r hr => hd' r (.tail _ hr))
  have sg : ∀ {p q : Row → Bool}, (∀ r s, Like r s → p r = q s) → ∀ r s, (Like r s ∧ (cAt r.1 i ≠ 0 → (cAt r.1 i).natAbs ∣ l'.magnitude) ∧ (cAt s.1 i ≠ 0 → (cAt s.1 i).natAbs ∣ l.magnitude)) → p r = q s :=
    fun h r s hh => h r s hh.1
  have f0 := hs.filter (p := fun r => decide (cAt r.1 i = 0)) (q := fun r => decide (cAt r.1 i = 0)) (sg fun r s h => decide_eq_decide.mpr (h.sign i).1)
  have f1 := hs.filter (p := fun r => decide (cAt r.1 i < 0)) (q := fun r => decide (cAt r.1 i < 0)) (sg fun r s h => decide_eq_decide.mpr (h.sign i).2.1)
  have f2 := hs.filter (p := fun r => decide (0 < cAt r.1 i)) (q := fun r => decide (0 < cAt r.1 i)) (sg fun r s h => decide_eq_decide.mpr (h.sign i).2.2)
  have g0 : Some_ Like l'.parts.free l.parts.free := by
    rw [h1, h1']; exact f0.map fun r s hs h => free_like h.1 ((h.1.sign i).1.mpr (of_decide_eq_true (List.mem_filter.mp hs).2))
  have g1 : Some_ (fun r s => scale l.magnitude r = scale l'.magnitude s) l'.parts.lowers l.parts.lowers := by
    rw [h2, h2']; exact f1.map fun r s hs h => by
      have hn : cAt s.1 i < 0 := of_decide_eq_true (List.mem_filter.mp hs).2
      have hr := (h.1.sign i).2.1.mpr hn
      exact cut_like hp' hp h.1 (h.2.1 (Int.ne_of_lt hr)) (h.2.2 (Int.ne_of_lt hn)) (Int.ne_of_lt hr)
  have g2 : Some_ (fun r s => scale l.magnitude r = scale l'.magnitude s) l'.parts.uppers l.parts.uppers := by
    rw [h3, h3']; exact f2.map fun r s hs h => by
      have hn : 0 < cAt s.1 i := of_decide_eq_true (List.mem_filter.mp hs).2
      have hr := (h.1.sign i).2.2.mpr hn
      exact cut_like hp' hp h.1 (h.2.1 (Int.ne_of_gt hr)) (h.2.2 (Int.ne_of_gt hn)) (Int.ne_of_gt hr)
  unfold Left.needs needs
  have g2' : Some_ Like l'.parts.uppers l.parts.uppers := by
    have := g2.map (Q := Like) (f := id) (g := id) fun r s _ h => ⟨_, _, hp, hp', h⟩
    rwa [List.map_id, List.map_id] at this
  refine (Some_.map (Q := LikeNeed) (f := .row) (g := .row) (g0.append g2') fun _ _ _ h => h).append ?_
  exact g1.flatMap fun r s h => g2.map fun u v _ h' => join_like hp' hp h h'

/-- **A need has a copy where its parents have one.** -/
theorem need_copy {l l' : Left} (h : takeOutAny n i rows = .ok l) (h' : takeOutAny n i fewer = .ok l') {k : Nat} {q : Need} (hq : l.needs[k]? = some q)
    (hc : ∀ r ∈ chosen ((columns i rows).parents k) rows, ∃ s ∈ fewer, Like s r) : ∃ q' ∈ l'.needs, LikeNeed q' q := by
  obtain ⟨hp, hdv, -, -, -⟩ := parts_of h
  obtain ⟨hp', hdv', f1, f2, f3⟩ := parts_of h'
  obtain ⟨hd, -, hs⟩ := takeOutAny_ok h
  rw [← hd] at hs
  obtain ⟨h1, h2, h3⟩ := split_entries (k := 0) hp hdv hs
  -- the row with this number among those of one kind, as in step M109
  have at_ : ∀ {p : M88Plan.Entry → Bool} {j : Nat} {s : Row}, ((rows.zipIdx.filter p).map fun x => cut l.magnitude i x.1)[j]? = some s →
      ∃ a r, ((rows.zipIdx.filter p).map (·.2))[j]? = some a ∧ rows[a]? = some r ∧ p (r, a) = true ∧ s = cut l.magnitude i r := fun {p j s} hj => by
    rw [List.getElem?_map] at hj
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨m1, m2⟩ := List.mem_filter.mp (List.mem_of_getElem? hx)
    exact ⟨x.2, x.1, by rw [List.getElem?_map, hx]; rfl, List.mem_zipIdx_iff_getElem?.mp m1, m2, rfl⟩
  have hc : ∀ a ∈ (columns i rows).parents k, ∀ r, rows[a]? = some r → ∃ s ∈ fewer, Like s r := fun a ha r hr => hc r (mem_chosen.mpr ⟨a, ha, hr⟩)
  have lenF : (columns i rows).free.length = l.parts.free.length := by rw [h1]; unfold columns; rw [List.length_map, List.length_map]
  have lenU : (columns i rows).uppers.length = l.parts.uppers.length := by rw [h3]; unfold columns; rw [List.length_map, List.length_map]
  -- a copy of a bound, among those of the same kind
  have low : ∀ {r t : Row}, r ∈ rows → t ∈ fewer → Like t r → cAt r.1 i < 0 → cut l'.magnitude i t ∈ l'.parts.lowers ∧ scale l.magnitude (cut l'.magnitude i t) = scale l'.magnitude (cut l.magnitude i r) :=
    fun hr ht hl hn => by
      have hm := (hl.sign i).2.1.mpr hn
      exact ⟨f2 ▸ mem_part.mpr ⟨_, ht, decide_eq_true hm, rfl⟩, cut_like hp' hp hl (hdv' _ ht (Int.ne_of_lt hm)) (hdv _ hr (Int.ne_of_lt hn)) (Int.ne_of_lt hm)⟩
  have upp : ∀ {r t : Row}, r ∈ rows → t ∈ fewer → Like t r → 0 < cAt r.1 i → cut l'.magnitude i t ∈ l'.parts.uppers ∧ scale l.magnitude (cut l'.magnitude i t) = scale l'.magnitude (cut l.magnitude i r) :=
    fun hr ht hl hn => by
      have hm := (hl.sign i).2.2.mpr hn
      exact ⟨f3 ▸ mem_part.mpr ⟨_, ht, decide_eq_true hm, rfl⟩, cut_like hp' hp hl (hdv' _ ht (Int.ne_of_gt hm)) (hdv _ hr (Int.ne_of_gt hn)) (Int.ne_of_gt hm)⟩
  unfold M109Parents.Columns.parents at hc
  dsimp only at hc
  rw [lenF, lenU] at hc
  unfold Left.needs needs at hq
  by_cases hk : k < l.parts.free.length
  · rw [ite_eq_left hk] at hc
    rw [List.getElem?_append_left (by rw [List.length_map, List.length_append]; omega), List.getElem?_map, List.getElem?_append_left hk] at hq
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hq
    rw [h1] at hs
    obtain ⟨a, r, ha, hr, h0, rfl⟩ := at_ hs
    obtain ⟨t, ht, hl⟩ := hc a (by unfold columns; dsimp only; rw [ha]; exact .head _) r hr
    have h0 := (hl.sign i).1.mpr (of_decide_eq_true h0)
    exact ⟨.row (cut l'.magnitude i t), List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (f1 ▸ mem_part.mpr ⟨t, ht, decide_eq_true h0, rfl⟩))), free_like hl h0⟩
  · rw [ite_eq_right hk] at hc
    have hk := Nat.not_lt.mp hk
    by_cases hu : k - l.parts.free.length < l.parts.uppers.length
    · rw [ite_eq_left hu] at hc
      rw [List.getElem?_append_left (by rw [List.length_map, List.length_append]; omega), List.getElem?_map, List.getElem?_append_right hk] at hq
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [h3] at hs
      obtain ⟨a, r, ha, hr, h0, rfl⟩ := at_ hs
      obtain ⟨t, ht, hl⟩ := hc a (by unfold columns; dsimp only; rw [ha]; exact .head _) r hr
      obtain ⟨m1, m2⟩ := upp (List.mem_of_getElem? hr) ht hl (of_decide_eq_true h0)
      exact ⟨.row (cut l'.magnitude i t), List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ m1)), _, _, hp, hp', m2⟩
    · rw [ite_eq_right hu] at hc
      have hu := Nat.not_lt.mp hu
      rw [List.getElem?_append_right (by rw [List.length_map, List.length_append]; omega), List.length_map, List.length_append, Nat.sub_add_eq] at hq
      obtain ⟨s, t, hs, ht, rfl⟩ := M109Parents.pair_at _ _ hq
      rw [h2] at hs
      conv at ht => lhs; rw [h3]
      obtain ⟨a, r, ha, hr, h0, rfl⟩ := at_ hs
      obtain ⟨b, r', hb, hr', h0', rfl⟩ := at_ ht
      rw [← h3] at hb
      obtain ⟨t, ht, hl⟩ := hc a (List.mem_append_left _ (by unfold columns; dsimp only; rw [ha]; exact .head _)) r hr
      obtain ⟨t', ht', hl'⟩ := hc b (List.mem_append_right _ (by unfold columns; dsimp only; rw [hb]; exact .head _)) r' hr'
      obtain ⟨m1, m2⟩ := low (List.mem_of_getElem? hr) ht hl (of_decide_eq_true h0)
      obtain ⟨m3, m4⟩ := upp (List.mem_of_getElem? hr') ht' hl' (of_decide_eq_true h0')
      exact ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, m1, List.mem_map_of_mem m3⟩), join_like hp' hp m2 m4⟩

/-! ## A row that can't hold stays -/

theorem mem_without {c : Int} : ∀ {i : Nat} {cs : List Int}, c ∈ without i cs → c ∈ cs
  | _, [], h => by cases ‹Nat› <;> cases h
  | 0, _ :: _, h => .tail _ h
  | i + 1, d :: cs, h => by
    rcases List.mem_cons.mp (show c ∈ d :: without i cs from h) with rfl | h
    · exact .head _
    · exact .tail _ (mem_without h)

theorem cut_never {l : Left} (h : takeOutAny n i rows = .ok l) {r : Row} (hr : r ∈ rows) (hn : never r = true) : ∃ q ∈ l.needs, refused q = true := by
  obtain ⟨hp, hd, h1, -, h3⟩ := parts_of h
  have hf := M44Scale.factor_pos hp (hd r hr)
  have hn := M89Stop.never_never.mp hn
  have hc : never (cut l.magnitude i r) = true := M89Stop.never_never.mpr ⟨fun c hc => by
      have hm : c ∈ (scaleRow l.magnitude i r).1 := mem_without hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hm
      exact Int.mul_nonneg (Int.natCast_nonneg _) (hn.1 c' hc'), Int.mul_pos (Int.natCast_pos.mpr hf) hn.2⟩
  refine ⟨.row (cut l.magnitude i r), ?_, hc⟩
  unfold Left.needs needs
  refine List.mem_append_left _ (List.mem_map_of_mem ?_)
  have h0 : 0 ≤ cAt r.1 i := by
    by_cases h0 : cAt r.1 i = 0
    · exact Int.le_of_eq h0.symm
    · exact hn.1 _ (M52Norm.cAt_mem h0)
  rcases Int.lt_or_eq_of_le h0 with h0 | h0
  · exact List.mem_append_right _ (h3 ▸ mem_part.mpr ⟨r, hr, decide_eq_true h0, rfl⟩)
  · exact List.mem_append_left _ (h1 ▸ mem_part.mpr ⟨r, hr, decide_eq_true h0.symm, rfl⟩)

theorem firstRow_some {out : List Row} {r : Row} (hr : r ∈ out) (hn : never r = true) : (firstRow out).isSome = true := by
  cases h : firstRow out with
  | some _ => rfl
  | none => rw [first_none h r hr] at hn; cases hn

theorem shows_cons {next : List Row} {x : Nat} {l : Left} {ok : takeOutAny (n + 1) i rows = .ok l} {hs : rowsOnly l.needs = some next} {o : Outcome n next} :
    shows (o.cons x i l ok hs) = shows o := by obtain ⟨_, fin, _, _⟩ := o; cases fin <;> rfl

theorem shows_out {o : Outcome n rows} {r : Row} (hr : r ∈ o.out) (hn : never r = true) : shows o = true := by unfold shows; rw [firstRow_some hr hn]; rfl

theorem mem_next {l : Left} {next : List Row} (hs : rowsOnly l.needs = some next) {r : Row} (h : Need.row r ∈ l.needs) : r ∈ next := by
  rw [rowsOnly_some hs] at h
  obtain ⟨s, hs, e⟩ := List.mem_map.mp h
  cases e; exact hs

/-- **A search never loses it.** -/
theorem go_never : ∀ (n : Nat) (names : List Nat) (hn : names.length = n) (order : List Nat) (rows : List Row), (∃ r ∈ rows, never r = true) → shows (go limit n names hn order rows) = true :=
  M53Mixed.go_induct (P := fun _ _ _ rows o => (∃ r ∈ rows, never r = true) → shows o = true)
    (fun _ ⟨_, hr, h⟩ => shows_out hr h) (fun _ _ ⟨_, hr, h⟩ => shows_out hr h) (fun _ _ _ _ ⟨_, hr, h⟩ => shows_out hr h) (fun _ _ _ _ _ ⟨_, hr, h⟩ => shows_out hr h)
    fun _ _ ok _ hs ih ⟨r, hr, h⟩ => by
      obtain ⟨q, hq, hc⟩ := cut_never ok hr h
      cases q with
      | parity _ _ => cases hc
      | row s => exact shows_cons.trans (ih ⟨s, mem_next hs hq, hc⟩)

/-! ## The search on fewer rows -/

theorem refused_like {q q' : Need} (h : LikeNeed q' q) (hr : refused q = true) : refused q' = true := by
  cases q with
  | parity _ _ => cases hr
  | row s => cases q' with
    | parity _ _ => cases h
    | row r => exact (Like.never h).trans hr

theorem rowsOnly_fewer {qs qs' : List Need} (h : Some_ LikeNeed qs' qs) : ∀ {next : List Row}, rowsOnly qs = some next → ∃ next', rowsOnly qs' = some next' ∧ Some_ Like next' next := by
  induction h with
  | nil => exact fun h => by cases h; exact ⟨[], rfl, .nil⟩
  | skip b _ ih =>
    intro next h
    cases b with
    | parity _ _ => cases h
    | row s =>
      obtain ⟨rs, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨next', h1, h2⟩ := ih hr
      exact ⟨next', h1, .skip s h2⟩
  | @keep q' b _ _ hp _ ih =>
    intro next h
    cases b with
    | parity _ _ => cases h
    | row s =>
      obtain ⟨rs, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨next', h1, h2⟩ := ih hr
      cases q' with
      | parity _ _ => cases hp
      | row r => exact ⟨r :: next', by unfold rowsOnly; rw [h1]; rfl, .keep hp h2⟩

/-- One step of the driver, if it shows what comes next, or a row that can't hold beside a condition on remainders. -/
theorem step_shows {x : Nat} {l : { l // takeOutAny (n + 1) i rows = .ok l }} {rest : (next : List Row) → Outcome n next} (hl : leaves l.1.parts ≤ limit)
    (h1 : ∀ next, rowsOnly l.1.needs = some next → shows (rest next) = true) (h2 : rowsOnly l.1.needs = none → ∃ q ∈ l.1.needs, refused q = true) : shows (step limit x i order l rest) = true := by
  unfold step
  rw [ite_eq_left hl]
  split
  · rename_i next hs; exact shows_cons.trans (h1 next hs)
  · rename_i hs
    obtain ⟨q, hq, hr⟩ := h2 hs
    have : (l.1.needs.findIdx? refused).isSome = true := by
      cases h : l.1.needs.findIdx? refused with
      | some _ => rfl
      | none => rw [first_none h q hq] at hr; cases hr
    show ((firstRow rows).isSome || (l.1.needs.findIdx? refused).isSome) = true
    rw [this, Bool.or_true]

/-- The rows that are named, one link earlier. -/
theorem support_cons {next : List Row} {x : Nat} {l : Left} {ok : takeOutAny (n + 1) i rows = .ok l} {hs : rowsOnly l.needs = some next} {o : Outcome n next} {s : M109Parents.Support (n + 1) rows}
    (h : support (o.cons x i l ok hs) = some s) : ∃ s', support o = some s' ∧ s.named = distinct (s'.named.flatMap (columns i rows).parents) := by
  obtain ⟨c, fin, taken, todo⟩ := o
  unfold Outcome.cons support at h
  unfold support
  dsimp only at h ⊢
  split at h
  · rename_i k hk
    cases h
    exact ⟨_, rfl, rfl⟩
  · cases fin with
    | residual a j l' ok' why =>
      dsimp only at h ⊢
      split at h
      · cases h; exact ⟨_, rfl, rfl⟩
      · cases h
    | complete => cases h
    | wide _ _ => cases h
    | absent _ => cases h

/-- What a search with no more links names, where one of its rows can't hold. -/
theorem out_copy {o : Outcome n rows} (hc : o.chain.magnitudes.length = 0) {k : Nat} (hk : firstRow o.out = some k) {s : M109Parents.Support n rows} (h : support o = some s) :
    ∃ r ∈ chosen s.named rows, never r = true := by
  obtain ⟨c, fin, taken, todo⟩ := o
  cases c with
  | take _ _ _ _ _ => cases hc
  | done =>
    unfold support at h
    split at h
    · rename_i k' hk'
      cases h
      obtain ⟨r, hr, hn⟩ := at_first hk'
      exact ⟨r, M109Parents.chosen_one hr, hn⟩
    · rename_i hk'
      exact nomatch hk.symm.trans hk'

/-- **If a search shows a contradiction, so does the same search on fewer rows**, as long as the rows behind it are among them, up to a positive factor. The limit can only help. -/
theorem go_fewer : ∀ (n : Nat) (names : List Nat) (hn : names.length = n) (order : List Nat) (rows : List Row), ∀ {fewer : List Row}, Some_ Like fewer rows →
    ∀ s, support (go limit n names hn order rows) = some s → (∀ r ∈ chosen s.named rows, ∃ t ∈ fewer, Like t r) → ∀ hn', shows (go limit n names hn' order fewer) = true := by
  refine M53Mixed.go_induct (limit := limit) (P := fun n names order rows o => ∀ {fewer : List Row}, Some_ Like fewer rows → ∀ s, support o = some s → (∀ r ∈ chosen s.named rows, ∃ t ∈ fewer, Like t r) →
    ∀ hn', shows (go limit n names hn' order fewer) = true) ?_ ?_ ?_ ?_ ?_
  -- a row that can't hold among those there are
  all_goals
    have now : ∀ {n : Nat} {names order : List Nat} {rows fewer : List Row} {o : Outcome n rows} {s : M109Parents.Support n rows}, o.chain.magnitudes.length = 0 → (firstRow o.out).isSome = true →
        support o = some s → (∀ r ∈ chosen s.named rows, ∃ t ∈ fewer, Like t r) → ∀ hn', shows (go limit n names hn' order fewer) = true := fun h0 hk h hc hn' => by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
      obtain ⟨r, hr, hv⟩ := out_copy h0 hk h
      obtain ⟨t, ht, hl⟩ := hc r hr
      exact go_never _ _ hn' _ _ ⟨t, ht, hl.never.trans hv⟩
    have ended : ∀ {n : Nat} {rows : List Row} {o : Outcome n rows} {s : M109Parents.Support n rows}, support o = some s → (∀ a j l ok why, o.fin ≠ .residual a j l ok why) → (firstRow o.out).isSome = true :=
      fun {_ _ o s} h hf => by
        have := (shows_eq o).trans (congrArg Option.isSome h)
        unfold shows at this
        split at this
        · rename_i e; exact absurd e (hf _ _ _ _ _)
        · rwa [Bool.or_false] at this
  · intro _ _ _ _ _ _ s h hc
    exact now rfl (ended h (by intro _ _ _ _ _ e; cases e)) h hc
  · intro _ _ _ _ _ _ _ _ _ s h hc
    exact now rfl (ended h (by intro _ _ _ _ _ e; cases e)) h hc
  · intro _ _ _ _ _ _ _ _ _ _ _ _ s h hc
    exact now rfl (ended h (by intro _ _ _ _ _ e; cases e)) h hc
  · intro n names x order rows l hn hx ok hl hs fewer hf s h hc hn'
    by_cases hk : (firstRow rows).isSome = true
    · exact now rfl hk h hc hn'
    · unfold go
      rw [dite_eq_left hx]
      suffices key : ∀ l', shows (step limit x (names.idxOf x) order l' (go limit n (names.erase x) (by have := without_idxOf x names hx; omega) order) : Outcome (n + 1) fewer) = true from key _
      intro l'
      have few := needs_fewer ok l'.2 hf
      -- the row beside a condition on remainders has a copy
      obtain ⟨q', hq', hr'⟩ : ∃ q ∈ l'.1.needs, refused q = true := by
        unfold support at h
        dsimp only at h
        split at h
        · rename_i k hk'; rw [hk'] at hk; exact absurd rfl hk
        · split at h
          · rename_i k hk'
            cases h
            obtain ⟨q, hq, hr⟩ := at_first hk'
            obtain ⟨q', hq', hlq⟩ := need_copy ok l'.2 hq fun r hr => hc r (by
              obtain ⟨a, ha, hr⟩ := mem_chosen.mp hr
              exact mem_chosen.mpr ⟨a, mem_distinct.mpr ha, hr⟩)
            exact ⟨q', hq', refused_like hlq hr⟩
          · cases h
      refine step_shows (Nat.le_trans ?_ hl) (fun next hnext => ?_) fun _ => ⟨q', hq', hr'⟩
      · rw [← needs_length l'.1.magnitude, ← needs_length l.magnitude]; exact few.length
      · cases q' with
        | parity _ _ => cases hr'
        | row r => exact go_never _ _ _ _ _ ⟨r, mem_next hnext hq', hr'⟩
  · intro n names x order rows l next o hn hx ok hl hs ih fewer hf s h hc hn'
    obtain ⟨s', h1, h2⟩ := support_cons h
    unfold go
    rw [dite_eq_left hx]
    suffices key : ∀ l', shows (step limit x (names.idxOf x) order l' (go limit n (names.erase x) (by have := without_idxOf x names hx; omega) order) : Outcome (n + 1) fewer) = true from key _
    intro l'
    have few := needs_fewer ok l'.2 hf
    obtain ⟨next', h3, h4⟩ := rowsOnly_fewer few hs
    refine step_shows (Nat.le_trans ?_ hl) (fun next'' hnext => ?_) fun e => nomatch h3.symm.trans e
    · rw [← needs_length l'.1.magnitude, ← needs_length l.magnitude]; exact few.length
    · cases h3.symm.trans hnext
      refine ih h4 s' h1 (fun r hr => ?_) _
      obtain ⟨k, hk, hr⟩ := mem_chosen.mp hr
      obtain ⟨q', hq', hlq⟩ := need_copy ok l'.2 (q := .row r) (k := k) (by rw [rowsOnly_some hs, List.getElem?_map, hr]; rfl) fun r hr => hc r (by
        obtain ⟨a, ha, hr⟩ := mem_chosen.mp hr
        exact mem_chosen.mpr ⟨a, h2 ▸ mem_distinct.mpr (List.mem_flatMap.mpr ⟨k, hk, ha⟩), hr⟩)
      cases q' with
      | parity _ _ => cases hlq
      | row t => exact ⟨t, mem_next h3 hq', hlq⟩

/-! ## The named rows -/

/-- The rows with these numbers and their numbers, in the order of the rows. -/
def inOrder (rows : List Row) (ks : List Nat) : List (Nat × Row) := (rows.zipIdx.filter fun x => decide (x.2 ∈ ks)).map fun x => (x.2, x.1)

theorem mem_inOrder {ks : List Nat} {p : Nat × Row} : p ∈ inOrder rows ks ↔ rows[p.1]? = some p.2 ∧ p.1 ∈ ks := by
  unfold inOrder
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    exact ⟨List.mem_zipIdx_iff_getElem?.mp h1, of_decide_eq_true h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(p.2, p.1), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr h1, decide_eq_true h2⟩, rfl⟩

theorem inOrder_some (ks : List Nat) : Some_ Like ((inOrder rows ks).map (·.2)) rows := by
  unfold inOrder
  rw [List.map_map]
  suffices h : ∀ (rows : List Row) (k : Nat), Some_ Like (((rows.zipIdx k).filter fun x => decide (x.2 ∈ ks)).map (·.1)) rows from h rows 0
  intro rows
  induction rows with
  | nil => exact fun _ => .nil
  | cons r rows ih =>
    intro k
    rw [List.zipIdx_cons, List.filter_cons]
    split
    · exact .keep (.refl r) (ih _)
    · exact .skip r (ih _)

/-- **The rows behind a contradiction show it by themselves**: the same search, on them alone, ends with a row that can't hold. -/
theorem named_show {s : M109Parents.Support n rows} (h : support (run limit n order rows) = some s) : shows (run limit n order ((inOrder rows s.named).map (·.2))) = true :=
  go_fewer n _ List.length_range order rows (inOrder_some _) s h (fun r hr => by
    obtain ⟨k, hk, hr⟩ := mem_chosen.mp hr
    exact ⟨r, List.mem_map.mpr ⟨(k, r), mem_inOrder.mpr ⟨hr, hk⟩, rfl⟩, .refl r⟩) _

end Cleap.Bridge.M160Fewer
