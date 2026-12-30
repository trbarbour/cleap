import Cleap.Bridge.REP175Lists
import Cleap.Tests.REP149Six
import Cleap.Tests.REP162Bound

/-!
# Cleap.Tests.REP175Four: which patterns four extra lists can have, for seven fields (step REP175)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md; results in doc/reports/REPORT-REP175.md.

* **`faces`**: what the faces with no, one and two extra lists left say, for seven fields and any number of extra lists.
* **`lengths`**: what this says of the lengths of four absent lists. `quads_left`: 57 of 70 are left.
* **`two_full`**: a family that is excluded: one of four absent lists has three fields, and two have all seven.
* **`four`**: the pattern of four extra lists is one of those that pass the tests. `counts_empty`, `countsAbsent`: how many there are
  before and after each test.
* **`tails`**: this is about any 1,961 tails that pass, if four lists give their spare ones.
* Controls. `needed`: each test takes something away. `three_full`: a pattern that passes isn't a table. `empty_three`, `full_four`,
  `full_five`: tables with four extra lists for three, four and five fields.
-/

namespace Cleap.Tests.REP175

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Lists

set_option maxRecDepth 100000

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} {rs ss : List (List α)}

/-! ## One face -/

theorem over (E : Extras ws xs rs) : ∀ r ∈ rs, ∀ y ∈ r, y ∈ xs := fun r hr => (E.clean r hr).2

/-- **The face `x`** in the form of step REP110, if the lists that are left aren't empty. -/
theorem lacks (E : Extras ws xs rs) (hx : xs.Nodup) (x : α) {ls : List (List α)} (p : (left x rs).Perm ls) (no : [] ∉ ls) :
    Lacks (keep (without x xs) ws) ls (without x xs) :=
  .of_surplus ((E.surplus.face hx (over E) x).reorder p) (hx.sublist List.filter_sublist) (mem_keep.mpr ⟨E.empty, nofun⟩)
    (E.distinct.sublist List.filter_sublist) fun a ha hw =>
      E.absent a (mem_left.mp (p.mem_iff.mpr ha)).1 (fun e => no (e ▸ ha)) (mem_keep.mp hw).1

/-- **No list is left in at most four faces** (step REP94). -/
theorem no_list (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) :
    (xs.filter fun x => (left x rs).isEmpty).length ≤ 4 := by
  refine REP94.four hx h₇ all (ws := ws) (hx.sublist List.filter_sublist) fun x hm => ?_
  have F := E.surplus.face hx (over E) x
  rw [List.isEmpty_iff.mp (List.mem_filter.mp hm).2] at F
  exact (tight_iff_none (hx.sublist List.filter_sublist) (show 2 ≤ (without x xs).length by
    have := REP141.face_length hx all x; omega)).mpr ⟨F, mem_keep.mpr ⟨E.empty, nofun⟩⟩

/-- **A list that is alone in a face has four fields or more** (step REP95). -/
theorem one_list (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) {x : α}
    {a : List α} (ne : a ≠ []) (e : left x rs = [a]) : 4 ≤ a.length := by
  have ha := mem_left.mp (e ▸ List.mem_cons_self : a ∈ left x rs)
  have c := E.clean a ha.1
  have L := lacks E hx x (ls := [a]) (e ▸ .refl _) fun h => ne (List.mem_singleton.mp h).symm
  exact REP109Seven.four_fields (fun a b => Absent.pos_inj (all a) (all b)) (hx.sublist List.filter_sublist)
    (show 6 ≤ (without x xs).length by have := REP141.face_length hx all x; omega) c.1
    (fun y hy => mem_without.mpr ⟨c.2 y hy, fun (e : y = x) => ha.2 (e ▸ hy)⟩) (Lacks.single.mp L)

/-- **Two absent lists that are left don't have the same three fields** (step REP110). -/
theorem two_lists (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (no : [] ∉ rs) :
    Apart xs rs := fun x _ a b p ⟨h₃, same⟩ => by
  have mem {c : List α} (h : c ∈ [a, b]) : c ∈ rs ∧ x ∉ c := mem_left.mp (p.mem_iff.mpr h)
  have L := lacks E hx x p fun h => no (mem h).1
  let f (x : α) : Nat := Absent.pos x xs
  have hf : ∀ x y, f x = f y → x = y := fun x y => Absent.pos_inj (all x) (all y)
  have nd {a : List α} (ha : a.Nodup) : (a.map f).Nodup := nodup_map ha fun x _ y _ => hf x y
  refine REP110.not_same_three (nd (hx.sublist List.filter_sublist)) ?_ (L.map hf) (nd (E.clean a (mem (.head _)).1).1)
    (nd (E.clean b (mem (.tail _ (.head _))).1).1) (fun y hy => ?_) ((List.length_map _).trans h₃) fun y => ?_
  · rw [List.length_map]; have := REP141.face_length hx all x; exact show 6 ≤ (without x xs).length by omega
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (mem_without.mpr ⟨all z, fun e => (mem (.head _)).2 (e ▸ hz)⟩)
  · rw [List.mem_map, List.mem_map]
    exact exists_congr fun z => and_congr_left' (same z)

/-! ## One face, if the empty list is one of them -/

theorem left_nil (x : α) (ss : List (List α)) : left x ([] :: ss) = [] :: left x ss := left_cons_of List.not_mem_nil

/-- **Only the empty list is left**: the other words are a bijective table (step REP72). -/
theorem fam {x : α} (E : Extras ws xs ([] :: ss)) (hx : xs.Nodup) (h₀ : without x xs ≠ []) (e : left x ss = []) :
    Bij.Fam (without x xs) fun w => (w ∈ ws ∧ w ≠ []) ∧ x ∉ w := by
  have F := E.surplus.face hx (over E) x
  rw [left_nil, e] at F
  have hn' : (without x xs).Nodup := hx.sublist List.filter_sublist
  have hd : (keep (without x xs) ws).Nodup := E.distinct.sublist List.filter_sublist
  obtain ⟨_, ho, _⟩ := Support.Glued.empty_once (rs := [[]]) F.all hn' hd F.nodup h₀ List.mem_cons_self
  have f := Bij.perm_front ho
  have n := List.nodup_cons.mp (f.nodup_iff.mp hd)
  have mem {w : List α} : w ∈ (keep (without x xs) ws).erase [] ↔ (w ∈ ws ∧ w ≠ []) ∧ x ∉ w := by
    constructor
    · intro hw
      have hw' := mem_keep.mp (f.mem_iff.mpr (List.mem_cons_of_mem _ hw))
      exact ⟨⟨hw'.1, fun e => n.1 (e ▸ hw)⟩, fun hx => (mem_without.mp (hw'.2 x hx)).2 rfl⟩
    · rintro ⟨⟨hw, ne⟩, hx⟩
      refine (List.mem_cons.mp (f.mem_iff.mp (mem_keep.mpr ⟨hw, fun y hy => mem_without.mpr
        ⟨E.surplus.over w hw y hy, fun (e : y = x) => hx (e ▸ hy)⟩⟩))).resolve_left ne
  have B : Bij.Bijective ((keep (without x xs) ws).erase []) (without x xs) := by
    refine ⟨n.2, fun w hw => E.surplus.nodup w (mem.mp hw).1.1, fun w hw y hy => mem_without.mpr
      ⟨E.surplus.over w (mem.mp hw).1.1 y hy, fun e => (mem.mp hw).2 (e ▸ hy)⟩, fun m hm u hu hs => ?_, fun m hm w hw v hv e => ?_⟩
    · have a := ((f.map _).symm.trans (F.all m hm)).cons_inv
      exact List.mem_map.mp (a.mem_iff.mpr (Extra.mem_targets.mpr ⟨hu, hs⟩))
    · have a := ((f.map _).symm.trans (F.all m hm)).cons_inv
      exact Bij.nodup_map_inj (a.nodup_iff.mpr (Extra.targets_nodup hn' m)) w hw v hv e
  have G := B.fam n.1
  exact (funext fun w => propext mem) ▸ G

/-- **That happens for three fields at most** (step REP111). -/
theorem no_other (E : Extras ws xs ([] :: ss)) (hx : xs.Nodup) (h₇ : xs.length = 7) :
    (xs.filter fun x => (left x ss).isEmpty).length ≤ 3 := Nat.le_of_not_lt fun l => by
  have G : REP141.Middles (xs.filter fun x => (left x ss).isEmpty) xs fun w => w ∈ ws ∧ w ≠ [] := fun x hm => by
    obtain ⟨hm, e⟩ := List.mem_filter.mp hm
    refine fam E hx (fun e => ?_) (List.isEmpty_iff.mp e)
    have := without_length hx hm
    rw [e, List.length_nil] at this
    omega
  obtain ⟨σ, hσ, e⟩ := REP141.numbering hx (Nat.le_of_eq h₇.symm) (hx.sublist (List.filter_sublist (p := fun x => (left x ss).isEmpty)))
    fun x hx => (List.mem_filter.mp hx).1
  refine REP141.not_four G hσ fun i hi => ?_
  have hl := Nat.lt_of_lt_of_le hi l
  exact e i _ (List.getElem?_eq_getElem hl) ▸ List.getElem_mem hl

/-- **A list that is left with the empty one only has five fields or more** (step REP149). -/
theorem one_other (E : Extras ws xs ([] :: ss)) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) {x : α}
    {a : List α} (ne : a ≠ []) (e : left x ss = [a]) : 5 ≤ a.length := by
  have ha := mem_left.mp (e ▸ List.mem_cons_self : a ∈ left x ss)
  have hr : a ∈ [] :: ss := .tail _ ha.1
  have c := E.clean a hr
  have S := E.surplus.face hx (over E) x
  rw [left_nil, e] at S
  exact REP149.six_tails (S.reorder (.swap ..)) (hx.sublist List.filter_sublist)
    (show (without x xs).length = 6 by have := REP141.face_length hx all x; omega) (E.distinct.sublist List.filter_sublist) c.1
    (fun y hy => mem_without.mpr ⟨c.2 y hy, fun (e : y = x) => ha.2 (e ▸ hy)⟩) fun hw => E.absent a hr ne (mem_keep.mp hw).1

/-! ## All faces -/

/-- **What the faces say, for seven fields.** Either all lists are absent, or one is empty and all others are absent. -/
theorem faces (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) :
    ((∀ a ∈ rs, a ∉ ws) ∧ Fits 3 4 4 xs rs ∧ Apart xs rs) ∨
    ∃ ss, rs.Perm ([] :: ss) ∧ (∀ a ∈ ss, a ∉ ws) ∧ Fits 2 3 5 xs ss := by
  rcases E.cases hx (fun e => by rw [e] at h₇; cases h₇) with ⟨no, h⟩ | ⟨ss, p, no, h⟩
  · exact .inl ⟨fun a ha => (h a ha).1, ⟨fun a ha => (h a ha).2, no_list E hx h₇ all, fun x _ a e =>
      one_list E hx h₇ all (fun n => no (n ▸ (mem_left.mp (e ▸ .head _ : a ∈ left x rs)).1)) e⟩, two_lists E hx h₇ all no⟩
  · have E := E.perm p
    exact .inr ⟨ss, p, fun a ha => (h a ha).1, ⟨fun a ha => (h a ha).2, no_other E hx h₇, fun x _ a e =>
      one_other E hx h₇ all (fun n => no (n ▸ (mem_left.mp (e ▸ .head _ : a ∈ left x ss)).1)) e⟩⟩

/-! ## Lengths of four absent lists -/

section
variable {a b c d : List α}

/-- **The lengths of four absent lists for seven fields**, in any order: 25 together at most. If one has three fields, the three
others have 17 together at most. If two have three fields, the two others have 12 together at most. -/
theorem lengths (E : Extras ws xs [a, b, c, d]) (no : [] ∉ [a, b, c, d]) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) :
    (∀ r ∈ [a, b, c, d], 3 ≤ r.length) ∧ a.length + b.length + c.length + d.length ≤ 25 ∧
      (d.length = 3 → a.length + b.length + c.length ≤ 17) ∧
      (c.length = 3 → d.length = 3 → a.length + b.length ≤ 12) := by
  rcases faces E hx h₇ all with ⟨_, F, A⟩ | ⟨ss, p, _⟩
  · have t := total hx E.clean F
    refine ⟨F.long, by omega, fun h => ?_, fun h h' => ?_⟩
    · have := short hx E.clean F (by omega); omega
    · have := shorts hx E.clean F A (by decide) (by omega) h h'; omega
  · exact absurd (p.mem_iff.mpr (.head _)) no

/-- **An excluded family**: one of four absent lists has three fields, and two have all seven. The fourth can be any list. -/
theorem two_full (E : Extras ws xs [a, b, c, d]) (no : [] ∉ [a, b, c, d]) (hx : xs.Nodup) (h₇ : xs.length = 7)
    (all : ∀ x, x ∈ xs) (ha : a.length = 7) (hb : b.length = 7) : d.length ≠ 3 := fun hd => by
  obtain ⟨l, _, one, two⟩ := lengths E no hx h₇ all
  have hc := l c (.tail _ (.tail _ (.head _)))
  have := one hd
  have := two (by omega) hd
  omega

end

/-- The lengths from three to seven of four lists, the longest first, and those that `lengths` leaves. -/
def quads : List (Nat × Nat × Nat × Nat) := [3, 4, 5, 6, 7].flatMap fun a => [3, 4, 5, 6, 7].flatMap fun b =>
  [3, 4, 5, 6, 7].flatMap fun c => ([3, 4, 5, 6, 7].filter fun d => Nat.ble d c && (Nat.ble c b && Nat.ble b a)).map (a, b, c, ·)

def goodQuad : Nat × Nat × Nat × Nat → Bool := fun (a, b, c, d) => Nat.ble (a + b + c + d) 25 &&
  ((!Nat.beq d 3 || Nat.ble (a + b + c) 17) && (!Nat.beq c 3 || Nat.ble (a + b) 12))

/-- **57 of 70 are left**, and these aren't. -/
theorem quads_left : quads.length = 70 ∧ (quads.filter goodQuad).length = 57 ∧ quads.filter (!goodQuad ·) = [
    (6, 6, 6, 3), (7, 6, 3, 3), (7, 6, 5, 3), (7, 6, 6, 3), (7, 7, 3, 3), (7, 7, 4, 3), (7, 7, 5, 3), (7, 7, 6, 3), (7, 7, 6, 6),
    (7, 7, 7, 3), (7, 7, 7, 5), (7, 7, 7, 6), (7, 7, 7, 7)] := by decide +kernel

/-! ## The patterns that are left -/

/-- All patterns of `k` lists for seven fields, one order of the fields for each. -/
def every (k : Nat) : List (List (List Bool)) := bags (masks k) 7

/-- **What is left with four absent lists.** -/
def absents : List (List (List Bool)) := (every 4).filter fun ms => fits 3 4 4 4 ms && apart (rows 4 ms) ms

/-- **What is left with the empty list and three absent ones.** The empty list isn't in the pattern. -/
def empties : List (List (List Bool)) := (every 3).filter (fits 2 3 5 3)

/-- The lengths of the three lists beside the empty one, the longest first. -/
def triples : List (List Nat) := [
  [2, 2, 2], [3, 2, 2], [3, 3, 2], [3, 3, 3], [4, 2, 2], [4, 3, 2], [4, 3, 3], [4, 4, 2], [4, 4, 3], [4, 4, 4], [5, 2, 2],
  [5, 3, 2], [5, 3, 3], [5, 4, 2], [5, 4, 3], [5, 4, 4], [5, 5, 3], [5, 5, 4], [5, 5, 5], [6, 2, 2], [6, 3, 2], [6, 3, 3],
  [6, 4, 3], [6, 4, 4], [6, 5, 5], [6, 6, 5], [7, 2, 2], [7, 3, 3], [7, 5, 5]]

theorem empties_triples : (empties.all fun ms => triples.contains (sort ((rows 3 ms).map many))) = true := by decide +kernel

/-- **Four extra lists for seven fields.** All are absent, and with some order of the fields their pattern is one of `absents`. Or
one is empty and the others are absent, with a pattern of `empties` and lengths of `triples`. -/
theorem four (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h₄ : rs.length = 4) :
    ((∀ a ∈ rs, a ∉ ws) ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ absents) ∨
    ∃ ss, rs.Perm ([] :: ss) ∧ ss.length = 3 ∧ (∀ a ∈ ss, a ∉ ws) ∧ (∃ ys : List α, ys.Perm xs ∧ pattern ys ss ∈ empties) ∧
      sort (ss.map List.length) ∈ triples := by
  rcases faces E hx h₇ all with ⟨no, F, A⟩ | ⟨ss, p, no, F⟩
  · obtain ⟨ys, q, h⟩ := pattern_there xs rs
    have hy := q.nodup_iff.mpr hx
    have c : ∀ a ∈ rs, a.Nodup ∧ ∀ x ∈ a, x ∈ ys := fun a ha => ⟨(E.clean a ha).1, fun x hx => q.mem_iff.mpr ((E.clean a ha).2 x hx)⟩
    have f := (fits_iff hy c).mpr (F.fields q.symm)
    have g := (apart_iff hy c).mpr (A.fields q.symm)
    rw [h₇, h₄] at h
    rw [h₄] at f g
    exact .inl ⟨no, ys, q, List.mem_filter.mpr ⟨h, Bool.and_eq_true_iff.mpr ⟨f, g⟩⟩⟩
  · have h₃ : ss.length = 3 := by have := p.length_eq; rw [h₄, List.length_cons] at this; omega
    have E := E.perm p
    obtain ⟨ys, q, h⟩ := pattern_there xs ss
    have hy := q.nodup_iff.mpr hx
    have c : ∀ a ∈ ss, a.Nodup ∧ ∀ x ∈ a, x ∈ ys := fun a ha =>
      ⟨(E.clean a (.tail _ ha)).1, fun x hx => q.mem_iff.mpr ((E.clean a (.tail _ ha)).2 x hx)⟩
    have f := (fits_iff hy c).mpr (F.fields q.symm)
    have l := lengths_of hy c
    rw [h₇, h₃] at h
    rw [h₃] at f l
    have m : pattern ys ss ∈ empties := List.mem_filter.mpr ⟨h, f⟩
    refine .inr ⟨ss, p, h₃, no, ⟨ys, q, m⟩, ?_⟩
    have := List.all_eq_true.mp empties_triples _ m
    rw [l] at this
    exact List.contains_iff_mem.mp this

end

/-- **For any 1,961 tails that pass.** Fewer are never enough (step REP162A), so no tail can be left out of these. The premise is that
four lists give the spare ones. -/
theorem tails {ws : List (List (Fin 7))} {rs : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7))
    (hl : ws.length = 1961) (G : Glues (Extra.spare (ws.map (Extra.clean (digits 7))) (digits 7)) (digits 7) rs) :
    Extras (ws.map (Extra.clean (digits 7))) (digits 7) rs :=
  have M : More 4 (ws.map (Extra.clean (digits 7))) (digits 7) := clean_more h (hl.trans (by decide +kernel))
  extras M (M.firm fun _ p => Nat.lt_of_lt_of_le (by decide +kernel) (REP162A.tails_bound p)) G (List.nodup_finRange 7) (by decide)

/-! ## Counts -/

/-- **With the empty list and three absent ones**: all patterns; two fields or more in each list; only the empty list is left in three
faces at most; a list that is left with it has five fields. -/
theorem counts_empty :
    let a₀ := every 3
    let a₁ := a₀.filter fun ms => long 2 (rows 3 ms)
    let a₂ := a₁.filter (zero 3)
    let a₃ := a₂.filter fun ms => one 5 (rows 3 ms) ms
    [a₀.length, a₁.length, a₂.length, a₃.length] = [3432, 2271, 2151, 189] := by decide +kernel

/-- **With four absent lists**: all patterns; three fields or more in each list; no list left in four faces at most; a list that is
alone has four fields; two that are left don't have the same three. This is evaluated and isn't a theorem: the kernel
would need more than 12 GB. No theorem uses the numbers. -/
def countsAbsent : List Nat :=
  let a₀ := every 4
  let a₁ := a₀.filter fun ms => long 3 (rows 4 ms)
  let a₂ := a₁.filter (zero 4)
  let a₃ := a₂.filter fun ms => one 4 (rows 4 ms) ms
  let a₄ := a₃.filter fun ms => apart (rows 4 ms) ms
  [a₀.length, a₁.length, a₂.length, a₃.length, a₄.length]

#guard countsAbsent = [170544, 49934, 49798, 19405, 18298]

/-! ## Controls -/

/-- **A pattern that passes isn't a table.** Three full lists and a fourth with four fields pass all tests. The tests look at one face
at a time, and at fields only, not at the order in a list. -/
theorem three_full : let ms := List.replicate 4 [true, true, true, true] ++ List.replicate 3 [true, true, true, false]
    (fits 3 4 4 4 ms && apart (rows 4 ms) ms) = true ∧ (rows 4 ms).map many = [7, 7, 7, 4] := by decide +kernel

/-- **Each test takes something away**: these fail only the first, the second and the third one. -/
theorem needed :
    let full := [true, true, true, true]
    let a := List.replicate 5 full ++ [[false, true, true, true], [true, false, true, true]]
    let b := List.replicate 3 full ++ (List.replicate 3 [true, true, true, false] ++ [[true, true, false, false]])
    let c := List.replicate 3 full ++ (List.replicate 3 [true, true, false, false] ++ [[true, false, false, false]])
    [a, b, c].map (fun ms => (long 3 (rows 4 ms), zero 4 ms, one 4 (rows 4 ms) ms, apart (rows 4 ms) ms)) =
      [(true, false, true, true), (true, true, false, true), (true, true, true, false)] := by decide +kernel

-- Without this Lean compares fields by an order of `Fin n` that uses the axiom of choice.
attribute [local instance high] instDecidableEqFin instBEqOfDecidableEq

/-- A number with the digits 1 to `n` as a tail. -/
def spell (n : Nat) (h : 0 < n) : Nat → Nat → List (Fin n) → List (Fin n)
  | 0, _, w => w
  | k + 1, i, w => if i = 0 then w else spell n h k (i / 10) (⟨(i % 10 - 1) % n, Nat.mod_lt _ h⟩ :: w)

def table (n : Nat) (l : List Nat) (h : 0 < n := by decide) : List (List (Fin n)) := l.map (spell n h n · [])

theorem shown {n : Nat} {ws rs : List (List (Fin n))} (h : REP141.counts ws rs = true) (ho : [] ∈ ws) (hd : ∀ a ∈ rs, a.Nodup)
    (ha : ∀ a ∈ rs, a ≠ [] → a ∉ ws) : Extras ws (digits n) rs :=
  ⟨(REP141.counts_iff h).2, ho, (REP141.counts_iff h).1, fun a h => ⟨hd a h, fun x _ => List.mem_finRange x⟩, ha⟩

/- A SAT solver found the tables, with scripts/rep175/tables.py. Nothing here depends on that. -/

/-- **Three fields**: one list is empty and three are absent. -/
theorem empty_three : Extras (table 3 [0, 1, 2, 3, 21, 31, 123, 213, 312]) (digits 3) (table 3 [0, 12, 13, 231]) :=
  shown (by decide +kernel) (by decide) (by decide) (by decide)

/-- **Four fields**: four absent lists, two of them the same. -/
theorem full_four : Extras (table 4 [0, 21, 31, 32, 41, 42, 43, 123, 124, 134, 234, 1243, 1324, 1342, 1423, 2314, 2341, 2413,
    4312, 4321]) (digits 4) (table 4 [1234, 1234, 1432, 2431]) :=
  shown (by decide +kernel) (by decide) (by decide) (by decide +kernel)

def fiveTable : List (List (Fin 5)) := table 5 [
  0, 12, 31, 32, 34, 35, 41, 42, 45, 51, 52, 143, 153, 154, 213, 214, 215, 243, 253, 254, 543, 1234, 1235, 1245, 1345, 2345,
  3142, 3152, 3241, 3251, 3514, 3524, 4132, 4152, 4231, 4251, 4315, 4325, 4513, 4523, 5132, 5142, 5231, 5241, 5341, 5342,
  12435, 12534, 13245, 13542, 14253, 14532, 15243, 21345, 23145, 23541, 24153, 24531, 25143, 31245, 32154, 34215, 34512,
  41235, 43521, 51234, 53214, 54213, 54312]

/-- **Five fields**: four full lists. No list is left in any of the five faces, so the first test needs more fields. -/
theorem full_five : Extras fiveTable (digits 5) (table 5 [12345, 12345, 12453, 32145]) ∧
    ((digits 5).filter fun x => (left x (table 5 [12345, 12345, 12453, 32145])).isEmpty).length = 5 :=
  ⟨shown (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel), by decide +kernel⟩

/-- **Another list is refused**, and so is a table without one of its tails. -/
theorem other_lists : REP141.counts fiveTable (table 5 [12345, 12345, 12453, 32154]) = false ∧
    REP141.counts (fiveTable.erase [0, 1]) (table 5 [12345, 12345, 12453, 32145]) = false := by decide +kernel

end Cleap.Tests.REP175

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.reorder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.reorder
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Extras.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Extras.perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.extras' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.extras
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Extras.cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Extras.cases
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.left_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.left_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Fits.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Fits.perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Fits.fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Fits.fields
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Apart.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Apart.perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Apart.fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Apart.fields
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.pattern_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.pattern_names
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.miss_mask' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.miss_mask
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.miss_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.miss_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.rows_pattern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.rows_pattern
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.many_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.many_row
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.row_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.row_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.left_empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.left_empty
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.miss_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.miss_rows
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.fits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.fits_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.apart_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.apart_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.lengths_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.lengths_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.mem_masks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.mem_masks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.mem_bags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.mem_bags
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.pattern_there' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.pattern_there
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.put_perm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.put_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sort_perm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sort_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sum_le
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sum_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sum_add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sum_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sum_const
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sum_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sum_filter
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.has_yes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.has_yes
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.has_no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.has_no
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.gap_yes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.gap_yes
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.gap_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.gap_out
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.gap_both' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.gap_both
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sum_has' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.sum_has
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.total
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.short
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.shorts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.shorts
/-- info: 'Cleap.Tests.REP175.over' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.over
/-- info: 'Cleap.Tests.REP175.lacks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.lacks
/-- info: 'Cleap.Tests.REP175.no_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.no_list
/-- info: 'Cleap.Tests.REP175.one_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.one_list
/-- info: 'Cleap.Tests.REP175.two_lists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.two_lists
/-- info: 'Cleap.Tests.REP175.left_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.left_nil
/-- info: 'Cleap.Tests.REP175.fam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.fam
/-- info: 'Cleap.Tests.REP175.no_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.no_other
/-- info: 'Cleap.Tests.REP175.one_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.one_other
/-- info: 'Cleap.Tests.REP175.faces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.faces
/-- info: 'Cleap.Tests.REP175.lengths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.lengths
/-- info: 'Cleap.Tests.REP175.two_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.two_full
/-- info: 'Cleap.Tests.REP175.quads_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.quads_left
/-- info: 'Cleap.Tests.REP175.empties_triples' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.empties_triples
/-- info: 'Cleap.Tests.REP175.four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.four
/-- info: 'Cleap.Tests.REP175.tails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.tails
/-- info: 'Cleap.Tests.REP175.counts_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.counts_empty
/-- info: 'Cleap.Tests.REP175.three_full' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.three_full
/-- info: 'Cleap.Tests.REP175.needed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.needed
/-- info: 'Cleap.Tests.REP175.shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.shown
/-- info: 'Cleap.Tests.REP175.empty_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.empty_three
/-- info: 'Cleap.Tests.REP175.full_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.full_four
/-- info: 'Cleap.Tests.REP175.full_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.full_five
/-- info: 'Cleap.Tests.REP175.other_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP175.other_lists
