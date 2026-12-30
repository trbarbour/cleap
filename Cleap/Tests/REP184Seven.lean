import Cleap.Tests.REP184Board
import Cleap.Tests.REP171Two

/-!
# Cleap.Tests.REP184Seven: three words with all fields but one, and one short word (step REP184)

doc/TASK-LEAN-AFTER-1508.md (#1570), "REP184"; doc/NOTE-LEAN-1508-MASKS.md; results in doc/reports/REPORT-REP184.md.
Four spare words of a table for seven fields have the masks `D`, `D`, `S`, `W`: one of `D` and `S` has all fields, and
the other one all but `g`. The word of `W` is unknown, and in each view only its rest is seen.

* **`Board.of_word`**: the short word, if it is no tail, gives a board of `Cleap.Tests.REP184Board`.
* **`no_lone`**: with fewer than 1,964 tails and at most three tight faces there is no such word. If it is a tail, too
  many faces are tight without it. If it is the only empty tail, the faces are those of step REP111. Otherwise it has at
  least four fields (step REP95), at most three of them have a tight face, and it is backwards in a row of all fields
  (step REP121).
* **`no_masks`**: the shape `D, D, S, W` is impossible, however often `g` occurs. That there are at most three tight
  faces is a premise. Step REP183 proves it for fewer than 1,969 tails.
* **`tables`** (an importing client): no table with 1,961 tails has this shape.
* **`lone_shape`** (control): step REP171's family `lone` has the shape, with the empty word as `W`. So the views alone
  don't exclude it.
-/

namespace Cleap.Tests.REP184

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights
open Absent (Word pos)
open Bij (perm_front perm_same)
open Present (Over)
open Slot

/-- At most three faces are tight. This is the end of step REP183, for these tails. -/
def Three {α : Type} [DecidableEq α] (ws : List (List α)) (xs : List α) : Prop :=
  ∀ ms : List α, ms.Nodup → (∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) → ms.length ≤ 3

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs s : List α} {P : α → List (List α)} {g : α}

/-! ## Names -/

theorem keep_names {f : α → Nat} {ys : List α} {zs : List Nat} (h : ∀ y, f y ∈ zs ↔ y ∈ ys) :
    keep zs (ws.map (List.map f)) = (keep ys ws).map (List.map f) := by
  unfold keep
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun w _ => ?_)
  show (w.map f).all _ = _
  rw [List.all_map]
  exact congrArg _ (funext fun x => decide_eq_decide.mpr (h x))

/-- **The short word on a board.** `L` lists the fields in the order of the pairs, and `s` has the four after the first
`k`. -/
theorem Board.of_word (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (O : Over ws xs P)
    (clean : ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) (h : Lone P xs g s) (no : s ∉ ws) (h₄ : s.length = 4) (hg : g ∈ s)
        {A B : List α}
    (p : (A ++ (s.reverse ++ B)).Perm xs) (R : Runs ws (A ++ (s.reverse ++ B))) (hA : A.length ≤ 1) :
    ∃ (V : List Word) (g' : Nat), V.length = ws.length ∧
      Board V (((List.range 7).drop A.length).take 4).reverse g' := by
  generalize eL : A ++ (s.reverse ++ B) = L at p R
  have hL : L.Nodup := p.nodup_iff.mpr hn
  have there : ∀ a, a ∈ L := fun a => p.mem_iff.mpr (all a)
  let f : α → Nat := fun a => pos a L
  have inj : ∀ a b, f a = f b → a = b := fun a b => Absent.pos_inj (there a) (there b)
  have eR : L.map f = List.range 7 := by
    have h := Absent.pos_list (s := 0) hL
    rw [p.length_eq, h₇] at h
    exact (List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (h.trans List.range_eq_range'.symm)
  have es : s.map f = (((List.range 7).drop A.length).take 4).reverse := by
    rw [← eR, ← eL, List.map_append, List.drop_left' (List.length_map _), List.map_append,
      List.take_left' (by rw [List.length_map, List.length_reverse, h₄]), List.map_reverse, List.reverse_reverse]
  have small (a : α) : f a ∈ List.range 7 := eR ▸ List.mem_map_of_mem (there a)
  have name {i : Nat} (hi : i ∈ List.range 7) : ∃ a, f a = i := by
    rw [← eR] at hi
    exact (List.mem_map.mp hi).imp fun _ h => h.2
  have mapInj {u v : List α} (e : u.map f = v.map f) : u = v := List.map_inj_right (fun _ _ => inj _ _) |>.mp e
  have side (a : α) : ∀ y, f y ∈ without (f a) (List.range 7) ↔ y ∈ without a xs := fun y =>
    mem_without.trans (Iff.trans ⟨fun h => ⟨all y, fun e => h.2 (e ▸ rfl)⟩, fun h =>
        ⟨small y, fun e => h.2 (inj _ _ e)⟩⟩ mem_without.symm)
  have onto (a : α) : ∀ i, i ∈ (without a xs).map f ↔ i ∈ without (f a) (List.range 7) := fun i => by
    constructor
    · intro hi
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
      exact (side a y).mpr hy
    · intro hi
      obtain ⟨y, rfl⟩ := name (mem_without.mp hi).1
      exact List.mem_map_of_mem ((side a y).mp hi)
  have names : ∀ v : List α, ∀ m, without (f m) (v.map f) = (without m v).map f := fun v m =>
    Rest.without_names (xs := xs) (fun a _ b _ => inj a b) (all m) fun x _ => all x
  refine ⟨ws.map (List.map f), f g, List.length_map _, ?_⟩
  rw [← es]
  refine ⟨List.mem_map.mpr ⟨[], O.empty, rfl⟩, fun w hw => ?_, fun w hw x hx => ?_, fun m hm u hu => ?_, fun hs => ?_,
      ?_,
    fun x hx ne => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact nodup_map (clean v hv).1 fun a _ b _ => inj a b
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact small y
  · obtain ⟨m, rfl⟩ := name hm
    obtain ⟨hu, su⟩ := Extra.mem_targets.mp hu
    obtain ⟨v, rfl, _⟩ := Rest.of_names (xs := L) (f := f) fun x hx => eR ▸ (su x hx).1
    have t : v ∈ Extra.targets xs m := Extra.mem_targets.mpr
      ⟨(List.pairwise_map.mp hu).imp fun h e => h (congrArg f e), fun x hx => ⟨all x, fun e =>
        (su _ (List.mem_map_of_mem hx)).2 (congrArg f e)⟩⟩
    obtain ⟨w, hw, e⟩ := List.mem_map.mp ((O.all m (all m)).mem_iff.mpr (List.mem_append_left _ t))
    exact ⟨_, List.mem_map_of_mem hw, by rw [names, e]⟩
  · obtain ⟨v, hv, e⟩ := List.mem_map.mp hs
    exact no (mapInj e ▸ hv)
  · rw [← eR]
    exact List.pairwise_map.mpr (R.imp fun h => List.mem_map.mpr ⟨_, h, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have T := h.tight O hn (by omega) (all a) (fun e => ne (congrArg f e)) ha
    have T := (T.map (f := f) inj).congr (onto a)
    rwa [← keep_names (side a)] at T
  · -- The last field of the row isn't in `s`.
    obtain ⟨b, hb⟩ := name (i := 6) (by decide)
    have bs : b ∉ s := fun m => by
      have m := List.mem_map_of_mem (f := f) m
      rw [hb, es] at m
      exact (by decide : ∀ k ≤ 1, 6 ∉ (((List.range 7).drop k).take 4).reverse) _ hA m
    have S := h.face O (fun w hw => (clean w hw).1) hn (fun x _ => all x) (all b) (fun e => bs (e ▸ hg)) bs
    have S := S.map (f := f) (hn.sublist List.filter_sublist)
      (fun r hr x hx => mem_without.mpr
          ⟨all x, fun e => bs (by cases List.mem_singleton.mp hr; exact e ▸ hx)⟩) fun a _ b _ => inj a b
    have e₆ : without (f b) (List.range 7) = List.range 6 := by rw [hb]; decide
    have o := onto b
    have side := side b
    rw [e₆] at o side
    have S := S.keep (ys := List.range 6)
        (nodup_map (hn.sublist List.filter_sublist) fun a _ b _ => inj a b) (Absent.range_nodup _)
      fun i hi => (o i).mpr hi
    rw [show keep (List.range 6) ([s].map (List.map f)) = [s.map f] from ?_, ← keep_names side] at S
    · rwa [show keep (List.range 6) (keep (List.range 6) (ws.map (List.map f))) = keep (List.range 6)
          (ws.map (List.map f)) from
        List.filter_eq_self.mpr fun w hw => (List.mem_filter.mp hw).2] at S
    · exact List.filter_eq_self.mpr fun w hw => by
        cases List.mem_singleton.mp hw
        exact List.all_eq_true.mpr fun i hi => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
          exact decide_eq_true ((side a).mpr (mem_without.mpr ⟨all a, fun e => bs (e ▸ ha)⟩))

/-! ## The short word -/

/-- The word in the first half of the row. -/
theorem no_row (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (O : Over ws xs P)
    (clean : ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) (few : ws.length < 1964) (h : Lone P xs g s) (no : s ∉ ws)
        (h₄ : s.length = 4)
    (hg : g ∈ s) {A B : List α} (p : (A ++ (s.reverse ++ B)).Perm xs) (R : Runs ws (A ++ (s.reverse ++ B)))
        (hA : A.length ≤ 1) : False := by
  obtain ⟨V, g', len, B⟩ := Board.of_word hn h₇ all O clean h no h₄ hg p R hA
  rcases Nat.lt_or_eq_of_le hA with a | a
  · rw [show A.length = 0 by omega] at B
    exact absurd (Board.first_least B) (by omega)
  · rw [a] at B
    exact Board.middle B

/-- Seven names, the last one for `g`. -/
theorem names_last (hn : xs.Nodup) (h₇ : xs.length = 7) (hg : g ∈ xs) :
    ∃ σ : Nat → α, REP111Empty.Seven σ xs ∧ ∀ i < 4, σ i ≠ g := by
  have len := without_length hn hg
  have hw : (without g xs).Nodup := hn.sublist List.filter_sublist
  have at' {i : Nat} (hi : i < 6) : (without g xs ++ [g]).getD i g = (without g xs)[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]; rfl
  have last : (without g xs ++ [g]).getD 6 g = g := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show 6 -
        (without g xs).length = 0 by omega]; rfl
  have mem {i : Nat} (hi : i < 6) := mem_without.mp (at' hi ▸ List.getElem_mem _ :
      (without g xs ++ [g]).getD i g ∈ without g xs)
  refine ⟨fun i => (without g xs ++ [g]).getD i g, ⟨fun i hi j hj e => ?_, fun i hi => ?_⟩, fun i hi =>
      (mem (by omega)).2⟩
  · replace e : (without g xs ++ [g]).getD i g = (without g xs ++ [g]).getD j g := e
    by_cases a : i < 6 <;> by_cases b : j < 6
    · rw [at' a, at' b] at e
      exact hw.getElem_inj.mp e
    · rw [show j = 6 by omega, last] at e
      exact absurd e (mem a).2
    · rw [show i = 6 by omega, last] at e
      exact absurd e.symm (mem b).2
    · omega
  · by_cases a : i < 6
    · exact (mem a).1
    · show (without g xs ++ [g]).getD i g ∈ xs
      rw [show i = 6 by omega, last]
      exact hg

/-- **There is no such word**: it is none of the tails, not the empty one, and no other. -/
theorem no_lone (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (O : Over ws xs P)
    (clean : ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) (few : ws.length < 1964) (three : Three ws xs)
        (hs : s.Nodup) : ¬ Lone P xs g s := fun h => by
  have len := without_length hn (all g)
  have hy (y : α) : (without y xs).Nodup := hn.sublist List.filter_sublist
  by_cases m : s ∈ ws
  · by_cases o : [] ∈ ws.erase s
    · have := REP94.four hn h₇ all (hy g) fun x hx => h.all_tight O hn (by omega) m o x (all x) (mem_without.mp hx).2
      omega
    · -- `s` is the only empty tail.
      have f := perm_front m
      have e : s = [] := ((List.mem_cons.mp (f.mem_iff.mp O.empty)).resolve_right o).symm
      subst e
      have one : ws.count [] ≤ 1 := Nat.le_of_not_lt fun two => o (by
        have c := f.count_eq []
        rw [List.count_cons_self] at c
        exact List.count_pos_iff.mp (by omega))
      obtain ⟨σ, hσ, ne⟩ := names_last hn h₇ (all g)
      refine REP173.not_four (F := fun w => w ∈ ws ∧ w ≠ []) hσ fun i hi => ?_
      have hx := hσ.sub i (Nat.lt_trans hi (by decide))
      have S := h.face O (fun w hw => (clean w hw).1) hn nofun hx (ne i hi) List.not_mem_nil
      have T := Alone.empty_fam S (hy _) (mem_keep.mpr ⟨O.empty, nofun⟩)
          (Nat.le_trans (List.filter_sublist.count_le _) one)
      have same {w : List α} : (w ∈ keep (without (σ i) xs) ws ∧ w ≠ []) ↔ (w ∈ ws ∧ w ≠ []) ∧ σ i ∉ w := by
        constructor
        · exact fun ⟨h, ne⟩ => ⟨⟨(mem_keep.mp h).1, ne⟩, fun m => (mem_without.mp ((mem_keep.mp h).2 _ m)).2 rfl⟩
        · refine fun ⟨⟨h, ne⟩, no⟩ => ⟨mem_keep.mpr ⟨h, fun y hy => mem_without.mpr ⟨(clean w h).2 y hy, ?_⟩⟩, ne⟩
          exact fun e => no (e ▸ hy)
      exact ⟨fun w hw => T.word w (same.mpr hw),
        fun m hm u hu hs => (T.some m hm u hu hs).imp fun _ h => ⟨same.mp h.1, h.2⟩,
        fun m hm w v hw hv => T.one m hm w v (same.mpr hw) (same.mpr hv), fun h => T.none (same.mpr h)⟩
  · -- Three fields of `s` at most have a tight face.
    have T : ∀ x ∈ s, x ≠ g → Tight (keep (without x xs) ws) (without x xs) := fun x hx ne => h.tight O hn (by omega)
        (all x) ne hx
    have own := three (without g s) (hs.sublist List.filter_sublist) fun x hx =>
      T x (mem_without.mp hx).1 (mem_without.mp hx).2
    have long : s.length ≤ (without g s).length + 1 := by
      by_cases c : g ∈ s
      · exact Nat.le_of_eq (without_length hs c).symm
      · rw [without_self c]; exact Nat.le_succ _
    have F : ∀ y, y ∉ s → y ≠ g → Rest.Surplus (keep (without y xs) ws) (without y xs) [s] := fun y hy ne =>
      h.face O (fun w hw => (clean w hw).1) hn (fun x _ => all x) (all y) ne hy
    have six : ∀ y : α, 6 ≤ (without y xs).length := fun y => by have := without_length hn (all y); omega
    have o : ∀ y : α, [] ∈ keep (without y xs) ws := fun _ => mem_keep.mpr ⟨O.empty, nofun⟩
    have over : ∀ y, y ∉ s → ∀ x ∈ s, x ∈ without y xs := fun y hy x hx => mem_without.mpr ⟨all x, fun e => hy (e ▸ hx)⟩
    -- A field outside of `s`, and not one of two others.
    have other (a : α) : ∃ y, y ∉ s ∧ y ≠ g ∧ y ≠ a := by
      match e : xs.filter fun y => decide (y ∉ s ∧ y ≠ g ∧ y ≠ a) with
      | y :: _ => exact ⟨y, of_decide_eq_true (List.mem_filter.mp (e ▸ List.mem_cons_self : y ∈ xs.filter _)).2⟩
      | [] =>
        have := length_le_of_nodup hn (xs := a :: g :: without g s) fun x hx => by
          by_cases xa : x = a
          · exact xa ▸ List.mem_cons_self
          by_cases xg : x = g
          · exact List.mem_cons_of_mem _ (xg ▸ List.mem_cons_self)
          by_cases c : x ∈ s
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_without.mpr ⟨c, xg⟩))
          · exact nomatch (e ▸ List.mem_filter.mpr ⟨hx, decide_eq_true ⟨c, xg, xa⟩⟩ : x ∈ [])
        simp only [List.length_cons] at this
        exfalso
        omega
    obtain ⟨y, ys, yg, _⟩ := other g
    have least := REP173.four_least (hy y) (six y) (F y ys yg) (o y) (fun h => m (mem_keep.mp h).1) hs (over y ys) all
    have h₄ : s.length = 4 := by omega
    have hg : g ∈ s := Decidable.byContradiction fun c => by rw [without_self c] at own; omega
    have near : Single.Near ws (xs.filter fun z => decide (z ∉ s)) s := by
      have N {y : α} (ys : y ∉ s) (yg : y ≠ g) : Single.Near ws (without y xs) s :=
        (REP121.four_near (F y ys yg) (hy y) (six y) (o y) hs (over y ys) h₄ fun h => m (mem_keep.mp h).1).of_keep
      refine ⟨(N ys yg).back, fun z hz zs => ?_⟩
      obtain ⟨y, ys, yg, yz⟩ := other z
      exact (N ys yg).out z (mem_without.mpr ⟨all z, yz.symm⟩) zs
    obtain ⟨x, hx, xg⟩ : ∃ x ∈ s, x ≠ g := by
      match e : without g s with
      | [] => rw [e] at long; rw [h₄] at long; exact absurd long (by show ¬ 4 ≤ 1; decide)
      | x :: _ => exact ⟨x, mem_without.mp (e ▸ List.mem_cons_self : x ∈ without g s)⟩
    obtain ⟨A, B, p, R⟩ := ordered hn (fun x _ => all x) hs (T x hx xg) hx (by omega) near
    have sum : A.length + B.length = 3 := by
      have := p.length_eq
      rw [List.length_append, List.length_append, List.length_reverse, h₄, h₇] at this
      omega
    by_cases hA : A.length ≤ 1
    · exact no_row hn h₇ all O clean few h m h₄ hg p R hA
    · -- Read all tails backwards.
      have e : (A ++ (s.reverse ++ B)).reverse = B.reverse ++ (s.reverse.reverse ++ A.reverse) := by
        rw [List.reverse_append, List.reverse_append, List.append_assoc]
      refine no_row hn h₇ all (over_mirror O hn) (fun w hw => ?_) ((List.length_map _).symm ▸ few) h.mirror
          (fun h => ?_)
        ((List.length_reverse).trans h₄) (List.mem_reverse.mpr hg) (e ▸ (List.reverse_perm _).trans p) (e ▸ ?_)
        (A := B.reverse) (B := A.reverse) (by rw [List.length_reverse]; omega)
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        exact ⟨v.reverse_perm.nodup_iff.mpr (clean v hv).1, fun x _ => all x⟩
      · obtain ⟨v, hv, e⟩ := List.mem_map.mp h
        exact m (List.reverse_inj.mp e ▸ hv)
      · exact List.pairwise_reverse.mpr (R.imp fun h => List.mem_map.mpr ⟨_, h, rfl⟩)

/-! ## The masks -/

/-- The fields of a word, in the order of `xs`. -/
def mask (xs : List α) (w : List α) : List α := xs.filter fun x => decide (x ∈ w)

/-- **The masks of four slots** (step REP180): what the words of each view have, is what the masks have without the
field. -/
structure Masks (P : α → List (List α)) (xs : List α) (ms : List (List α)) : Prop where
  four : ms.length = 4
  own : ∀ d ∈ ms, mask xs d = d
  shows : ∀ m ∈ xs, ((P m).map (mask xs)).Perm (ms.map (without m))

/-- **The shape**: `D` twice, `S` and `W`. One of `D` and `S` has all fields, and the other one all but `g`. So `g` is
in one of these three masks or in two. -/
def Shape (xs : List α) (g : α) (ms : List (List α)) (W : List α) : Prop :=
  ∃ D S, ms.Perm [D, D, S, W] ∧ (D = xs ∧ S = without g xs ∨ D = without g xs ∧ S = xs)

theorem Shape.wide {ms : List (List α)} {W : List α} (h : Shape xs g ms W) :
    ∃ T, ms.Perm (W :: T) ∧ ∀ t ∈ T, ∀ x ∈ xs, x ≠ g → x ∈ t := by
  obtain ⟨D, S, p, e⟩ := h
  refine ⟨[D, D, S], p.trans (List.perm_append_comm (l₁ := [D, D, S]) (l₂ := [W])), fun t ht x hx ne => ?_⟩
  have hw := mem_without.mpr ⟨hx, ne⟩
  have ht : t = D ∨ t = S := by
    rcases List.mem_cons.mp ht with h | ht
    · exact .inl h
    rcases List.mem_cons.mp ht with h | ht
    · exact .inl h
    · exact .inr (List.mem_singleton.mp ht)
  rcases ht with rfl | rfl <;> rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

/-- Four fields that `W` lacks besides `g`, or three: then each view has one short word. -/
theorem Shape.short {ms : List (List α)} {W : List α} (h : Shape xs g ms W) (M : Masks P xs ms) (hn : xs.Nodup)
    (lack : 3 ≤ (xs.filter fun x => decide (x ≠ g ∧ x ∉ W)).length) : Short P xs g := fun m hm => by
  obtain ⟨T, p, hT⟩ := h.wide
  have q := (M.shows m hm).trans (p.map (without m))
  obtain ⟨u, hu, e⟩ := List.mem_map.mp (q.mem_iff.mpr List.mem_cons_self)
  have f := perm_front hu
  have q' : (((P m).erase u).map (mask xs)).Perm (T.map (without m)) := by
    have := (f.map (mask xs)).symm.trans q
    rw [List.map_cons, List.map_cons, e] at this
    exact this.cons_inv
  have in_mask {w : List α} {x : α} (hx : x ∈ xs) : x ∈ mask xs w ↔ x ∈ w :=
    List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hx, decide_eq_true h⟩⟩
  refine ⟨u, _, f, ?_, fun t ht x hx ne ng => ?_⟩
  · have lose : (xs.filter fun x => decide (x ≠ g ∧ x ∉ W)).length ≤ (m :: xs.filter fun x => decide
        (x ≠ m ∧ x ≠ g ∧ x ∉ u)).length :=
      length_le_of_nodup (hn.sublist List.filter_sublist) fun x hx => by
        obtain ⟨hx, h⟩ := List.mem_filter.mp hx
        obtain ⟨ng, no⟩ := of_decide_eq_true h
        by_cases c : x = m
        · exact c ▸ List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, decide_eq_true ⟨c, ng, fun h => ?_⟩⟩)
          have := (in_mask hx).mpr h
          rw [e] at this
          exact no (mem_without.mp this).1
    rw [List.length_cons] at lose
    exact Nat.le_of_succ_le_succ (Nat.le_trans lack lose)
  · obtain ⟨d, hd, e⟩ := List.mem_map.mp (q'.mem_iff.mp (List.mem_map_of_mem ht))
    exact (in_mask hx).mp (e ▸ mem_without.mpr ⟨hT d hd x hx ng, ne⟩)

/-- **The shape is impossible** for fewer than 1,964 tails with at most three tight faces, whether `g` is in one or in
two of the three long masks, and also if the word of `W` is empty. -/
theorem no_masks {ms : List (List α)} {W : List α} (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs)
    (O : Over ws xs P)
    (clean : ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) (few : ws.length < 1964) (three : Three ws xs)
        (M : Masks P xs ms) : ¬ Shape xs g ms W := fun h => by
  have lack : 3 ≤ (xs.filter fun x => decide (x ≠ g ∧ x ∉ W)).length := by
    -- A field in all masks has a tight face.
    have t := three (xs.filter fun x => decide (x ≠ g ∧ x ∈ W)) (hn.sublist List.filter_sublist) fun x hx => by
      obtain ⟨hx, c⟩ := List.mem_filter.mp hx
      obtain ⟨ng, hW⟩ := of_decide_eq_true c
      obtain ⟨T, p, hT⟩ := h.wide
      refine O.tight hn (by omega) hx fun m hm ne w hw => ?_
      obtain ⟨d, hd, e⟩ := List.mem_map.mp (((M.shows m hm).trans (p.map _)).mem_iff.mp (List.mem_map_of_mem hw))
      have : x ∈ mask xs w := e ▸ mem_without.mpr ⟨(List.mem_cons.mp hd).elim (· ▸ hW) fun hd => hT d hd x hx ng,
          ne.symm⟩
      exact of_decide_eq_true (List.mem_filter.mp this).2
    have := length_le_of_nodup hn (xs := g :: ((xs.filter fun x => decide (x ≠ g ∧ x ∈ W)) ++ xs.filter fun x => decide
        (x ≠ g ∧ x ∉ W)))
      fun x hx => by
        by_cases c : x = g
        · exact c ▸ List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
          by_cases d : x ∈ W
          · exact .inl (List.mem_filter.mpr ⟨hx, decide_eq_true ⟨c, d⟩⟩)
          · exact .inr (List.mem_filter.mpr ⟨hx, decide_eq_true ⟨c, d⟩⟩)
    rw [List.length_cons, List.length_append, h₇] at this
    omega
  obtain ⟨s, hs, L⟩ := (h.short M hn lack).word (O.fit hn) hn (by omega) fun m hm w hw => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((O.all m hm).mem_iff.mpr (List.mem_append_right _ hw))
    refine ⟨(clean v hv).1.sublist List.filter_sublist, fun x hx => ?_⟩
    exact ⟨(clean v hv).2 x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  exact no_lone hn h₇ all O clean few three hs.1 L

/-! ## A client: tables with 1,961 tails -/

/-- **No table with 1,961 tails has this shape.** The premise `three` is the end of step REP183. -/
theorem tables {ms : List (List α)} {W : List α} (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs)
    (T : Rest.More 4 ws xs)
    (three : Three ws xs) (M : Masks (Extra.spare ws xs) xs ms) : ¬ Shape xs g ms W :=
  no_masks hn h₇ all (Present.over_spare hn T.passes) (fun w hw => ⟨T.nodup w hw, T.over w hw⟩)
    (by rw [T.size, h₇, REP62Six.low_seven]; decide) three M

end

/-! ## Controls -/

attribute [-instance] Fin.instLinearOrderPackage

open Cleap.Tests.REP171 (lone)

/-- **The views alone don't exclude the shape.** Step REP171's family has it, with 0 in one of the three long masks, and
the empty word. -/
theorem lone_shape : ((List.finRange 7).all fun m => (((lone m).map (mask (List.finRange 7))).isPerm
    ([List.finRange 7, List.finRange 7, without 0 (List.finRange 7), []].map (without m)))) = true := by decide +kernel

/-- **Both multiplicities**: the field `g` is in two of the three long masks, or in one. -/
theorem multiplicities {α : Type} [DecidableEq α] {xs D S : List α} {g : α} (hg : g ∈ xs)
    (h : D = xs ∧ S = without g xs ∨ D = without g xs ∧ S = xs) :
    ([D, D, S].filter fun d => decide (g ∈ d)).length = 2 ∧ D = xs ∨ ([D, D, S].filter fun d => decide
        (g ∈ d)).length = 1 ∧ S = xs := by
  have no : g ∉ without g xs := fun h => (mem_without.mp h).2 rfl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine .inl ⟨?_, rfl⟩
    simp only [List.filter_cons, List.filter_nil, decide_eq_true hg, decide_eq_false no, reduceIte, Bool.false_eq_true]
    rfl
  · refine .inr ⟨?_, rfl⟩
    simp only [List.filter_cons, List.filter_nil, decide_eq_true hg, decide_eq_false no, reduceIte, Bool.false_eq_true]
    rfl

/-- **A certificate for one table is refused for another.** -/
theorem other_table : check [4, 3, 2, 1] (low 2 2) none (mid2cShares.getD 0 ⟨id, []⟩) = false := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP184.Board.of_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Board.of_word
/-- info: 'Cleap.Tests.REP184.no_lone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_lone
/-- info: 'Cleap.Tests.REP184.Shape.short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Shape.short
/-- info: 'Cleap.Tests.REP184.no_masks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_masks
/-- info: 'Cleap.Tests.REP184.tables' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tables
/-- info: 'Cleap.Tests.REP184.lone_shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms lone_shape
/-- info: 'Cleap.Tests.REP184.multiplicities' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms multiplicities
/-- info: 'Cleap.Tests.REP184.other_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms other_table

end Cleap.Tests.REP184
