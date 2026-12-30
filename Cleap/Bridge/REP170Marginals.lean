import Cleap.Bridge.REP137Minority
import Cleap.Bridge.REP138Slots
import Cleap.Bridge.Regions

/-!
# Cleap.Bridge.REP170Marginals: few binary rows are determined by their small marginals (step REP170)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md (#1508); doc/DESIGN.md D24, D33, Q22. A row has a bit for each
feature, and rows may repeat. Somebody sees only what the rows show on a few features at a time, up to their order. Do
two lists of rows that look the same in this way have the same rows?

* `view`, `Like a b S A B`: what the rows show on the features `S`, and that two lists show the same.
* **`far`**: two lists that look the same on each `t` features, and differ, have at least `2 ^ (t + 1)` rows together.
  Split the rows by one feature. Either both halves differ, and each looks the same on `t - 1` features, or only one
  half does, and it looks the same on `t` of the other features.
* **`like_of_few`**: so fewer than `2 ^ t` rows are determined. `Cleap.Tests.REP170Rows` has `2 ^ t` rows that are not.
* `sets`, `alike_of`: the finitely many choices that have to be compared.
* **`like_of_triples`**: up to seven rows are determined by single features, pairs and triples.
* **`words_of_triples`**: the same for words without repeated fields. The features are presence and order.

Both lists are given. Nothing here says that views which fit together come from a list of rows.
-/

namespace Cleap.Bridge.REP170Marginals

variable {α β F : Type} {a : α → F → Bool} {b : β → F → Bool}

/-- What a list of rows shows on the features `S`. Each row keeps its bits together. -/
def view (a : α → F → Bool) (S : List F) (A : List α) : List (List Bool) := A.map fun r => S.map (a r)

/-- **Two lists of rows look the same on the features `S`**, up to their order. Repeated rows count. -/
def Like (a : α → F → Bool) (b : β → F → Bool) (S : List F) (A : List α) (B : List β) : Prop :=
  (view a S A).Perm (view b S B)
instance {S : List F} {A : List α} {B : List β} : Decidable (Like a b S A B) :=
  decidable_of_iff _ Cleap.Bridge.Regions.isPerm_iff_nc

theorem Like.length {S : List F} {A : List α} {B : List β} (h : Like a b S A B) : A.length = B.length := by
  have := h.length_eq
  unfold view at this
  rwa [List.length_map, List.length_map] at this

/-- The rows that have the bit `c` for the feature `x`. -/
def part (a : α → F → Bool) (x : F) (c : Bool) (A : List α) : List α := A.filter fun r => a r x == c

/-- A list of rows is its two parts. -/
theorem parts (a : α → F → Bool) (x : F) (S : List F) : ∀ A : List α,
    (view a S A).Perm (view a S (part a x true A) ++ view a S (part a x false A))
  | [] => .nil
  | r :: A => by
    have ih := parts a x S A
    unfold view part at ih ⊢
    cases e : a r x
    · rw [List.filter_cons_of_neg (by rw [e]; decide), List.filter_cons_of_pos (by rw [e]; decide)]
      exact (ih.cons _).trans List.perm_middle.symm
    · rw [List.filter_cons_of_pos (by rw [e]; decide), List.filter_cons_of_neg (by rw [e]; decide)]
      exact ih.cons _

/-- What a part shows can be read off with one feature more. -/
def cut (c : Bool) : List Bool → Option (List Bool)
  | d :: l => if d == c then some l else none
  | [] => none

theorem cut_pos {c d : Bool} {l : List Bool} (e : (d == c) = true) : cut c (d :: l) = some l := by
  show (if (d == c) = true then some l else none) = _
  rw [ite_eq_left e]
theorem cut_neg {c d : Bool} {l : List Bool} (e : ¬(d == c) = true) : cut c (d :: l) = none := by
  show (if (d == c) = true then some l else none) = _
  rw [ite_eq_right e]

theorem view_part (a : α → F → Bool) (x : F) (c : Bool) (S : List F) : ∀ A : List α,
    view a S (part a x c A) = (view a (x :: S) A).filterMap (cut c)
  | [] => rfl
  | r :: A => by
    have ih := view_part a x c S A
    unfold view part at ih ⊢
    show _ = ((a r x :: S.map (a r)) :: A.map fun r => (x :: S).map (a r)).filterMap (cut c)
    by_cases e : (a r x == c) = true
    · rw [List.filter_cons_of_pos (p := fun r => a r x == c) e, List.filterMap_cons_some (cut_pos (l := S.map (a r)) e),
        List.map_cons, ih]
    · rw [List.filter_cons_of_neg (p := fun r => a r x == c) e,
        List.filterMap_cons_none (cut_neg (l := S.map (a r)) e), ih]

/-- Parts look the same on `S` if all looks the same with the feature that makes them. -/
theorem Like.part {x : F} {S : List F} {A : List α} {B : List β} (h : Like a b (x :: S) A B) (c : Bool) :
    Like a b S (part a x c A) (part b x c B) := by
  unfold Like
  rw [view_part, view_part]
  exact List.Perm.filterMap _ h

/-- If one part looks the same, and all does, so does the other part. -/
theorem Like.other {x : F} {S : List F} {A : List α} {B : List β} (h : Like a b S A B) (c : Bool)
    (h' : Like a b S (REP170Marginals.part a x c A) (REP170Marginals.part b x c B)) :
    Like a b S (REP170Marginals.part a x (!c) A) (REP170Marginals.part b x (!c) B) := by
  have p := ((parts a x S A).symm.trans h).trans (parts b x S B)
  cases c
  · exact (List.perm_append_right_iff _).mp (p.trans (h'.symm.append_left _))
  · exact (List.perm_append_left_iff _).mp (p.trans (h'.symm.append_right _))

/-- If both parts look the same, all does, with the feature that makes them. -/
theorem Like.join {x : F} {S : List F} {A : List α} {B : List β}
    (h : ∀ c, Like a b S (REP170Marginals.part a x c A) (REP170Marginals.part b x c B)) : Like a b (x :: S) A B := by
  have go : ∀ {γ : Type} (g : γ → F → Bool) (c : Bool) (C : List γ),
      view g (x :: S) (REP170Marginals.part g x c C) = (view g S (REP170Marginals.part g x c C)).map (c :: ·) := by
    intro γ g c C
    unfold view
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have e : g r x = c := eq_of_beq (List.mem_filter.mp hr).2
    show g r x :: _ = c :: _
    rw [e]
  refine (parts a x (x :: S) A).trans (.trans ?_ (parts b x (x :: S) B).symm)
  rw [go, go, go, go]
  exact ((h true).map _).append ((h false).map _)

/-- What a row shows on some of the features can be read off what it shows on all. -/
theorem pick {fs : List F} : ∀ {S : List F}, (∀ x ∈ S, x ∈ fs) →
    ∃ g : List Bool → List Bool, ∀ h : F → Bool, S.map h = g (fs.map h)
  | [], _ => ⟨fun _ => [], fun _ => rfl⟩
  | x :: S, j => by
    obtain ⟨g, hg⟩ := pick fun y hy => j y (List.mem_cons_of_mem _ hy)
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (j x List.mem_cons_self)
    refine ⟨fun l => l.getD i false :: g l, fun h => ?_⟩
    rw [List.map_cons, hg h]
    show _ = (fs.map h).getD i false :: _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, e]
    rfl

/-- Lists that look the same on features look the same on some of them. -/
theorem Like.sub {fs S : List F} {A : List α} {B : List β} (h : Like a b fs A B) (j : ∀ x ∈ S, x ∈ fs) :
    Like a b S A B := by
  obtain ⟨g, hg⟩ := pick j
  have go : ∀ {γ : Type} (f : γ → F → Bool) (C : List γ), view f S C = (view f fs C).map g := fun f C => by
    unfold view
    rw [List.map_map]
    exact List.map_congr_left fun r _ => hg (f r)
  unfold Like
  rw [go, go]
  exact h.map g

/-- They look the same on at most `t` of the features `fs`, whichever these are. -/
def Alike (a : α → F → Bool) (b : β → F → Bool) (fs : List F) (t : Nat) (A : List α) (B : List β) : Prop :=
  ∀ S : List F, S.length ≤ t → (∀ x ∈ S, x ∈ fs) → Like a b S A B

theorem part_length (a : α → F → Bool) (x : F) (A : List α) :
    (part a x true A).length + (part a x false A).length = A.length := by
  have := (parts a x [] A).length_eq
  unfold view at this
  rw [List.length_append, List.length_map, List.length_map, List.length_map] at this
  exact this.symm

/-- **Two lists that look the same on each `t` features, and differ, have at least `2 ^ (t + 1)` rows together.** -/
theorem far : ∀ {fs : List F} {t : Nat} {A : List α} {B : List β}, Alike a b fs t A B → ¬ Like a b fs A B →
    2 ^ (t + 1) ≤ A.length + B.length := by
  intro fs t A B
  induction fs generalizing t A B with
  | nil => exact fun h n => (n (h [] (Nat.zero_le _) fun _ h => h)).elim
  | cons x fs ih =>
    intro h n
    have rest : Alike a b fs t A B := fun S i j => h S i fun y hy => List.mem_cons_of_mem _ (j y hy)
    match t with
    | 0 =>
      have e := (h [] (Nat.le_refl _) fun _ h => nomatch h).length
      match A, B with
      | [], [] => exact (n .nil).elim
      | [], _ :: _ => exact nomatch e
      | _ :: _, [] => exact nomatch e
      | _ :: _, _ :: _ => simp only [List.length_cons]; omega
    | t + 1 =>
      have la := part_length a x A
      have lb := part_length b x B
      have half : ∀ c, Alike a b fs t (part a x c A) (part b x c B) := fun c S i j =>
        (h (x :: S) (Nat.succ_le_succ i) fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ List.mem_cons_self)
          fun hy => List.mem_cons_of_mem _ (j y hy)).part c
      -- one part looks the same on all features, so the other one keeps all `t + 1`
      have one : ∀ c, Like a b fs (part a x c A) (part b x c B) →
          ¬ Like a b fs (part a x (!c) A) (part b x (!c) B) →
          2 ^ (t + 1 + 1) ≤ (part a x (!c) A).length + (part b x (!c) B).length := fun c p q =>
        ih (fun S i j => (rest S i j).other c (p.sub j)) q
      by_cases p : Like a b fs (part a x true A) (part b x true B)
      · by_cases q : Like a b fs (part a x false A) (part b x false B)
        · exact (n (.join fun c => by cases c <;> assumption)).elim
        · have := one true p q
          simp only [Bool.not_true] at this
          omega
      · by_cases q : Like a b fs (part a x false A) (part b x false B)
        · have := one false q p
          simp only [Bool.not_false] at this
          omega
        · have p := ih (half true) p
          have q := ih (half false) q
          rw [Nat.pow_succ]
          omega
/-- **Fewer than `2 ^ t` rows are determined by what they show on each `t` features.** -/
theorem like_of_few {fs : List F} {t : Nat} {A : List α} {B : List β} (few : A.length < 2 ^ t)
    (h : Alike a b fs t A B) : Like a b fs A B :=
  Decidable.byContradiction fun n => by
    have e := (h [] (Nat.zero_le _) fun _ h => nomatch h).length
    have := far h n
    rw [Nat.pow_succ] at this
    omega

/-! ## What has to be compared -/

/-- The choices of at most `k` of the features. -/
def sets : Nat → List F → List (List F)
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | k + 1, x :: fs => (sets k fs).map (x :: ·) ++ sets (k + 1) fs

theorem sets_all [DecidableEq F] : ∀ {k : Nat} {fs S : List F}, S.length ≤ k → (∀ x ∈ S, x ∈ fs) →
    ∃ T ∈ sets k fs, ∀ x ∈ S, x ∈ T
  | 0, _, [], _, _ => ⟨[], by rw [sets]; exact List.mem_cons_self, fun _ h => h⟩
  | 0, _, _ :: _, i, _ => nomatch i
  | _ + 1, [], [], _, _ => ⟨[], List.mem_singleton.mpr rfl, fun _ h => h⟩
  | _ + 1, [], x :: _, _, j => nomatch j x List.mem_cons_self
  | k + 1, x :: fs, S, i, j => by
    by_cases h : x ∈ S
    · have less : (S.filter fun y => decide (y ≠ x)).length ≤ k := by
        have : (S.filter fun y => decide (y ≠ x)).length < S.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨x, h, fun e => (of_decide_eq_true e : x ≠ x) rfl⟩
        omega
      obtain ⟨T, hT, sub⟩ := sets_all (k := k) (fs := fs) less fun y hy => by
        obtain ⟨my, ne⟩ := List.mem_filter.mp hy
        exact (List.mem_cons.mp (j y my)).resolve_left (of_decide_eq_true ne)
      refine ⟨x :: T, List.mem_append_left _ (List.mem_map.mpr ⟨T, hT, rfl⟩), fun y hy => ?_⟩
      by_cases e : y = x
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub y (List.mem_filter.mpr ⟨hy, decide_eq_true e⟩))
    · obtain ⟨T, hT, sub⟩ := sets_all (k := k + 1) (fs := fs) i fun y hy =>
        (List.mem_cons.mp (j y hy)).resolve_left fun e => h (e ▸ hy)
      exact ⟨T, List.mem_append_right _ hT, sub⟩

/-- It is enough to compare these. -/
theorem alike_of [DecidableEq F] {fs : List F} {t : Nat} {A : List α} {B : List β}
    (h : ∀ S ∈ sets t fs, Like a b S A B) : Alike a b fs t A B := fun _ i j =>
  let ⟨T, hT, sub⟩ := sets_all i j
  (h T hT).sub sub

/-- **Up to seven rows, so four in particular, are determined by single features, pairs and triples.** -/
theorem like_of_triples [DecidableEq F] {fs : List F} {A : List α} {B : List β} (few : A.length ≤ 7)
    (h : ∀ S ∈ sets 3 fs, Like a b S A B) : Like a b fs A B :=
  like_of_few (t := 3) (Nat.lt_succ_of_le few) (alike_of h)

/-! ## Words -/

open Cleap.Trace.Obs.FieldsEnv
open Minority (says)

/-- The features of words over `xs`: `(x, x)` asks if `x` is there, and `(x, y)` if `x` comes before `y`. One order of
two fields is enough. -/
def features {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => (x :: xs).map (x, ·) ++ features xs

theorem mem_features {α : Type} : ∀ {xs : List α} {x y : α}, x ∈ xs → y ∈ xs →
    (x, y) ∈ features xs ∨ (y, x) ∈ features xs
  | z :: xs, x, y, hx, hy => by
    have first : ∀ {v}, v ∈ z :: xs → (z, v) ∈ features (z :: xs) := fun h =>
      List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩)
    rcases List.mem_cons.mp hx with rfl | mx
    · exact .inl (first hy)
    · rcases List.mem_cons.mp hy with rfl | my
      · exact .inr (first hx)
      · exact (mem_features mx my).imp (List.mem_append_right _) (List.mem_append_right _)

theorem mem_self {α : Type} {xs : List α} {x : α} (hx : x ∈ xs) : (x, x) ∈ features xs :=
  (mem_features hx hx).elim id id

/-- **Words without repeated fields that agree on these features are equal.** -/
theorem word_eq {α : Type} [DecidableEq α] {xs u v : List α} (hu : u.Nodup) (hv : v.Nodup) (ou : ∀ x ∈ u, x ∈ xs)
    (ov : ∀ x ∈ v, x ∈ xs) (h : ∀ q ∈ features xs, says q u = says q v) : u = v := by
  refine TwoExtra.eq_of_keep ou ov fun x hx y hy => ?_
  have same : ∀ {q : α × α}, q ∈ features xs → ThreeExtra.says q u = ThreeExtra.says q v := fun m => h _ m
  have go : ∀ {x y : α}, x ∈ xs → y ∈ xs → (x, y) ∈ features xs → TwoExtra.keep x y u = TwoExtra.keep x y v := by
    intro x y hx hy m
    by_cases ne : x = y
    · subst ne
      rw [ThreeExtra.keep_one hu, ThreeExtra.keep_one hv]
      exact congrArg (if · then [x] else []) (h _ m)
    · rw [ThreeExtra.keep_says ne hu, ThreeExtra.keep_says ne hv, same (mem_self hx), same (mem_self hy), same m]
  have swap : ∀ w : List α, TwoExtra.keep x y w = TwoExtra.keep y x w := fun w =>
    List.filter_congr fun z _ => decide_eq_decide.mpr or_comm
  rcases mem_features hx hy with m | m
  · exact go hx hy m
  · rw [swap, swap]
    exact go hy hx m

/-- A map that keeps the members of two lists apart keeps the lists apart. -/
theorem perm_of_map {α β : Type} [DecidableEq β] {f : α → β} {A B : List α}
    (inj : ∀ u ∈ A ++ B, ∀ v ∈ A ++ B, f u = f v → u = v) (h : (A.map f).Perm (B.map f)) : A.Perm B := by
  let g : β → Option α := fun l => (A ++ B).find? fun u => f u == l
  have back : ∀ C : List α, (∀ u ∈ C, u ∈ A ++ B) → (C.map f).filterMap g = C := by
    intro C
    induction C with
    | nil => exact fun _ => rfl
    | cons u C ih =>
      intro m
      have hu := m u List.mem_cons_self
      have : g (f u) = some u := by
        match e : (A ++ B).find? fun v => f v == f u with
        | none => exact absurd (BEq.rfl) (List.find?_eq_none.mp e u hu)
        | some v =>
          have e₁ := List.find?_some e
          exact e.trans (congrArg some (inj v (List.mem_of_find?_eq_some e) u hu (eq_of_beq e₁)))
      rw [List.map_cons, List.filterMap_cons_some this, ih fun v hv => m v (List.mem_cons_of_mem _ hv)]
  have := h.filterMap g
  rwa [back A fun _ => List.mem_append_left _, back B fun _ => List.mem_append_right _] at this

/-- **Up to seven words are determined by what they show on single features, pairs and triples.** Equal words count. -/
theorem words_of_triples {α : Type} [DecidableEq α] {xs : List α} {A B : List (List α)} (few : A.length ≤ 7)
    (good : ∀ w ∈ A ++ B, w.Nodup ∧ ∀ x ∈ w, x ∈ xs)
    (h : ∀ S ∈ sets 3 (features xs), Like (fun w q => says q w) (fun w q => says q w) S A B) : A.Perm B :=
  perm_of_map (f := fun w => (features xs).map fun q => says q w)
    (fun u hu v hv i => word_eq (good u hu).1 (good v hv).1 (good u hu).2 (good v hv).2 (List.map_inj_left.mp i))
    (like_of_triples few h)

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.REP170Marginals.far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms far
/-- info: 'Cleap.Bridge.REP170Marginals.like_of_few' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms like_of_few
/-- info: 'Cleap.Bridge.REP170Marginals.like_of_triples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms like_of_triples
/-- info: 'Cleap.Bridge.REP170Marginals.words_of_triples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms words_of_triples

end Cleap.Bridge.REP170Marginals
