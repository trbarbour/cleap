import Cleap.Bridge.M95Minors
import Cleap.Bridge.REP71One

/-!
# Cleap.Bridge.REP93Support: how many tails have exactly the fields of a set (step REP93)

doc/TASK-LEAN-AFTER-976.md (#1017); doc/DESIGN.md D24, D33, Q22. A table `ws` over the fields `xs` *has the surplus*
`rs` if for each field `m` its tails without `m` are the lists over the other fields, once each, and those of `rs`
without `m` once more (`Glued`). That is all that is assumed. Tails can be repeated, can have a field twice, and `rs`
can have any number of lists.

* `tails S ws`: the number of tails whose fields are exactly those of `S`.
* **`Glued.support`**: `c(S) + c(S ∖ {x}) = (|S| − 1)! + a(S) + a(S ∖ {x})`, where `c` counts in `ws` and `a` in `rs`.
  `support_of` is the same for one field `x` only, with any lists in place of the surplus.
* **`Glued.level`**: so `c(S)` is known from `a(S)`, the number of fields in `S`, and how often the empty list is in
  `ws` and in `rs`. There is no subtraction: `level` has the values 0, 1, 0, 2, 4, 20, 100, 620.
  `Glued.gap` is the same with integers, and `Glued.same_size` compares two sets of one size.
* **`Glued.single_there`**: if no tail is there twice, then each surplus of one field is a tail.
  **`Glued.pair_there`**: so is each of two fields, if the empty list is a tail and isn't in the surplus.
  **`Glued.long`**: so a list of the surplus that is no tail has three fields or more.
* `Glued` can be decided for given lists. `sameBag` compares by crossing out, as the library's decision uses choice.
* `Glued.short_room`, `Glued.empty_once`: what the empty list in the surplus leaves over.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Support

open Cleap.Bridge.M95Minors (factorial)

variable {α : Type} [DecidableEq α]

/-! ## Lists with exactly the fields of a set -/

/-- `w` has the fields of `S` and no others. The order and repetitions don't matter. -/
def exact (S w : List α) : Bool := (w.all fun x => decide (x ∈ S)) && S.all fun x => decide (x ∈ w)

theorem exact_iff {S w : List α} : exact S w = true ↔ ∀ x, x ∈ w ↔ x ∈ S := by
  unfold exact
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun ⟨h, h'⟩ x => ⟨fun hx => of_decide_eq_true (h x hx), fun hx => of_decide_eq_true (h' x hx)⟩,
    fun h => ⟨fun x hx => decide_eq_true ((h x).mp hx), fun x hx => decide_eq_true ((h x).mpr hx)⟩⟩

theorem exact_self (S : List α) : exact S S = true := exact_iff.mpr fun _ => Iff.rfl

/-- How many lists of `ws` have exactly the fields of `S`. -/
def tails (S : List α) (ws : List (List α)) : Nat := ws.countP (exact S)

theorem tails_cons (S w : List α) (ws : List (List α)) :
    tails S (w :: ws) = tails S ws + if exact S w = true then 1 else 0 := List.countP_cons

theorem tails_append (S : List α) (ws vs : List (List α)) : tails S (ws ++ vs) = tails S ws + tails S vs :=
  List.countP_append

theorem tails_perm (S : List α) {ws vs : List (List α)} (h : ws.Perm vs) : tails S ws = tails S vs := h.countP_eq _

theorem tails_pos {S : List α} {ws : List (List α)} (h : S ∈ ws) : 0 < tails S ws :=
  List.countP_pos_iff.mpr ⟨S, h, exact_self S⟩

theorem tails_zero {S : List α} {ws : List (List α)} : tails S ws = 0 ↔ ∀ w ∈ ws, ¬ exact S w = true := by
  constructor
  · intro h w hw e
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_eq (List.countP_pos_iff.mpr ⟨w, hw, e⟩ : 0 < tails S ws) h)
  · intro h
    refine Nat.eq_zero_of_not_pos fun p => ?_
    obtain ⟨w, hw, e⟩ := List.countP_pos_iff.mp p
    exact h w hw e

/-- **What a list is without `x` has two sources**: the list with `x`, and the one that never had it. -/
theorem tails_without {S : List α} {x : α} (hx : x ∈ S) : ∀ ws : List (List α),
    tails (without x S) (ws.map (without x)) = tails S ws + tails (without x S) ws
  | [] => rfl
  | w :: ws => by
    rw [List.map_cons, tails_cons, tails_cons, tails_cons, tails_without hx ws]
    have key : (if exact (without x S) (without x w) = true then 1 else 0) =
        (if exact S w = true then 1 else 0) + if exact (without x S) w = true then 1 else 0 := by
      by_cases hw : x ∈ w
      · have no : ¬ exact (without x S) w = true := fun h => (mem_without.mp ((exact_iff.mp h x).mp hw)).2 rfl
        rw [ite_eq_right no]
        refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
        rw [exact_iff, exact_iff]
        constructor
        · intro h y
          by_cases e : y = x
          · exact e ▸ iff_of_true hw hx
          · have := h y
            rw [mem_without, mem_without] at this
            exact ⟨fun a => (this.mp ⟨a, e⟩).1, fun a => (this.mpr ⟨a, e⟩).1⟩
        · intro h y
          rw [mem_without, mem_without, h y]
      · have no : ¬ exact S w = true := fun h => hw ((exact_iff.mp h x).mpr hx)
        rw [ite_eq_right no, without_self hw, Nat.zero_add]
    rw [key]; ac_rfl

/-! ## All lists without repetitions -/

theorem without_head {x : α} {S : List α} (h : x ∉ S) : without x (x :: S) = S := by
  rw [without_same, without_self h]

/-- A sum over all fields where only those of `T` count, each the same. -/
theorem tails_flat {T : List α} {k : Nat} {f : α → List (List α)} (hT : T.Nodup) : ∀ {xs : List α}, xs.Nodup →
    (∀ x ∈ T, x ∈ xs) → (∀ x ∈ T, tails T (f x) = k) → (∀ x, x ∉ T → tails T (f x) = 0) →
    tails T (xs.flatMap f) = T.length * k := by
  intro xs hn hs hi ho
  have all : ∀ ys : List α, tails T (ys.flatMap f) = (ys.filter fun x => decide (x ∈ T)).length * k := by
    intro ys
    induction ys with
    | nil => exact (Nat.zero_mul k).symm
    | cons y ys ih =>
      rw [List.flatMap_cons, tails_append, ih, List.filter_cons]
      by_cases h : y ∈ T
      · rw [decide_eq_true h, hi y h, ite_eq_left rfl, List.length_cons, Nat.succ_mul, Nat.add_comm]
      · rw [decide_eq_false h, ho y h, Nat.zero_add]; rfl
  rw [all xs]
  congr 1
  refine Extra.same_length (hn.sublist List.filter_sublist) hT fun x => ?_
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨hs x h, h⟩⟩

/-- **A set with `k` fields has `k!` lists without repetitions.** -/
theorem tails_seqs {xs : List α} (hn : xs.Nodup) : ∀ {n : Nat} {T : List α}, T.Nodup → (∀ x ∈ T, x ∈ xs) →
    T.length ≤ n → tails T (seqs xs n) = factorial T.length
  | 0, [], _, _, _ => rfl
  | n + 1, [], _, _, _ => by
    rw [seqs, tails_cons, exact_self, ite_eq_left rfl]
    refine congrArg (· + 1) (tails_zero.mpr fun l hl h => ?_)
    obtain ⟨x, _, hl⟩ := List.mem_flatMap.mp hl
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
    exact List.not_mem_nil ((exact_iff.mp h x).mp List.mem_cons_self)
  | n + 1, t :: T, hT, hs, hl => by
    have no : ¬ exact (t :: T) [] = true := fun h => List.not_mem_nil ((exact_iff.mp h t).mpr List.mem_cons_self)
    rw [seqs, tails_cons, ite_eq_right no, Nat.add_zero]
    refine tails_flat (k := factorial T.length) hT hn hs (fun x hx => ?_) fun x hx => ?_
    · have len := without_length hT hx
      have ih := tails_seqs hn (n := n) (T := without x (t :: T)) (hT.sublist List.filter_sublist)
        (fun y hy => hs y (mem_without.mp hy).1) (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq len) hl))
      rw [Nat.succ.inj len] at ih
      rw [← ih, tails, tails, List.countP_map, List.countP_filter]
      refine List.countP_congr fun l _ => ?_
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Function.comp_apply, exact_iff, exact_iff]
      constructor
      · rintro ⟨h, hxl⟩ y
        rw [mem_without, ← h y, List.mem_cons]
        exact ⟨fun hy => ⟨.inr hy, fun e => hxl (e ▸ hy)⟩, fun ⟨hy, ne⟩ => hy.resolve_left ne⟩
      · intro h
        refine ⟨fun y => ?_, fun hxl => (mem_without.mp ((h x).mp hxl)).2 rfl⟩
        rw [List.mem_cons, h y, mem_without]
        by_cases e : y = x
        · exact iff_of_true (.inl e) (e ▸ hx)
        · exact ⟨fun a => (a.resolve_left e).1, fun a => .inr ⟨a, e⟩⟩
    · refine tails_zero.mpr fun l hl h => ?_
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
      exact hx ((exact_iff.mp h x).mp List.mem_cons_self)

/-! ## The recurrence -/

variable {ws rs vs : List (List α)} {xs S : List α}

/-- **One deletion.** The lists `vs` are what is too much without the field `x`. -/
theorem support_of {x : α} (hn : xs.Nodup) (h : (ws.map (without x)).Perm (vs ++ Extra.targets xs x)) (hS : S.Nodup)
    (hs : ∀ y ∈ S, y ∈ xs) (hx : x ∈ S) :
    tails S ws + tails (without x S) ws = factorial (S.length - 1) + tails (without x S) vs := by
  have len := without_length hS hx
  have le : (without x S).length ≤ xs.length :=
    Nat.le_trans (List.length_filter_le ..) (length_le_of_nodup hS hs)
  have all : tails (without x S) (Extra.targets xs x) = factorial (without x S).length :=
    tails_seqs (hn.sublist List.filter_sublist) (hS.sublist List.filter_sublist)
      (fun y hy => mem_without.mpr ⟨hs y (mem_without.mp hy).1, (mem_without.mp hy).2⟩) le
  rw [← tails_without hx, tails_perm _ h, tails_append, all, ← len, Nat.add_sub_cancel, Nat.add_comm]

/-- **The table has the surplus `rs`.** Nothing is said about the lists of `ws` and `rs` themselves. -/
def Glued (ws : List (List α)) (xs : List α) (rs : List (List α)) : Prop :=
  ∀ m ∈ xs, (ws.map (without m)).Perm (rs.map (without m) ++ Extra.targets xs m)

/-- Whether two lists are rearrangements, by crossing out. -/
def sameBag {β : Type} [DecidableEq β] : List β → List β → Bool
  | [], r => r.isEmpty
  | x :: l, r => decide (x ∈ r) && sameBag l (r.erase x)

theorem sameBag_iff {β : Type} [DecidableEq β] : ∀ {l r : List β}, sameBag l r = true ↔ l.Perm r
  | [], r => by rw [sameBag, List.isEmpty_iff, List.nil_perm]
  | x :: l, r => by
    rw [sameBag, Bool.and_eq_true, decide_eq_true_iff, sameBag_iff]
    constructor
    · exact fun ⟨hx, h⟩ => (h.cons x).trans (Extra.take_out hx).symm
    · intro h
      have hx := h.mem_iff.mp List.mem_cons_self
      exact ⟨hx, (h.trans (Extra.take_out hx)).cons_inv⟩

/-- For given lists the equations can be checked. -/
instance : Decidable (Glued ws xs rs) :=
  decidable_of_iff (∀ m ∈ xs, sameBag (ws.map (without m)) (rs.map (without m) ++ Extra.targets xs m) = true)
    (forall_congr' fun _ => imp_congr Iff.rfl sameBag_iff)

/-- **The number of tails for a set of fields, and for the set without one field.** -/
theorem Glued.support (h : Glued ws xs rs) (hn : xs.Nodup) (hS : S.Nodup) (hs : ∀ y ∈ S, y ∈ xs) {x : α}
    (hx : x ∈ S) : tails S ws + tails (without x S) ws =
      factorial (S.length - 1) + tails S rs + tails (without x S) rs := by
  rw [support_of hn (h x (hs x hx)) hS hs hx, tails_without hx, Nat.add_assoc]

/-! ## Only the size matters -/

/-- What `c − a` is for `k` fields if it is 0 for none: 0, 1, 0, 2, 4, 20, 100, 620. -/
def level : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => k * factorial k + level k

theorem level_next : ∀ k, level (k + 1) + level k = factorial k
  | 0 => rfl
  | k + 1 => by
    have := level_next k
    show k * factorial k + level k + level (k + 1) = (k + 1) * factorial k
    rw [Nat.succ_mul]; omega

/-- **Each number of tails, without subtraction.** The empty lists of `ws` and `rs` change sides with each field. -/
theorem Glued.level (h : Glued ws xs rs) (hn : xs.Nodup) : ∀ {S : List α}, S.Nodup → (∀ y ∈ S, y ∈ xs) →
    (S.length % 2 = 0 → tails S ws + tails [] rs = level S.length + tails S rs + tails [] ws) ∧
    (S.length % 2 = 1 → tails S ws + tails [] ws = level S.length + tails S rs + tails [] rs)
  | [], _, _ => ⟨fun _ => by rw [List.length_nil, Support.level]; omega, nofun⟩
  | x :: S, hS, hs => by
    obtain ⟨hx, hS'⟩ := List.nodup_cons.mp hS
    have ih := Glued.level h hn hS' fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have s := h.support hn hS hs List.mem_cons_self
    rw [without_head hx, List.length_cons, Nat.add_sub_cancel, ← level_next] at s
    rw [List.length_cons]
    constructor
    · intro e; have := ih.2 (by omega); omega
    · intro e; have := ih.1 (by omega); omega

/-- `c − a` for `k` fields, from its value for none. -/
def gap (d : Int) : Nat → Int
  | 0 => d
  | k + 1 => factorial k - gap d k

theorem Glued.gap (h : Glued ws xs rs) (hn : xs.Nodup) : ∀ {S : List α}, S.Nodup → (∀ y ∈ S, y ∈ xs) →
    (tails S ws : Int) - tails S rs = gap ((tails [] ws : Int) - tails [] rs) S.length
  | [], _, _ => rfl
  | x :: S, hS, hs => by
    obtain ⟨hx, hS'⟩ := List.nodup_cons.mp hS
    have ih := Glued.gap h hn hS' fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have s := h.support hn hS hs List.mem_cons_self
    rw [without_head hx, List.length_cons, Nat.add_sub_cancel] at s
    rw [List.length_cons, Support.gap, ← ih]
    omega

/-- Two sets with the same number of fields. -/
theorem Glued.same_size (h : Glued ws xs rs) (hn : xs.Nodup) {T : List α} (hS : S.Nodup) (hs : ∀ y ∈ S, y ∈ xs)
    (hT : T.Nodup) (ht : ∀ y ∈ T, y ∈ xs) (e : S.length = T.length) :
    tails S ws + tails T rs = tails T ws + tails S rs := by
  have a := h.gap hn hS hs
  have b := h.gap hn hT ht
  rw [e] at a
  omega

/-! ## Short lists of the surplus -/

theorem exact_nil {w : List α} : exact [] w = true ↔ w = [] := by
  rw [exact_iff]
  refine ⟨fun h => ?_, fun e => e ▸ fun _ => Iff.rfl⟩
  cases w with
  | nil => rfl
  | cons x w => exact absurd ((h x).mp List.mem_cons_self) List.not_mem_nil

theorem exact_one {x : α} {w : List α} (hw : w.Nodup) (h : exact [x] w = true) : w = [x] := by
  have h := exact_iff.mp h
  match w, hw, h with
  | [], _, h => exact absurd ((h x).mpr List.mem_cons_self) List.not_mem_nil
  | [y], _, h => rw [List.mem_singleton.mp ((h y).mp List.mem_cons_self)]
  | y :: z :: w, hw, h =>
    have hy := List.mem_singleton.mp ((h y).mp List.mem_cons_self)
    have hz := List.mem_singleton.mp ((h z).mp (List.mem_cons_of_mem _ List.mem_cons_self))
    exact absurd (hy.trans hz.symm ▸ List.mem_cons_self) (List.nodup_cons.mp hw).1

theorem exact_two {x y : α} {w : List α} (hw : w.Nodup) (ne : x ≠ y) (h : exact [x, y] w = true) :
    w = [x, y] ∨ w = [y, x] := by
  have h := exact_iff.mp h
  match w, hw, h with
  | [], _, h => exact absurd ((h x).mpr List.mem_cons_self) List.not_mem_nil
  | z :: w, hw, h =>
    obtain ⟨hz, hw⟩ := List.nodup_cons.mp hw
    have rest : ∀ a b : α, a ≠ b → z = a → (∀ u, u ∈ z :: w ↔ u = a ∨ u = b) → w = [b] := by
      rintro a b ne rfl h
      refine exact_one hw (exact_iff.mpr fun u => ⟨fun hu => ?_, fun hu => ?_⟩)
      · exact List.mem_singleton.mpr (((h u).mp (List.mem_cons_of_mem _ hu)).resolve_left fun e => hz (e ▸ hu))
      · cases List.mem_singleton.mp hu
        exact (List.mem_cons.mp ((h b).mpr (.inr rfl))).resolve_left ne.symm
    have h' : ∀ u, u ∈ z :: w ↔ u = x ∨ u = y := fun u => by rw [h u, List.mem_cons, List.mem_singleton]
    rcases (h' z).mp List.mem_cons_self with e | e
    · exact .inl (by rw [rest x y ne e h', e])
    · exact .inr (by rw [rest y x ne.symm e fun u => (h' u).trans or_comm, e])

/-- A list of tails none of which is there twice has at most as many of a kind as that kind has members. -/
theorem tails_le {S : List α} {as : List (List α)} (hw : ws.Nodup) (h : ∀ w ∈ ws, exact S w = true → w ∈ as) :
    tails S ws ≤ as.length := by
  rw [tails, List.countP_eq_length_filter]
  exact length_le_of_nodup (hw.sublist List.filter_sublist) fun w hm => h w (List.mem_filter.mp hm).1
    (List.mem_filter.mp hm).2

theorem empty_le (hw : ws.Nodup) : tails [] ws ≤ 1 :=
  tails_le (as := [[]]) hw fun _ _ h => List.mem_singleton.mpr (exact_nil.mp h)

theorem empty_zero : tails [] ws = 0 ↔ [] ∉ ws := by
  rw [tails_zero]
  exact ⟨fun h hm => h [] hm rfl, fun h w hm e => h (exact_nil.mp e ▸ hm)⟩

/-- **For each field `x`, only one of the empty list and the lists of `x` alone is in the surplus, and once.** -/
theorem Glued.short_room (h : Glued ws xs rs) (hn : xs.Nodup) (hw : ws.Nodup) (hd : ∀ w ∈ ws, w.Nodup) {x : α}
    (hx : x ∈ xs) : tails [x] rs + tails [] rs ≤ 1 := by
  have a := (h.level hn (S := [x]) (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) fun y hy =>
    List.mem_singleton.mp hy ▸ hx).2 rfl
  have b := tails_le (S := [x]) (as := [[x]]) hw fun w hm h => List.mem_singleton.mpr (exact_one (hd w hm) h)
  have c := empty_le hw
  have : Support.level [x].length = 1 := rfl
  have : [[x]].length = 1 := rfl
  omega

/-- **A surplus of one field is a tail.** -/
theorem Glued.single_there (h : Glued ws xs rs) (hn : xs.Nodup) (hw : ws.Nodup) (hd : ∀ w ∈ ws, w.Nodup) {x : α}
    (hx : x ∈ xs) (hr : [x] ∈ rs) : [x] ∈ ws := by
  refine Decidable.byContradiction fun no => ?_
  have a := (h.level hn (S := [x]) (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) fun y hy =>
    List.mem_singleton.mp hy ▸ hx).2 rfl
  have b := tails_le (S := [x]) (as := []) hw fun w hm h => absurd (exact_one (hd w hm) h ▸ hm) no
  have c := empty_le hw
  have d := tails_pos hr
  have : Support.level [x].length = 1 := rfl
  have : ([] : List (List α)).length = 0 := rfl
  omega

/-- The empty list in the surplus is there once, it is a tail, and no list of the surplus has only one field. -/
theorem Glued.empty_once (h : Glued ws xs rs) (hn : xs.Nodup) (hw : ws.Nodup) (hd : ∀ w ∈ ws, w.Nodup)
    (h₁ : xs ≠ []) (hr : [] ∈ rs) : tails [] rs = 1 ∧ [] ∈ ws ∧ ∀ x ∈ xs, [x] ∉ rs := by
  have p := tails_pos hr
  have one : ∀ x ∈ xs, tails [x] rs + tails [] rs ≤ 1 := fun x hx => h.short_room hn hw hd hx
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs h₁
  refine ⟨by have := one x hx; omega, Decidable.byContradiction fun no => ?_, fun y hy hm => ?_⟩
  · have a := (h.level hn (S := [x]) (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) fun y hy =>
      List.mem_singleton.mp hy ▸ hx).2 rfl
    have b := tails_le (S := [x]) (as := [[x]]) hw fun w hm h => List.mem_singleton.mpr (exact_one (hd w hm) h)
    have c := empty_zero.mpr no
    have : Support.level [x].length = 1 := rfl
    have : [[x]].length = 1 := rfl
    omega
  · have := one y hy
    have := tails_pos hm
    omega

/-- **Two fields**: their lists in the surplus, with multiplicity, and the empty tail. -/
theorem Glued.pair_count (h : Glued ws xs rs) (hn : xs.Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) :
    tails [x, y] ws + tails [] rs = tails [x, y] rs + tails [] ws := by
  have := (h.level hn (S := [x, y]) (List.nodup_cons.mpr ⟨fun h => ne (List.mem_singleton.mp h),
    List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩) fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact List.mem_singleton.mp hz ▸ hy).1 (rfl : 2 % 2 = 0)
  have : Support.level [x, y].length = 0 := rfl
  omega

/-- **A surplus of two fields is a tail**, if the empty list is a tail and isn't in the surplus. Otherwise both orders
would have to be there. -/
theorem Glued.pair_there (h : Glued ws xs rs) (hn : xs.Nodup) (hw : ws.Nodup) (hd : ∀ w ∈ ws, w.Nodup)
    (ho : [] ∈ ws) (hr : [] ∉ rs) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) (hm : [x, y] ∈ rs) :
    [x, y] ∈ ws := by
  refine Decidable.byContradiction fun no => ?_
  have a := h.pair_count hn hx hy ne
  have b := tails_le (S := [x, y]) (as := [[y, x]]) hw fun w hm h =>
    (exact_two (hd w hm) ne h).elim (fun e => absurd (e ▸ hm) no) fun e => List.mem_singleton.mpr e
  have c := tails_pos ho
  have d := empty_zero.mpr hr
  have e := tails_pos hm
  have : [[y, x]].length = 1 := rfl
  omega

/-- **If a list of the surplus is no tail, it has three fields or more.** The empty list is a tail and isn't in the
surplus. The case that it is in both is `Glued.empty_once`. -/
theorem Glued.long (h : Glued ws xs rs) (hn : xs.Nodup) (hw : ws.Nodup) (hd : ∀ w ∈ ws, w.Nodup) (ho : [] ∈ ws)
    (hr : [] ∉ rs) {r : List α} (hm : r ∈ rs) (hnr : r.Nodup) (hs : ∀ x ∈ r, x ∈ xs) (no : r ∉ ws) : 3 ≤ r.length :=
  match r, hm, hnr, hs, no with
  | [], hm, _, _, _ => absurd hm hr
  | [_], hm, _, hs, no => absurd (h.single_there hn hw hd (hs _ List.mem_cons_self) hm) no
  | [_, _], hm, hnr, hs, no => absurd (h.pair_there hn hw hd ho hr (hs _ List.mem_cons_self)
      (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun e => (List.nodup_cons.mp hnr).1 (e ▸ List.mem_cons_self)) hm) no
  | _ :: _ :: _ :: _, _, _, _, _ => Nat.le_add_left ..

end Cleap.Trace.Obs.FieldsEnv.Support
