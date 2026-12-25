import Cleap.Bridge.REP24Regions
library_module bridge

/-!
# Cleap.Bridge.REP24Count: assignments, occurrences and values are three counts (step REP24)

doc/TASK-LEAN-AFTER-554.md, "REP24"; doc/DESIGN.md D24, Q22.

A **world** lists finitely many choices, each once, with its number of alternatives. A total assignment (`Total W`) takes one
alternative of each. A program is **choice-only** in `W` (`ChoiceOnly`) if its search tree asks only for choices of `W`, with
that number of alternatives and no arguments, and never posts a guard.

* `size W` is the number of assignments, and `share W D` the number of those that a path `D` stands for: the product of the
  alternatives of the choices that `D` didn't demand (`count_share`).
* **Nothing is lost and nothing counted twice** (`one_place`, `shares_sum`): each assignment satisfies exactly one map of a
  round's account, so the shares of answers, failures, cuts and waiting paths add up to `size W`, at any fuel and any budget.
  One visit of the runtime's search keeps this sum (`visit_share`).
* **The count of assignments with the value `v`** (`count_value`) is the sum of the shares of the answers with the value `v`,
  if no path waits. If some do, it lies between that sum and that sum with the waiting shares added (`count_bounds`).
* So **values ≤ occurrences ≤ assignments** (`values_le`, `occurrences_le`), and the last two agree exactly when every answer
  has demanded every choice that has more than one alternative (`occurrences_eq_iff`, `share_eq_one_iff`).
-/

namespace Cleap.REP24

open KicsLean

/-! ## Worlds and total assignments -/

/-- Choices with their numbers of alternatives. -/
abbrev World := List (ID × Nat)

/-- One alternative for each choice of the world. An alternative that doesn't exist can't be written. -/
@[reducible] def Total : World → Type
  | [] => Unit
  | (_, n) :: W => Fin n × Total W

/-- All of them. -/
def all : (W : World) → List (Total W)
  | [] => [()]
  | (_, n) :: W => (List.finRange n).flatMap fun k => (all W).map fun ρ => (k, ρ)

def size : World → Nat
  | [] => 1
  | (_, n) :: W => n * size W

namespace Total

/-- The alternative of a choice; 0 for an ID outside the world. -/
def pick : (W : World) → Total W → ID → Nat
  | [], _, _ => 0
  | (i, _) :: W, (k, ρ), j => if j = i then k.val else pick W ρ j

/-- The assignment as a valuation of the library: a choice takes its alternative, with no arguments. -/
def val {W : World} (ρ : Total W) : Valuation := fun i => .app (ρ.pick W i) []

theorem coherent {W : World} (ρ : Total W) : Coherent ρ.val := fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem pick_lt : ∀ {W : World}, (W.map Prod.fst).Nodup → ∀ (ρ : Total W) {i : ID} {n : Nat}, (i, n) ∈ W →
    ρ.pick W i < n
  | [], _, _, _, _, h => nomatch h
  | (j, m) :: W, hW, (k, ρ), i, n, h => by
    rw [List.map_cons, List.nodup_cons] at hW
    simp only [pick]
    rcases List.mem_cons.mp h with h | h
    · cases h; rw [ite_eq_left rfl]; exact k.isLt
    · rw [ite_eq_right fun e : i = j => hW.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) (a := (i, n)) h)]; exact pick_lt hW.2 ρ h

theorem holds_iff {W : World} (ρ : Total W) (i : ID) (k : Nat) :
    (Decision.ctor k 0).holds ρ.val i = true ↔ ρ.pick W i = k := by
  rw [Decision.holds_ctor_iff]
  exact ⟨fun ⟨_, h, _⟩ => by cases h; rfl, fun h => ⟨[], by rw [← h]; rfl, rfl⟩⟩

end Total

theorem sum_const {γ : Type} (n : Nat) : ∀ l : List γ, (l.map fun _ => n).sum = l.length * n
  | [] => (Nat.zero_mul n).symm
  | _ :: l => by rw [List.map_cons, List.sum_cons, sum_const n l, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem all_length : ∀ W : World, (all W).length = size W
  | [] => rfl
  | (_, n) :: W => by
    simp only [all, size, List.length_flatMap, List.length_map, all_length W, sum_const, List.length_finRange]

/-- The list has every assignment. -/
theorem mem_all : ∀ {W : World} (ρ : Total W), ρ ∈ all W
  | [], () => List.mem_singleton_self _
  | (_, _) :: _, (k, ρ) => List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map_of_mem (mem_all ρ)⟩

/-- The list has none twice, so its length is the number of assignments. -/
theorem all_nodup : ∀ W : World, (all W).Nodup
  | [] => List.pairwise_singleton _ _
  | (_, n) :: W => by
    refine List.pairwise_flatMap.mpr ⟨fun k _ => ?_, (List.nodup_finRange n).imp fun hk x hx y hy e => ?_⟩
    · exact List.pairwise_map.mpr ((all_nodup W).imp fun h e => h (congrArg Prod.snd e))
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact hk (congrArg Prod.fst e)

/-! ## The share of a path -/

/-- **How many assignments a path stands for**: the product of the alternatives of the choices it didn't demand. -/
def share : World → DecisionMap → Nat
  | [], _ => 1
  | (i, n) :: W, D => (if (D.lookup i).isSome then 1 else n) * share W D

/-- A map that the search of a choice-only program can build: a choice of the world at most once, with an alternative it has. -/
structure Fits (W : World) (D : DecisionMap) : Prop where
  nodup : (D.map Prod.fst).Nodup
  entry : ∀ e ∈ D, ∃ k n, e.2 = .ctor k 0 ∧ (e.1, n) ∈ W ∧ k < n

theorem Fits.nil (W : World) : Fits W [] := ⟨List.nodup_nil, fun _ h => nomatch h⟩

/-- Whether the alternative `k` agrees with what a path decided for a choice, if it decided it. -/
def allows : Option Decision → Nat → Bool
  | some (.ctor k' _), k => decide (k' = k)
  | _, _ => true

/-- Agreement with a path, read along the world. -/
def follows : (W : World) → DecisionMap → Total W → Bool
  | [], _, _ => true
  | (i, _) :: W, D, (k, ρ) => allows (D.lookup i) k.val && follows W D ρ

theorem follows_iff (D : DecisionMap) : ∀ {W : World}, (W.map Prod.fst).Nodup → ∀ ρ : Total W,
    follows W D ρ = true ↔ ∀ i n, (i, n) ∈ W → ∀ k a, D.lookup i = some (.ctor k a) → ρ.pick W i = k
  | [], _, _ => ⟨fun _ _ _ h => (nomatch h), fun _ => rfl⟩
  | (j, m) :: W, hW, (k, ρ) => by
    rw [List.map_cons, List.nodup_cons] at hW
    simp only [follows, Bool.and_eq_true, follows_iff D hW.2 ρ]
    constructor
    · rintro ⟨h₁, h₂⟩ i n h k' a hl
      simp only [Total.pick]
      rcases List.mem_cons.mp h with h | h
      · cases h
        rw [ite_eq_left rfl]
        rw [hl] at h₁
        exact (of_decide_eq_true h₁).symm
      · rw [ite_eq_right fun e : i = j => hW.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) (a := (i, n)) h)]
        exact h₂ i n h k' a hl
    · intro h
      constructor
      · cases hl : D.lookup j with
        | none => rfl
        | some d => cases d with
          | alias => rfl
          | ctor k' a =>
            have := h j m List.mem_cons_self k' a hl
            simp only [Total.pick] at this
            rw [ite_eq_left trivial] at this
            exact decide_eq_true this.symm
      · intro i n hi k' a hl
        have := h i n (List.mem_cons_of_mem _ hi) k' a hl
        simp only [Total.pick] at this
        rwa [ite_eq_right fun e : i = j => hW.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) (a := (i, n)) hi)] at this

/-- For a map that fits, that is the library's `ρ ⊨ D`. -/
theorem follows_eq {W : World} (hW : (W.map Prod.fst).Nodup) {D : DecisionMap} (hD : Fits W D) (ρ : Total W) :
    satB ρ.val D = follows W D ρ := by
  rw [Bool.eq_iff_iff, satB_iff, follows_iff D hW]
  constructor
  · intro h i n _ k a hl
    have hm := DecisionMap.lookup_mem hl
    obtain ⟨k', _, e, _⟩ := hD.entry _ hm
    have h' := h _ hm
    dsimp only at e h'
    rw [e] at h'
    cases e
    exact (ρ.holds_iff i k).mp h'
  · rintro h ⟨i, d⟩ hm
    obtain ⟨k, n, e, hi, _⟩ := hD.entry _ hm
    dsimp only at e hi ⊢
    subst e
    exact (ρ.holds_iff i k).mpr (h i n hi k 0 (DecisionMap.lookup_of_mem hD.nodup hm))

theorem sum_pick (w : Nat) (k : Nat) : ∀ {l : List Nat}, l.Nodup → k ∈ l →
    (l.map fun j => if k = j then w else 0).sum = w
  | [], _, h => nomatch h
  | j :: l, hl, h => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    by_cases e : k = j
    · subst e
      have : (l.map fun j => if k = j then w else 0) = l.map fun _ => 0 :=
        List.map_congr_left fun j hj => ite_eq_right fun e : k = j => hl.1 (e ▸ hj)
      rw [this, sum_const, Nat.mul_zero, ite_eq_left rfl]; rfl
    · rw [ite_eq_right e, Nat.zero_add]
      exact sum_pick w k hl.2 ((List.mem_cons.mp h).resolve_left e)

theorem count_follows (D : DecisionMap) : ∀ W : World,
    (∀ i n, (i, n) ∈ W → ∀ d, D.lookup i = some d → ∃ k a, d = .ctor k a ∧ k < n) →
      (all W).countP (follows W D) = share W D
  | [], _ => rfl
  | (i, n) :: W, h => by
    have ih := count_follows D W fun j m hj => h j m (List.mem_cons_of_mem _ hj)
    have part : ∀ k : Fin n, ((all W).map fun ρ => ((k, ρ) : Total ((i, n) :: W))).countP (follows ((i, n) :: W) D) =
        if allows (D.lookup i) k.val then share W D else 0 := by
      intro k
      rw [List.countP_map, ← ih]
      cases hk : allows (D.lookup i) k.val with
      | true =>
        rw [ite_eq_left rfl]
        exact List.countP_congr fun ρ _ => by simp only [Function.comp, follows, hk, Bool.true_and]
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        refine countP_zero fun ρ _ hρ => ?_
        simp only [Function.comp, follows, hk, Bool.false_and, Bool.false_eq_true] at hρ
    have key : (all ((i, n) :: W)).countP (follows ((i, n) :: W) D) = ((List.finRange n).map fun k =>
        if allows (D.lookup i) k.val then share W D else 0).sum := by
      show List.countP _ (List.flatMap _ _) = _
      rw [List.countP_flatMap]
      exact congrArg List.sum (List.map_congr_left fun k _ => part k)
    rw [key]
    simp only [share]
    cases hl : D.lookup i with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      show ((List.finRange n).map fun _ => share W D).sum = _
      rw [sum_const, List.length_finRange]
    | some d =>
      obtain ⟨k', a, rfl, hk⟩ := h i n List.mem_cons_self d hl
      simp only [Option.isSome_some, ite_true, Nat.one_mul]
      have : ((List.finRange n).map fun k : Fin n => if k' = k.val then share W D else 0) =
          (((List.finRange n).map Fin.val).map fun j => if k' = j then share W D else 0) := by
        rw [List.map_map]; rfl
      refine (congrArg List.sum (List.map_congr_left fun k _ => ?_)).trans ((congrArg List.sum this).trans ?_)
      · show (if decide (k' = k.val) = true then share W D else 0) = _
        by_cases h : k' = k.val
        · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
        · rw [ite_eq_right h, ite_eq_right fun h' => h (of_decide_eq_true h')]
      refine sum_pick _ k' ?_ (List.mem_map.mpr ⟨⟨k', hk⟩, List.mem_finRange _, rfl⟩)
      exact List.pairwise_map.mpr ((List.nodup_finRange n).imp fun h e => h (Fin.eq_of_val_eq e))

/-- **`share` counts the region**: it is the number of assignments that satisfy the map. -/
theorem count_share {W : World} (hW : (W.map Prod.fst).Nodup) {D : DecisionMap} (hD : Fits W D) :
    (all W).countP (fun ρ => satB ρ.val D) = share W D := by
  rw [List.countP_congr fun ρ _ => by rw [follows_eq hW hD]]
  refine count_follows D W fun i n hi d hl => ?_
  obtain ⟨k, m, e, hm, hk⟩ := hD.entry _ (DecisionMap.lookup_mem hl)
  dsimp only at e hm
  have : ∀ {W : World}, (W.map Prod.fst).Nodup → (i, n) ∈ W → (i, m) ∈ W → n = m := by
    intro W hW h h'
    induction W with
    | nil => cases h
    | cons e W ih =>
      rw [List.map_cons, List.nodup_cons] at hW
      rcases List.mem_cons.mp h with e₁ | h₁ <;> rcases List.mem_cons.mp h' with e₂ | h₂
      · exact congrArg Prod.snd (e₁.trans e₂.symm)
      · exact (hW.1 (e₁ ▸ List.mem_map_of_mem (f := Prod.fst) (a := (i, m)) h₂)).elim
      · exact (hW.1 (e₂ ▸ List.mem_map_of_mem (f := Prod.fst) (a := (i, n)) h₁)).elim
      · exact ih hW.2 h₁ h₂
  exact ⟨k, 0, e, this hW hi hm ▸ hk⟩

/-- A path stands for one assignment at least, if every choice has an alternative. -/
theorem share_pos (D : DecisionMap) : ∀ {W : World}, (∀ e ∈ W, 0 < e.2) → 0 < share W D
  | [], _ => Nat.one_pos
  | (i, n) :: W, h => by
    refine Nat.mul_pos ?_ (share_pos D fun e he => h e (List.mem_cons_of_mem _ he))
    split
    · exact Nat.one_pos
    · exact h _ List.mem_cons_self

theorem mul_one_iff {a b : Nat} : a * b = 1 ↔ a = 1 ∧ b = 1 :=
  ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩, fun ⟨h, h'⟩ => by rw [h, h']⟩

/-- **A path stands for exactly one assignment** when it demanded every choice that has more than one alternative. -/
theorem share_eq_one_iff (D : DecisionMap) : ∀ {W : World},
    share W D = 1 ↔ ∀ i n, (i, n) ∈ W → n ≠ 1 → (D.lookup i).isSome = true
  | [] => ⟨fun _ _ _ h => (nomatch h), fun _ => rfl⟩
  | (i, n) :: W => by
    simp only [share, mul_one_iff, share_eq_one_iff D (W := W)]
    constructor
    · rintro ⟨h₁, h₂⟩ j m h hm
      rcases List.mem_cons.mp h with h | h
      · cases h
        split at h₁
        · assumption
        · exact (hm h₁).elim
      · exact h₂ j m h hm
    · intro h
      refine ⟨?_, fun j m hj => h j m (List.mem_cons_of_mem _ hj)⟩
      split
      · rfl
      · rename_i hl
        exact Decidable.by_contra fun hn => hl (h i n List.mem_cons_self hn)

/-! ## Counting twice -/

theorem sum_zero {γ : Type} (l : List γ) : (l.map fun _ => 0).sum = 0 := by rw [sum_const, Nat.mul_zero]

theorem sum_add {γ : Type} (f g : γ → Nat) : ∀ l : List γ, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, sum_add f g l]
    exact Nat.add_add_add_comm _ _ _ _

theorem countP_sum {γ : Type} (p : γ → Bool) : ∀ l : List γ, l.countP p = (l.map fun x => (p x).toNat).sum
  | [] => rfl
  | x :: l => by
    rw [List.countP_cons, List.map_cons, List.sum_cons, countP_sum p l, Nat.add_comm]
    cases p x <;> rfl

/-- The pairs `(x, y)` with `p x y`, counted by rows and by columns. -/
theorem count_swap {γ δ : Type} (p : γ → δ → Bool) (xs : List γ) : ∀ ys : List δ,
    (ys.map fun y => xs.countP (p · y)).sum = (xs.map fun x => ys.countP (p x)).sum
  | [] => (sum_zero xs).symm
  | y :: ys => by
    rw [List.map_cons, List.sum_cons, count_swap p xs ys, countP_sum, ← sum_add]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [List.countP_cons, Nat.add_comm]
    cases p x y <;> rfl

theorem sum_le {γ : Type} {f g : γ → Nat} : ∀ {l : List γ}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | _ :: _, h => Nat.add_le_add (h _ List.mem_cons_self) (sum_le fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## Choice-only programs -/

/-- What a probe may ask in a world. -/
def Asks {α : Type} (W : World) : Probe α → Prop
  | .need i ars => ∃ n, (i, n) ∈ W ∧ ars = List.replicate n 0
  | .assume .. => False
  | _ => True

section Tree

variable {α : Type} [Normalize α]

/-- **The program is choice-only in `W`**: its search asks for nothing but choices of `W`. One ID always comes with the same
number of alternatives. -/
def ChoiceOnly (W : World) (t : α) : Prop := ∀ d, ∀ D ∈ levels t d, Asks W (Normalize.probe D t)

/-- The same, computed on a tree of finite depth. -/
def asksB (W : World) : Probe α → Bool
  | .need i ars => W.any fun e => e.1 == i && ars == List.replicate e.2 0
  | .assume .. => false
  | _ => true

def closedB (W : World) (t : α) : Nat → List DecisionMap → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | d + 1, l => l.all (fun D => asksB W (Normalize.probe D t)) && closedB W t d (l.flatMap (kids t))

omit [Normalize α] in
theorem asks_of_asksB {W : World} : ∀ {p : Probe α}, asksB W p = true → Asks W p
  | .value _, _ | .fail, _ | .cut, _ => trivial
  | .assume .., h => nomatch h
  | .need i ars, h => by
    obtain ⟨⟨j, n⟩, he, h⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true] at h
    obtain rfl := eq_of_beq h.1
    exact ⟨n, he, eq_of_beq h.2⟩

/-- **A computed check of `ChoiceOnly`** for a program whose tree ends above depth `m`. -/
theorem choiceOnly_of_closedB {W : World} {t : α} {m : Nat} (h : closedB W t m [[]] = true) : ChoiceOnly W t := by
  have empty : ∀ {d}, levels t d = [] → ∀ e, levels t (d + e) = [] := fun {d} hd e => by
    induction e with
    | zero => exact hd
    | succ e ih => show (levels t (d + e)).flatMap (kids t) = []; rw [ih]; rfl
  have go : ∀ (m d : Nat), closedB W t m (levels t d) = true → ∀ e, ∀ D ∈ levels t (d + e), Asks W (Normalize.probe D t) := by
    intro m
    induction m with
    | zero =>
      intro d h e D hD
      cases hl : levels t d with
      | nil => rw [empty hl e] at hD; cases hD
      | cons => rw [hl] at h; cases h
    | succ m ih =>
      intro d h e D hD
      cases hl : levels t d with
      | nil => rw [empty hl e] at hD; cases hD
      | cons E l =>
        have h' : ((levels t d).all fun D => asksB W (Normalize.probe D t)) = true ∧
            closedB W t m (levels t (d + 1)) = true := by
          rw [hl] at h
          simp only [closedB, Bool.and_eq_true] at h
          rw [show levels t (d + 1) = (levels t d).flatMap (kids t) from rfl, hl]
          exact h
        cases e with
        | zero => exact asks_of_asksB (List.all_eq_true.mp h'.1 D hD)
        | succ e =>
          refine ih (d + 1) h'.2 e D ?_
          rw [Nat.succ_add]; exact hD
  intro d D hD
  exact go m 0 h d D (by rw [Nat.zero_add]; exact hD)

theorem mem_branches {i : ID} {D E : DecisionMap} : ∀ {n k : Nat}, E ∈ branchMaps i D k (List.replicate n 0) →
    ∃ j, k ≤ j ∧ j < k + n ∧ E = (i, .ctor j 0) :: D
  | 0, _, h => nomatch h
  | n + 1, k, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨k, Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos n), rfl⟩
    · obtain ⟨j, h₁, h₂, rfl⟩ := mem_branches h
      exact ⟨j, Nat.le_of_succ_le h₁, by omega, rfl⟩

theorem Fits.kids [OpenSteps α] {W : World} {t : α} {D E : DecisionMap} (hD : Fits W D)
    (ha : Asks W (Normalize.probe D t)) (hE : E ∈ KicsLean.kids t D) : Fits W E := by
  refine ⟨(kids_grows hE).nodup hD.nodup, ?_⟩
  unfold KicsLean.kids at hE
  cases hp : Normalize.probe D t with
  | need i ars =>
    rw [hp] at hE ha
    obtain ⟨n, hi, rfl⟩ := ha
    obtain ⟨j, _, hj, rfl⟩ := mem_branches hE
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨j, n, rfl, hi, by omega⟩
    · exact hD.entry e he
  | assume => rw [hp] at ha; exact ha.elim
  | _ => rw [hp] at hE; cases hE

theorem count_branches {W : World} (ρ : Total W) (i : ID) (D : DecisionMap) : ∀ (n k : Nat),
    (branchMaps i D k (List.replicate n 0)).countP (satB ρ.val) =
      if satB ρ.val D = true ∧ k ≤ ρ.pick W i ∧ ρ.pick W i < k + n then 1 else 0
  | 0, k => by rw [ite_eq_right fun h => by omega]; rfl
  | n + 1, k => by
    have hc : satB ρ.val ((i, .ctor k 0) :: D) = true ↔ ρ.pick W i = k ∧ satB ρ.val D = true := by
      rw [satB_iff, satB_iff, ← ρ.holds_iff]
      exact ⟨fun h => ⟨h _ List.mem_cons_self, fun e he => h e (List.mem_cons_of_mem _ he)⟩,
        fun ⟨h, h'⟩ e he => (List.mem_cons.mp he).elim (fun e' => e' ▸ h) (h' e)⟩
    show (((i, .ctor k 0) :: D) :: branchMaps i D (k + 1) (List.replicate n 0)).countP _ = _
    rw [List.countP_cons, count_branches ρ i D n (k + 1)]
    by_cases hs : satB ρ.val D = true
    · by_cases hk : ρ.pick W i = k
      · rw [ite_eq_right (by omega), ite_eq_left (hc.mpr ⟨hk, hs⟩), ite_eq_left ⟨hs, by omega, by omega⟩]
      · rw [ite_eq_right fun h => hk (hc.mp h).1, Nat.add_zero]
        by_cases h : k + 1 ≤ ρ.pick W i ∧ ρ.pick W i < k + 1 + n
        · rw [ite_eq_left ⟨hs, h⟩, ite_eq_left ⟨hs, Nat.le_of_succ_le h.1, Nat.lt_of_lt_of_eq h.2 (Nat.succ_add_eq_add_succ k n)⟩]
        · rw [ite_eq_right fun h' => h h'.2, ite_eq_right fun h' => h
            ⟨Nat.lt_of_le_of_ne h'.2.1 (Ne.symm hk), Nat.lt_of_lt_of_eq h'.2.2 (Nat.succ_add_eq_add_succ k n).symm⟩]
    · rw [ite_eq_right fun h => hs h.1, ite_eq_right fun h => hs (hc.mp h).2, ite_eq_right fun h => hs h.1]

/-- **A node hands each of its assignments to one child**, if it has children. -/
theorem kids_count {W : World} (hW : (W.map Prod.fst).Nodup) {t : α} {D : DecisionMap}
    (ha : Asks W (Normalize.probe D t)) (he : ¬ Ends (Normalize.probe D t)) (ρ : Total W) :
    (kids t D).countP (satB ρ.val) = (satB ρ.val D).toNat := by
  unfold kids
  cases hp : Normalize.probe D t with
  | need i ars =>
    rw [hp] at ha
    obtain ⟨n, hi, rfl⟩ := ha
    have hn := Total.pick_lt hW ρ hi
    show (branchMaps i D 0 _).countP _ = _
    rw [count_branches]
    cases satB ρ.val D with
    | false => rw [ite_eq_right fun h => nomatch h.1]; rfl
    | true => rw [ite_eq_left ⟨rfl, Nat.zero_le _, by omega⟩]; rfl
  | assume => rw [hp] at ha; exact ha.elim
  | _ => rw [hp] at he; exact (he trivial).elim

/-- **One visit of the runtime's search keeps the shares**: a node with children has the share that its children have
together. -/
theorem visit_share [OpenSteps α] {W : World} (hW : (W.map Prod.fst).Nodup) {t : α} {D : DecisionMap} (r : Result α)
    (hD : Fits W D) (ha : Asks W (Normalize.probe D t)) (he : ¬ Ends (Normalize.probe D t)) :
    ((visit t D r).1.map (share W)).sum = share W D := by
  show ((kids t D).map (share W)).sum = _
  rw [← count_share hW hD, ← List.map_congr_left fun E hE => count_share hW (hD.kids ha hE), count_swap, countP_sum]
  exact congrArg List.sum (List.map_congr_left fun ρ _ => kids_count hW ha he ρ)

variable [OpenSteps α] {W : World} (hW : (W.map Prod.fst).Nodup) {t : α} (hC : ChoiceOnly W t) (budget : Nat)

include hC in
theorem round_fits : ∀ D ∈ everywhere (round t budget), Fits W D := by
  have : ∀ D ∈ everywhere (round t budget), (∃ d, D ∈ levels t d) ∧ Fits W D := by
    refine round_keeps t budget (fun l q => ∀ D ∈ l.maps ++ q, (∃ d, D ∈ levels t d) ∧ Fits W D)
      (fun D hD => by cases List.mem_singleton.mp hD; exact ⟨⟨0, List.mem_singleton_self _⟩, .nil W⟩)
      fun l D rest h E hE => ?_
    have hD := h D (List.mem_append_right _ List.mem_cons_self)
    rcases List.mem_append.mp hE with hE | hE
    · by_cases he : Ends (Normalize.probe D t)
      · rcases List.mem_cons.mp ((file_maps_of_ends l D he).mem_iff.mp hE) with rfl | hE
        · exact hD
        · exact h E (List.mem_append_left _ hE)
      · rw [file_of_not_ends l D he] at hE
        exact h E (List.mem_append_left _ hE)
    · rcases List.mem_append.mp hE with hE | hE
      · exact h E (List.mem_append_right _ (List.mem_cons_of_mem _ hE))
      · obtain ⟨⟨d, hd⟩, hf⟩ := hD
        exact ⟨⟨d + 1, List.mem_flatMap.mpr ⟨D, hd, hE⟩⟩, hf.kids (hC d D hd) hE⟩
  exact fun D hD => (this D hD).2

include hW hC in
/-- **Each assignment has exactly one place**: one map of the account that it satisfies, whether that is an answer, a failure,
a cut or a waiting path. -/
theorem one_place (ρ : Total W) : (everywhere (round t budget)).countP (satB ρ.val) = 1 := by
  refine Nat.le_antisymm (at_most_one t budget ρ.val) (List.countP_pos_iff.mpr ?_)
  obtain ⟨D, hD, _, h⟩ := round_covers t budget (fun D => (∃ d, D ∈ levels t d) ∧ satB ρ.val D = true)
    ⟨⟨0, List.mem_singleton_self _⟩, rfl⟩ fun D ⟨⟨d, hd⟩, hs⟩ => by
      by_cases he : Ends (Normalize.probe D t)
      · exact .inl he
      · have hk := kids_count hW (hC d D hd) he ρ
        rw [hs] at hk
        obtain ⟨E, hE, h⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_eq Nat.one_pos hk.symm)
        exact .inr ⟨E, hE, ⟨d + 1, List.mem_flatMap.mpr ⟨D, hd, hE⟩⟩, h⟩
  exact ⟨D, hD, h⟩

include hW hC in
/-- **The shares of all paths add up to the size of the world**, at any fuel and any budget. -/
theorem shares_sum : ((everywhere (round t budget)).map (share W)).sum = size W := by
  rw [← List.map_congr_left fun D hD => count_share hW (round_fits hC budget D hD), count_swap,
    List.map_congr_left fun ρ _ => one_place hW hC budget ρ, sum_const, all_length, Nat.mul_one]

/-! ## Assignments with a value -/

variable {β : Type} [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] (hG : Simulates.Good [] t)

/-- The number of assignments under which `t` has the value `v`, by the library's meaning. It doesn't mention the search. -/
def valued (W : World) (t : α) (v : β) : Nat := (all W).countP fun ρ => decide (Semantics.sem ρ.val t = .value v)

/-- The value of an answer that is ground: it has that value under every valuation. -/
def Reads (g : Answer α → β) (l : List (Answer α)) : Prop := ∀ a ∈ l, ∀ σ, Semantics.sem σ a.value = .value (g a)

/-- The answers with the value `v`: its occurrences. -/
def occurrences (g : Answer α → β) (v : β) (l : List (Answer α)) : List (Answer α) := l.filter fun a => decide (g a = v)

variable {g : Answer α → β} (hg : Reads g (round t budget).1.answers) (v : β)

/-- The shares of a list of answers. -/
def shares (W : World) (l : List (Answer α)) : Nat := (l.map fun a => share W a.map).sum

omit [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] in
include hW hC in
theorem shares_count {l : List (Answer α)} (hl : ∀ a ∈ l, a ∈ (round t budget).1.answers) :
    shares W l = ((all W).map fun ρ => l.countP fun a => satB ρ.val a.map).sum := by
  unfold shares
  rw [← List.map_congr_left fun a ha => count_share hW (round_fits hC budget a.map
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (hl a ha)))))]
  exact count_swap (fun (ρ : Total W) (a : Answer α) => satB ρ.val a.map) (all W) l

omit [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] in
theorem answers_forks : (round t budget).1.answers.Pairwise fun a b => Forks a.map b.map :=
  List.pairwise_map.mp ((List.pairwise_append.mp (List.pairwise_append.mp (round_forks t budget)).1).1)

include hW hC hG hg in
/-- **Counting while paths wait**: the shares of the occurrences of `v` are a lower bound for the assignments with the value
`v`, and with the shares of the waiting paths added they are an upper bound. Failures and cuts count for nothing. -/
theorem count_bounds :
    shares W (occurrences g v (round t budget).1.answers) ≤ valued W t v ∧
    valued W t v ≤ shares W (occurrences g v (round t budget).1.answers) + ((round t budget).2.map (share W)).sum := by
  have hsub : ∀ a ∈ occurrences g v (round t budget).1.answers, a ∈ (round t budget).1.answers :=
    fun a ha => (List.mem_filter.mp ha).1
  have hw : ((round t budget).2.map (share W)).sum = ((all W).map fun ρ => (round t budget).2.countP (satB ρ.val)).sum := by
    rw [← List.map_congr_left fun D hD => count_share hW (round_fits hC budget D (List.mem_append_right _ hD))]
    exact count_swap (fun (ρ : Total W) D => satB ρ.val D) (all W) _
  rw [shares_count hW hC budget hsub, hw, ← sum_add]
  unfold valued
  rw [countP_sum]
  refine ⟨sum_le fun ρ _ => ?_, sum_le fun ρ _ => ?_⟩
  · have h1 : (occurrences g v (round t budget).1.answers).countP (fun a => satB ρ.val a.map) ≤ 1 :=
      countP_le_one (((answers_forks budget).sublist List.filter_sublist).imp fun h h₁ h₂ =>
        h.apart ((satB_iff _ _).mp h₁) ((satB_iff _ _).mp h₂))
    rcases Nat.eq_zero_or_pos ((occurrences g v (round t budget).1.answers).countP fun a => satB ρ.val a.map) with h | h
    · rw [h]; exact Nat.zero_le _
    · obtain ⟨a, ha, hs⟩ := List.countP_pos_iff.mp h
      have hv : Semantics.sem ρ.val t = .value v := by
        rw [answer_sem hG budget (hsub a ha) ρ.coherent ((satB_iff _ _).mp hs), hg a (hsub a ha)]
        exact congrArg Sem.value (of_decide_eq_true (List.mem_filter.mp ha).2)
      rw [decide_eq_true hv]; exact h1
  · by_cases hv : Semantics.sem ρ.val t = .value v
    · rw [decide_eq_true hv]
      rcases placed hG budget ρ.coherent hv with ⟨a, ha, hs, hi⟩ | ⟨D, hD, hs⟩
      · have : g a = v := Sem.value.inj ((hg a ha ρ.val).symm.trans hi)
        exact Nat.le_trans (List.countP_pos_iff.mpr
          ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true this⟩, (satB_iff _ _).mpr hs⟩) (Nat.le_add_right _ _)
      · exact Nat.le_trans (List.countP_pos_iff.mpr ⟨D, hD, (satB_iff _ _).mpr hs⟩) (Nat.le_add_left _ _)
    · rw [decide_eq_false hv]; exact Nat.zero_le _

include hW hC hG hg in
/-- **The assignments with the value `v` are the shares of its occurrences**, if no path waits. A cut by fuel does no harm: the
statement is about the program at that fuel. -/
theorem count_value (hq : (round t budget).2 = []) :
    valued W t v = shares W (occurrences g v (round t budget).1.answers) := by
  have h := count_bounds hW hC budget hG hg v
  rw [hq] at h
  exact Nat.le_antisymm h.2 h.1

omit [Normalize α] [OpenSteps α] [NonDet α] in
theorem shares_reverse (l : List (Answer α)) : shares W l.reverse = shares W l := by
  unfold shares; rw [List.map_reverse, List.sum_reverse]

omit hC hG hg budget in
include hW in
/-- **For the runtime's round**: if its node budget sufficed, the shares of the answers with the value `v` add up to the number
of assignments under which the program means `v`. -/
theorem searchAt_count {P : Program α} {n budget : Nat} (hC : ChoiceOnly W (P n Supply.root))
    (hG : Simulates.Good [] (P n Supply.root)) (hq : (searchAt P n budget).flags.budgetCut = false)
    (hg : Reads g (searchAt P n budget).answers) :
    valued W (P n Supply.root) v = shares W (occurrences g v (searchAt P n budget).answers) := by
  obtain ⟨h₁, _, h₃⟩ := searchAt_round P n budget
  rw [h₁] at hg ⊢
  rw [h₃] at hq
  unfold occurrences
  rw [List.filter_reverse, shares_reverse]
  refine count_value hW hC budget hG (fun a ha => hg a (List.mem_reverse.mpr ha)) v ?_
  cases hr : (round (P n Supply.root) budget).2 with
  | nil => rfl
  | cons => rw [hr] at hq; cases hq

omit [Normalize α] [OpenSteps α] [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] in
/-- **Occurrences ≤ assignments.** -/
theorem occurrences_le (hp : ∀ e ∈ W, 0 < e.2) : ∀ l : List (Answer α), l.length ≤ shares W l
  | [] => Nat.le_refl _
  | a :: l => by
    show l.length + 1 ≤ share W a.map + shares W l
    have h₁ := occurrences_le hp l
    have h₂ := share_pos a.map hp
    omega

omit [Normalize α] [OpenSteps α] [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] in
/-- **They agree exactly when every occurrence stands for one assignment**, that is, demanded every choice with more than one
alternative (`share_eq_one_iff`). -/
theorem occurrences_eq_iff (hp : ∀ e ∈ W, 0 < e.2) : ∀ l : List (Answer α),
    shares W l = l.length ↔ ∀ a ∈ l, share W a.map = 1
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | a :: l => by
    have h₁ := occurrences_le hp l
    have h₂ := share_pos a.map hp
    have ih := occurrences_eq_iff hp l
    show share W a.map + shares W l = l.length + 1 ↔ _
    rw [List.forall_mem_cons, ← ih]
    exact ⟨fun h => ⟨by omega, by omega⟩, fun ⟨h, h'⟩ => by omega⟩

omit [Normalize α] [OpenSteps α] [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] in
/-- **Values ≤ occurrences**: a list of different values that all occur is no longer than the list of answers. -/
theorem values_le (g : Answer α → β) (l : List (Answer α)) {vs : List β} (hn : vs.Nodup) (h : ∀ v ∈ vs, ∃ a ∈ l, g a = v) :
    vs.length ≤ l.length := by
  induction vs generalizing l with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    rw [List.nodup_cons] at hn
    obtain ⟨a, ha, rfl⟩ := h v List.mem_cons_self
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    have := ih (l₁ ++ l₂) hn.2 fun w hw => by
      obtain ⟨b, hb, rfl⟩ := h w (List.mem_cons_of_mem _ hw)
      refine ⟨b, ?_, rfl⟩
      rcases List.mem_append.mp hb with hb | hb
      · exact List.mem_append_left _ hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact (hn.1 hw).elim
        · exact List.mem_append_right _ hb
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

end Tree

end Cleap.REP24
