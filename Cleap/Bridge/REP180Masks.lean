import Cleap.Bridge.REP71Glue
import Cleap.Bridge.REP171Anchors

/-!
# Cleap.Bridge.REP180Masks: which fields four words have, and one question at a time (step REP180)

doc/TASK-LEAN-AFTER-1508.md; doc/NOTE-LEAN-1508-MASKS.md; doc/DESIGN.md D24, D33, Q22. For each field `m` four words
without `m` are given, as a multiset, so that any two of these views agree on what they share. The views need not be
what is left of four words. But two things exist for any such views on seven fields or more:

* **`masks`**: four sets of fields that give the fields of the words in each view.
* **`marks`**: for each question, an answer in each of the four slots, right in each view that sees the question. So how
  often a set of fields says yes is well defined, and where two sets become equal in a view, their counts add up
  (`Marks.count`).

Nothing else is assumed: sets may repeat, before or after a field is left out. Both are unique (`masks_unique`,
`marks_unique`).

* `mask`, `Masks` and `Marks` are the common wording of steps REP180 to REP184.
* **`key`**: at most three fields tell the words apart, as far as fields can, in every view that has them. If two fields
  fill all four cells, these two are taken.
* `labelled`: the slots, computed from the key. A test of the question together with two fields needs seven fields if
  the key has three. Then no two fields fill all four cells, and `corner` gets the answer from the pairs.
* **`separate`**: `n` sets are told apart by at most `n - 1` fields, and by one less if two of them are equal
  (`Masks.anchors`).
-/

namespace Cleap.Trace.Obs.FieldsEnv.Masks

open Minority (says Sees says_without)
open Anchors (Parts yes few_rows)

variable {α : Type} [DecidableEq α]

/-! ## The definitions -/

/-- The fields of a word, in the order of `xs`. So two words with the same fields have the same mask. -/
def mask (xs : List α) (w : List α) : List α := xs.filter fun x => decide (x ∈ w)

/-- **The masks of four slots**: what the words of each view have, is what the masks have without the field, as
multisets. -/
structure Masks (P : α → List (List α)) (xs : List α) (ms : List (List α)) : Prop where
  four : ms.length = 4
  own : ∀ d ∈ ms, mask xs d = d
  shows : ∀ m ∈ xs, ((P m).map (mask xs)).Perm (ms.map (without m))

/-- **The marks of one question**: an answer in each slot, right in each view that sees the question. How often a full
mask `d` is marked is `rs.countP fun r => decide (r.1 = d) && r.2`. Masks that become equal in a view have their counts
added. -/
structure Marks (P : α → List (List α)) (xs : List α) (ms : List (List α)) (q : α × α)
    (rs : List (List α × Bool)) : Prop where
  slots : (rs.map Prod.fst).Perm ms
  shows : ∀ m ∈ xs, Sees m q → ((P m).map fun w => (mask xs w, says q w)).Perm (rs.map fun r => (without m r.1, r.2))

/-- Which of these fields a word has. -/
def bits (T : List α) (w : List α) : List Bool := T.map fun x => decide (x ∈ w)

/-- **A key**: words of a view that agree on the fields `T` have the same fields. -/
def Key (P : α → List (List α)) (xs T : List α) : Prop :=
  ∀ n ∈ xs, n ∉ T → ∀ u ∈ P n, ∀ v ∈ P n, bits T u = bits T v → ∀ x ∈ xs, x ≠ n → (x ∈ u ↔ x ∈ v)

/-- Whether a word with this key has the field, as some view shows it. -/
def look (P : α → List (List α)) (xs T : List α) (key : List Bool) (x : α) : Bool :=
  match xs.find? fun n => decide (n ∉ x :: T) with
  | none => false
  | some n => (P n).any fun w => decide (bits T w = key) && decide (x ∈ w)

/-- All fields of a word with this key. -/
def full (P : α → List (List α)) (xs T : List α) (key : List Bool) : List α := xs.filter fun x => look P xs T key x

/-! ## Lists -/

theorem mem_mask {xs w : List α} {x : α} : x ∈ mask xs w ↔ x ∈ xs ∧ x ∈ w :=
  List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)

theorem mask_mask (xs w : List α) : mask xs (mask xs w) = mask xs w :=
  List.filter_congr fun _ hx => decide_eq_decide.mpr (mem_mask.trans (and_iff_right hx))

theorem mask_without (xs w : List α) (m : α) : mask xs (without m w) = without m (mask xs w) := by
  unfold mask without
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff, decide_eq_true_iff]
  exact mem_without.trans And.comm

/-- What a permutation of one reading says about another reading that depends on it. -/
theorem carry {ρ σ κ γ : Type} {k : ρ → κ} {k' : σ → κ} {p : ρ → γ} {p' : σ → γ} : ∀ {A : List ρ} {B : List σ},
    (A.map k).Perm (B.map k') → (∀ a ∈ A, ∀ b ∈ B, k a = k' b → p a = p' b) → (A.map p).Perm (B.map p')
  | [], B, h, _ => by
    have := h.length_eq
    rw [List.map_nil, List.length_nil, List.length_map] at this
    rw [List.length_eq_zero_iff.mp this.symm]
    exact .refl _
  | a :: A, B, h, s => by
    obtain ⟨b, hb, e⟩ := List.mem_map.mp (h.mem_iff.mp (List.mem_cons_self : k a ∈ (a :: A).map k))
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hb
    have mid {δ : Type} (g : σ → δ) : ((B₁ ++ b :: B₂).map g).Perm (g b :: (B₁ ++ B₂).map g) := by
      rw [List.map_append, List.map_append, List.map_cons]; exact List.perm_middle
    have h' : (A.map k).Perm ((B₁ ++ B₂).map k') := by
      have := h.trans (mid k')
      rw [List.map_cons, e] at this
      exact this.cons_inv
    have ih := carry h' fun a' ha b' hb' => s a' (.tail _ ha) b' (by
      rcases List.mem_append.mp hb' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (.tail _ h))
    rw [List.map_cons, s a List.mem_cons_self b hb e.symm]
    exact (ih.cons _).trans (mid p').symm

/-- A list that is no longer than its different members has nothing twice. -/
theorem onto {β : Type} : ∀ {p l : List β}, p.Nodup → (∀ x ∈ p, x ∈ l) → l.length ≤ p.length → l.Perm p
  | [], l, _, _, h => by rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
  | x :: p, l, d, s, h => by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (s x List.mem_cons_self)
    obtain ⟨hx, d⟩ := List.nodup_cons.mp d
    refine List.perm_middle.trans ((onto d (fun y hy => ?_) ?_).cons x)
    · rcases List.mem_append.mp (s y (.tail _ hy)) with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ ((List.mem_cons.mp h).resolve_left fun e => hx (e ▸ hy))
    · simp only [List.length_append, List.length_cons] at h ⊢; omega

/-- Where nothing is read twice, the reading tells members apart. -/
theorem inj_of_nodup {β γ : Type} {f : β → γ} : ∀ {l : List β}, (l.map f).Nodup → ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v
  | x :: l, d, u, hu, v, hv, e => by
    obtain ⟨hx, d⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp hu with rfl | mu <;> rcases List.mem_cons.mp hv with rfl | mv
    · rfl
    · exact (hx (e ▸ List.mem_map_of_mem mv)).elim
    · exact (hx (e ▸ List.mem_map_of_mem mu)).elim
    · exact inj_of_nodup d u mu v mv e

/-- A finer reading tells apart what a coarser one does. -/
theorem finer {β γ δ : Type} {f : β → γ} {g : β → δ} : ∀ {l : List β}, (l.map f).Nodup →
    (∀ u ∈ l, ∀ v ∈ l, g u = g v → f u = f v) →
    (l.map g).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, d, h => by
    obtain ⟨hx, d⟩ := List.nodup_cons.mp d
    refine List.nodup_cons.mpr ⟨fun m => ?_, finer d fun u hu v hv => h u (.tail _ hu) v (.tail _ hv)⟩
    obtain ⟨v, hv, e⟩ := List.mem_map.mp m
    exact hx (h v (.tail _ hv) x List.mem_cons_self e ▸ List.mem_map_of_mem hv)

theorem bits_eq {T u v : List α} : bits T u = bits T v ↔ ∀ x ∈ T, (x ∈ u ↔ x ∈ v) :=
  List.map_inj_left.trans (forall_congr' fun _ => forall_congr' fun _ => decide_eq_decide)

theorem bits_without {T : List α} {m : α} (h : m ∉ T) (w : List α) : bits T (without m w) = bits T w :=
  bits_eq.mpr fun _ hx => mem_without.trans ⟨And.left, fun hw => ⟨hw, fun e => h (e ▸ hx)⟩⟩

/-- **`n` sets of fields are told apart by at most `n - 1` fields**, and by one less if two are equal. Each of these
fields is in one of the sets. -/
theorem separate (xs : List α) : ∀ l : List (List α), ∃ T : List α, (∀ x ∈ T, x ∈ xs ∧ ∃ u ∈ l, x ∈ u) ∧
    (∀ u ∈ l, ∀ v ∈ l, bits T u = bits T v → ∀ x ∈ xs, (x ∈ u ↔ x ∈ v)) ∧ T.length ≤ l.length - 1 ∧
    ((l.map (bits T)).Nodup ∨ T.length + 2 ≤ l.length)
  | [] => ⟨[], List.forall_mem_nil _, List.forall_mem_nil _, Nat.le_refl _, .inl List.nodup_nil⟩
  | d :: l => by
    obtain ⟨T, sub, sep, len, two⟩ := separate xs l
    have sub' : ∀ x ∈ T, x ∈ xs ∧ ∃ u ∈ d :: l, x ∈ u := fun x hx =>
      ⟨(sub x hx).1, (sub x hx).2.imp fun _ h => ⟨.tail _ h.1, h.2⟩⟩
    by_cases c : ∃ e ∈ l, bits T d = bits T e
    · obtain ⟨e, he, de⟩ := c
      have pos := List.length_pos_of_mem he
      by_cases s : ∃ x ∈ xs, ¬ (x ∈ d ↔ x ∈ e)
      · -- one more field tells `d` from `e`, and so from all others
        obtain ⟨x, hx, ne⟩ := s
        have cut {u v : List α} (h : bits (x :: T) u = bits (x :: T) v) : (x ∈ u ↔ x ∈ v) ∧ bits T u = bits T v :=
          ⟨bits_eq.mp h x List.mem_cons_self, bits_eq.mpr fun y hy => bits_eq.mp h y (.tail _ hy)⟩
        have off {v : List α} (hv : v ∈ l) (h : bits (x :: T) d = bits (x :: T) v) : False :=
          ne ((cut h).1.trans (sep v hv e he ((cut h).2.symm.trans de) x hx))
        refine ⟨x :: T, List.forall_mem_cons.mpr ⟨⟨hx, ?_⟩, sub'⟩, fun u hu v hv h => ?_, ?_, ?_⟩
        · by_cases y : x ∈ d
          · exact ⟨d, .head _, y⟩
          · exact ⟨e, .tail _ he, Decidable.byContradiction fun z => ne ⟨fun a => (y a).elim, fun a => (z a).elim⟩⟩
        · rcases List.mem_cons.mp hu with rfl | mu <;> rcases List.mem_cons.mp hv with rfl | mv
          · exact fun _ _ => .rfl
          · exact (off mv h).elim
          · exact (off mu h.symm).elim
          · exact sep u mu v mv (cut h).2
        · simp only [List.length_cons]; omega
        · refine two.imp (fun nd => List.nodup_cons.mpr
              ⟨fun h => ?_, ?_⟩) fun h => by simp only [List.length_cons]; omega
          · obtain ⟨v, hv, e⟩ := List.mem_map.mp h; exact off hv e.symm
          · exact finer nd fun _ _ _ _ h => (cut h).2
      · have same : ∀ x ∈ xs, (x ∈ d ↔ x ∈ e) := fun x hx => Decidable.byContradiction fun n => s ⟨x, hx, n⟩
        refine ⟨T, sub', fun u hu v hv h => ?_, ?_, .inr ?_⟩
        · rcases List.mem_cons.mp hu with rfl | mu <;> rcases List.mem_cons.mp hv with rfl | mv
          · exact fun _ _ => .rfl
          · exact fun x hx => (same x hx).trans (sep e he v mv (de.symm.trans h) x hx)
          · exact fun x hx => (sep u mu e he (h.trans de) x hx).trans (same x hx).symm
          · exact sep u mu v mv h
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
    · refine ⟨T, sub', fun u hu v hv h => ?_, ?_, two.imp (fun nd => ?_) fun h => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | mu <;> rcases List.mem_cons.mp hv with rfl | mv
        · exact fun _ _ => .rfl
        · exact (c ⟨v, mv, h⟩).elim
        · exact (c ⟨u, mu, h.symm⟩).elim
        · exact sep u mu v mv h
      · simp only [List.length_cons]; omega
      · exact List.nodup_cons.mpr ⟨fun h => c ((List.mem_map.mp h).imp fun _ h => ⟨h.1, h.2.symm⟩), nd⟩
      · simp only [List.length_cons]; omega

/-! ## Three columns of which two miss a cell -/

/-- The eight cells of three columns. -/
theorem eight {ρ : Type} (p q r : ρ → Bool) : ∀ l : List ρ, ∃ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : Nat,
    l.length = c₀ + c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ ∧ l.countP p = c₁ + c₃ + c₅ + c₇ ∧ l.countP q = c₂ + c₃ + c₆ + c₇ ∧
    l.countP r = c₄ + c₅ + c₆ + c₇ ∧ (l.countP fun x => p x && q x) = c₃ + c₇ ∧
        (l.countP fun x => p x && r x) = c₅ + c₇ ∧
    (l.countP fun x => q x && r x) = c₆ + c₇ ∧ (l.countP fun x => p x && (q x && r x)) = c₇ ∧
    ((∀ x ∈ l, ¬ (q x = false ∧ r x = false)) → c₀ + c₁ = 0) ∧ ((∀ x ∈ l, ¬ (q x = true ∧ r x = false)) → c₂ + c₃ = 0) ∧
    ((∀ x ∈ l, ¬ (q x = false ∧ r x = true)) → c₄ + c₅ = 0) ∧ ((∀ x ∈ l, ¬ (q x = true ∧ r x = true)) → c₆ + c₇ = 0)
  | [] => ⟨0, 0, 0, 0, 0, 0, 0, 0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl⟩
  | List.cons x l => by
    obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, e₀, e₁, e₂, e₃⟩ := eight p q r l
    simp only [List.length_cons, List.countP_cons, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, List.forall_mem_cons]
    refine ⟨c₀ + (!p x && (!q x && !r x)).toNat, c₁ + (p x && (!q x && !r x)).toNat, c₂ + (!p x && (q x && !r x)).toNat,
      c₃ + (p x && (q x && !r x)).toNat, c₄ + (!p x && (!q x && r x)).toNat, c₅ + (p x && (!q x && r x)).toNat,
      c₆ + (!p x && (q x && r x)).toNat, c₇ + (p x && (q x && r x)).toNat, ?_⟩
    clear h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    cases p x <;> cases q x <;> cases r x <;>
      simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.toNat_true, Bool.toNat_false,
          Nat.add_zero, ite_true,
        Bool.false_eq_true, ite_false] <;>
      refine ⟨by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
        by first | trivial | omega,
        by first | trivial | omega, by first | trivial | omega, by first | trivial | omega, by first | trivial | omega,
        fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      first | exact e₀ h.2 | exact e₁ h.2 | exact e₂ h.2 | exact e₃ h.2 | exact (h.1 (by decide)).elim

/-- **If two columns miss a cell, the pairs decide the triple.** -/
theorem corner {ρ σ : Type} {p q r : ρ → Bool} {p' q' r' : σ → Bool} {l : List ρ} {l' : List σ}
    (h₀ : l.length = l'.length)
    (h₁ : l.countP p = l'.countP p') (h₂ : l.countP q = l'.countP q') (h₃ : l.countP r = l'.countP r')
    (h₄ : (l.countP fun x => p x && q x) = l'.countP fun x => p' x && q' x)
    (h₅ : (l.countP fun x => p x && r x) = l'.countP fun x => p' x && r' x)
    (h₆ : (l.countP fun x => q x && r x) = l'.countP fun x => q' x && r' x) {i j : Bool}
        (miss : ∀ x ∈ l, ¬ (q x = i ∧ r x = j)) :
    (l.countP fun x => p x && (q x && r x)) = l'.countP fun x => p' x && (q' x && r' x) := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, z₀, z₁, z₂, z₃⟩ := eight p q r l
  obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, f₀, f₁, f₂, f₃, f₄, f₅, f₆, f₇, _⟩ := eight p' q' r' l'
  have z : a₀ + a₁ = 0 ∨ a₂ + a₃ = 0 ∨ a₄ + a₅ = 0 ∨ a₆ + a₇ = 0 := by
    cases i <;> cases j
    · exact .inl (z₀ miss)
    · exact .inr (.inr (.inl (z₂ miss)))
    · exact .inr (.inl (z₁ miss))
    · exact .inr (.inr (.inr (z₃ miss)))
  clear z₀ z₁ z₂ z₃ miss
  rw [e₇, f₇]
  omega

/-! ## What the key shows -/

variable {P : α → List (List α)} {xs T A : List α} {k : Nat} {lab : List α → Bool}

/-- **Two views say the same about what neither of the two fields matters for.** -/
theorem share {γ : Type} (h : Parts k P xs) {m n : α} (hm : m ∈ xs) (hn : n ∈ xs) {g : List α → γ}
    (gm : ∀ w, g (without m w) = g w)
    (gn : ∀ w, g (without n w) = g w) : ((P m).map g).Perm ((P n).map g) := by
  by_cases e : m = n
  · rw [e]
  have := (h.agree m hm n hn e).map g
  rwa [List.map_map, List.map_map, show g ∘ without n = g from funext gn, show g ∘ without m = g from funext gm] at this

theorem has_without {m x : α} (h : x ≠ m) (w : List α) : (x ∈ without m w) ↔ x ∈ w :=
  mem_without.trans ⟨And.left, fun hw => ⟨hw, h⟩⟩

/-- **The key shows the fields of a word**, in each view that has the key. -/
theorem look_eq (h : Parts k P xs) (hx : xs.Nodup) (K : Key P xs T) (room : T.length + 1 < xs.length) {n x : α}
    (hn : n ∈ xs)
    (nT : n ∉ T) (mx : x ∈ xs) (ne : x ≠ n) {w : List α} (hw : w ∈ P n) : look P xs T (bits T w) x = decide (x ∈ w) :=
        by
  unfold look
  match e : xs.find? fun n => decide (n ∉ x :: T) with
  | none =>
    obtain ⟨j, hj, no⟩ := Extra.another (few := x :: T) hx room
    exact absurd (decide_eq_true no) (List.find?_eq_none.mp e j hj)
  | some j =>
    have hj := List.mem_of_find?_eq_some e
    have no := List.find?_some e
    have no : j ∉ x :: T := of_decide_eq_true no
    have jx : x ≠ j := fun e => no (e ▸ List.mem_cons_self)
    have jT : j ∉ T := fun h => no (.tail _ h)
    have p := share h hn hj (g := fun w => (bits T w, decide (x ∈ w)))
      (fun w => Prod.ext (bits_without nT w) (decide_eq_decide.mpr (has_without ne w)))
      fun w => Prod.ext (bits_without jT w) (decide_eq_decide.mpr (has_without jx w))
    obtain ⟨v, hv, ev⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_map_of_mem hw))
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj ev
    show ((P j).any fun u => decide (bits T u = bits T w) && decide (x ∈ u)) = decide (x ∈ w)
    refine Bool.eq_iff_iff.mpr ⟨fun a => ?_, fun a => ?_⟩
    · obtain ⟨u, hu, a⟩ := List.any_eq_true.mp a
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp a
      exact e₂ ▸ decide_eq_true ((K j hj jT u hu v hv ((of_decide_eq_true a).trans e₁.symm) x mx jx).mp
          (of_decide_eq_true b))
    · exact List.any_eq_true.mpr ⟨v, hv, Bool.and_eq_true_iff.mpr ⟨decide_eq_true e₁, e₂.trans a⟩⟩

/-- What a word says to a column: a field, or the label. -/
def said (lab : List α → Bool) (w : List α) : Option α → Bool
  | none => lab w
  | some x => decide (x ∈ w)

/-- What the key and the label of a word say to a column. -/
def got (P : α → List (List α)) (xs T : List α) (lab : List α → Bool) (w : List α) : Option α → Bool
  | none => lab w
  | some x => look P xs T (bits T w) x

/-- What a slot says to a column. -/
def slot (r : List α × Bool) : Option α → Bool
  | none => r.2
  | some x => decide (x ∈ r.1)

/-- The fields that a column needs. -/
def needs (A : List α) : Option α → List α
  | none => A
  | some x => [x]

/-- The label can be read without the other fields. -/
def Reads (A : List α) (lab : List α → Bool) : Prop := ∀ m, m ∉ A → ∀ w, lab (without m w) = lab w

theorem said_without (L : Reads A lab) {m : α} {c : Option α} (h : m ∉ needs A c) (w : List α) :
    said lab (without m w) c = said lab w c := by
  match c with
  | none => exact L m h w
  | some x => exact decide_eq_decide.mpr (has_without (fun e => h (List.mem_singleton.mpr e.symm)) w)

/-- **Columns that some view sees together with the key** are counted alike in the words of a view and in the slots. -/
theorem visible (h : Parts k P xs) (hx : xs.Nodup) (K : Key P xs T) (room : T.length + 1 < xs.length) (L : Reads A lab)
    {m n₁ : α} (hm : m ∈ xs) (h₁ : n₁ ∈ xs) (n₁T : n₁ ∉ T) (n₁A : n₁ ∉ A) {S : List (Option α)}
        (hS : ∀ c ∈ S, m ∉ needs A c)
    (inn : ∀ x, some x ∈ S → x ∈ xs) (few : (T ++ S.flatMap (needs A)).length < xs.length) :
    yes (said lab) (P m) S = yes (got P xs T lab) (P n₁) S := by
  obtain ⟨n, hn, no⟩ := Extra.another hx few
  have nT : n ∉ T := fun h => no (List.mem_append_left _ h)
  have nS : ∀ c ∈ S, n ∉ needs A c := fun c hc h => no (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, h⟩))
  have all_map {ρ : Type} (f : ρ → Option α → Bool) (l : List ρ) : yes f l S = (l.map fun r => S.map (f r)).countP
      (·.all id) := by
    unfold yes
    rw [List.countP_map]
    exact List.countP_congr fun r _ => by
      show _ ↔ (S.map (f r)).all id = true
      rw [List.all_map]; exact .rfl
  rw [all_map, all_map]
  refine List.Perm.countP_eq _ ((share h hm hn (g := fun w => S.map (said lab w)) (fun w => ?_) fun w => ?_).trans ?_)
  · exact List.map_congr_left fun c hc => said_without L (hS c hc) w
  · exact List.map_congr_left fun c hc => said_without L (nS c hc) w
  · refine .trans (.of_eq (List.map_congr_left fun w hw => List.map_congr_left fun c hc => ?_))
      (share h hn h₁ (g := fun w => S.map (got P xs T lab w)) (fun w => ?_) fun w => ?_)
    · match c, hc with
      | none, _ => rfl
      | some x, hc => exact (look_eq h hx K room hn nT (inn x hc) (fun e => nS _ hc (e ▸ List.mem_cons_self)) hw).symm
    · refine List.map_congr_left fun c hc => ?_
      match c, hc with
      | none, hc => exact L n (nS _ hc) w
      | some x, _ => exact congrArg (look P xs T · x) (bits_without nT w)
    · refine List.map_congr_left fun c _ => ?_
      match c with
      | none => exact L n₁ n₁A w
      | some x => exact congrArg (look P xs T · x) (bits_without n₁T w)

/-- Two fields fill all four cells of a view. -/
def Fills (P : α → List (List α)) (a b n : α) : Prop := ∀ i j : Bool, ∃ w ∈ P n, decide (a ∈ w) = i ∧ decide (b ∈ w) = j

instance (a b n : α) : Decidable (Fills P a b n) := inferInstanceAs (Decidable (∀ _ _ : Bool, ∃ _ ∈ _, _))

/-- **A key that is short, or needed**: two fields, or three where no two fields fill all four cells. -/
structure Good (P : α → List (List α)) (xs T : List α) : Prop where
  key : Key P xs T
  few : T.length ≤ 3
  two : T.length ≤ 2 ∨ ∀ a ∈ xs, ∀ b ∈ xs, ∀ n ∈ xs, n ≠ a → n ≠ b → ¬ Fills P a b n

theorem exists_miss {a b n : α} (h : ¬ Fills P a b n) : ∃ i j : Bool, ∀ w ∈ P n, ¬
    (decide (a ∈ w) = i ∧ decide (b ∈ w) = j) := by
  refine Decidable.byContradiction fun no => h fun i j => Decidable.byContradiction fun c => no
      ⟨i, j, fun w hw e => c ⟨w, hw, e⟩⟩

omit [DecidableEq α] in
/-- A column list with the label is the label and its fields. -/
theorem yes_fields {ρ : Type} (f : ρ → Option α → Bool) (l : List ρ) {S : List (Option α)} (h : none ∈ S) :
    yes f l S = yes f l (none :: (S.filterMap id).map some) := by
  refine List.countP_congr fun r _ => ?_
  rw [List.all_eq_true, List.all_eq_true]
  refine ⟨fun a => List.forall_mem_cons.mpr ⟨a _ h, fun c hc => ?_⟩, fun a c hc => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp hx
    exact a _ (e ▸ hc : some x ∈ S)
  · match c with
    | none => exact a _ List.mem_cons_self
    | some x => exact a _ (.tail _ (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨some x, hc, rfl⟩)))

omit [DecidableEq α] in
theorem fields_length : ∀ {S : List (Option α)}, none ∈ S → (S.filterMap id).length + 1 ≤ S.length
  | none :: S, _ => by
    rw [List.filterMap_cons_none rfl, List.length_cons]; exact Nat.succ_le_succ (List.length_filterMap_le ..)
  | some x :: S, h => by
    have := fields_length ((List.mem_cons.mp h).resolve_left fun e => nomatch e)
    rw [show (some x :: S).filterMap id = x :: S.filterMap id from rfl, List.length_cons, List.length_cons]; omega

/-- **Three columns are counted alike**, also where no view sees them together with the key. -/
theorem triples (h : Parts 4 P xs) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (G : Good P xs T) (L : Reads A lab)
    (hA : A.length ≤ 2)
    {m n₁ : α} (hm : m ∈ xs) (h₁ : n₁ ∈ xs) (n₁T : n₁ ∉ T) (n₁A : n₁ ∉ A) {S : List (Option α)}
        (hS : ∀ c ∈ S, m ∉ needs A c)
    (inn : ∀ x, some x ∈ S → x ∈ xs) (small : S.length ≤ 3) : yes (said lab) (P m) S = yes (got P xs T lab) (P n₁) S :=
        by
  have t := G.few
  have vis {S : List (Option α)} (hS : ∀ c ∈ S, m ∉ needs A c) (inn : ∀ x, some x ∈ S → x ∈ xs)
      (few : T.length + (S.flatMap (needs A)).length < 7) : yes (said lab) (P m) S = yes (got P xs T lab) (P n₁) S :=
    visible h hx G.key (by omega) L hm h₁ n₁T n₁A hS inn (by rw [List.length_append]; omega)
  have only : ∀ S : List (Option α), none ∉ S → (S.flatMap (needs A)).length = S.length := by
    intro S
    induction S with
    | nil => exact fun _ => rfl
    | cons c S ih =>
      intro no
      match c, no with
      | none, no => exact (no List.mem_cons_self).elim
      | some x, no =>
        rw [List.flatMap_cons, List.length_append, ih fun h => no (.tail _ h), List.length_cons]
        exact Nat.add_comm ..
  by_cases c : none ∈ S
  · have len := fields_length c
    rw [yes_fields _ _ c, yes_fields _ _ c]
    have mem {x : α} (h : x ∈ S.filterMap id) : some x ∈ S := by
      obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp h; exact (e ▸ hc : some x ∈ S)
    have hA' : m ∉ needs A none := hS _ c
    match e : S.filterMap id, len with
    | [], _ =>
      exact vis (List.forall_mem_singleton.mpr hA') (fun x h => nomatch List.mem_singleton.mp h) (by
        show T.length + (A ++ []).length < 7; rw [List.append_nil]; omega)
    | [a], _ =>
      have ma := mem (e ▸ List.mem_cons_self : a ∈ S.filterMap id)
      refine vis (List.forall_mem_cons.mpr ⟨hA', List.forall_mem_singleton.mpr (hS _ ma)⟩) (fun x h => ?_) (by
        show T.length + (A ++ [a]).length < 7; rw [List.length_append, List.length_singleton]; omega)
      exact Option.some.inj (List.mem_singleton.mp ((List.mem_cons.mp h).resolve_left fun e => nomatch e)) ▸ inn a ma
    | [a, b], _ =>
      have ma := mem (e ▸ List.mem_cons_self : a ∈ S.filterMap id)
      have mb := mem (e ▸ .tail _ List.mem_cons_self : b ∈ S.filterMap id)
      have xa := inn a ma
      have xb := inn b mb
      have sub {S : List (Option α)} (s : ∀ c ∈ S, c = none ∨ c = some a ∨ c = some b)
          (few : T.length + (S.flatMap (needs A)).length < 7) :
          yes (said lab) (P m) S = yes (got P xs T lab) (P n₁) S := by
        refine vis (fun c hc => ?_) (fun x hx => ?_) few
        · rcases s c hc with rfl | rfl | rfl
          · exact hA'
          · exact hS _ ma
          · exact hS _ mb
        · rcases s _ hx with e | e | e
          · cases e
          · exact Option.some.inj e ▸ xa
          · exact Option.some.inj e ▸ xb
      rcases G.two with t₂ | no
      · exact sub (fun c hc => by
          rcases List.mem_cons.mp hc with e | hc
          · exact .inl e
          · rcases List.mem_cons.mp hc with e | hc
            · exact .inr (.inl e)
            · exact .inr (.inr (List.mem_singleton.mp hc))) (by
          show T.length + (A ++ [a, b]).length < 7; rw [List.length_append];
              simp only [List.length_cons, List.length_nil]; omega)
      · obtain ⟨i, j, miss⟩ := exists_miss (no a xa b xb m hm (fun e => hS _ ma (e ▸ List.mem_cons_self))
          fun e => hS _ mb (e ▸ List.mem_cons_self))
        have one (c : Option α) (s : c = none ∨ c = some a ∨ c = some b) (few : T.length + (needs A c).length < 7) :
            ((P m).countP fun w => said lab w c) = (P n₁).countP fun w => got P xs T lab w c := by
          have := sub (S := [c]) (List.forall_mem_singleton.mpr s)
              (by rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil])
          unfold yes at this
          simpa only [List.all_cons, List.all_nil, Bool.and_true] using this
        have two (c d : Option α) (s : c = none ∨ c = some a ∨ c = some b) (s' : d = none ∨ d = some a ∨ d = some b)
            (few : T.length + ((needs A c).length + (needs A d).length) < 7) :
            ((P m).countP fun w => said lab w c && said lab w d) =
                (P n₁).countP fun w => got P xs T lab w c && got P xs T lab w d := by
          have := sub (S := [c, d]) (List.forall_mem_cons.mpr ⟨s, List.forall_mem_singleton.mpr s'⟩)
            (by rwa [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append])
          unfold yes at this
          simpa only [List.all_cons, List.all_nil, Bool.and_true] using this
        have la : (needs A (some a)).length = 1 := rfl
        have lb : (needs A (some b)).length = 1 := rfl
        have ln : (needs A none).length = A.length := rfl
        have := corner ((h.size m hm).trans (h.size n₁ h₁).symm) (one none (.inl rfl) (by omega))
          (one (some a) (.inr (.inl rfl)) (by omega)) (one (some b) (.inr (.inr rfl)) (by omega))
          (two none (some a) (.inl rfl) (.inr (.inl rfl)) (by omega)) (two none (some b) (.inl rfl) (.inr (.inr rfl))
              (by omega))
          (two (some a) (some b) (.inr (.inl rfl)) (.inr (.inr rfl)) (by omega)) (i := i) (j := j) miss
        unfold yes
        simpa only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true] using this
    | _ :: _ :: _ :: _, len => simp only [List.length_cons] at len; omega
  · exact vis hS inn (by rw [only S c]; omega)

/-! ## The slots -/

/-- The slots, from the words of one view. -/
def slots (P : α → List (List α)) (xs T : List α) (lab : List α → Bool) (n : α) : List (List α × Bool) :=
  (P n).map fun w => (full P xs T (bits T w), lab w)

/-- Slots that are right in each view that sees the label. -/
structure Labelled (P : α → List (List α)) (xs A : List α) (lab : List α → Bool)
    (rs : List (List α × Bool)) : Prop where
  four : rs.length = 4
  own : ∀ r ∈ rs, mask xs r.1 = r.1
  shows : ∀ m ∈ xs, m ∉ A → ((P m).map fun w => (mask xs w, lab w)).Perm (rs.map fun r => (without m r.1, r.2))

/-- **The slots exist**, given a good key. -/
theorem labelled (h : Parts 4 P xs) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (G : Good P xs T) (L : Reads A lab)
    (hA : A.length ≤ 2) :
    ∃ rs, Labelled P xs A lab rs := by
  have t := G.few
  obtain ⟨n₁, h₁, no⟩ := Extra.another (few := T ++ A) hx (by rw [List.length_append]; omega)
  have n₁T : n₁ ∉ T := fun h => no (List.mem_append_left _ h)
  have n₁A : n₁ ∉ A := fun h => no (List.mem_append_right _ h)
  refine ⟨slots P xs T lab n₁, (List.length_map _).trans (h.size n₁ h₁), fun r hr => ?_, fun m hm mA => ?_⟩
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
    exact List.filter_congr fun x hx => Bool.eq_iff_iff.mpr
      (decide_eq_true_iff.trans (List.mem_filter.trans (and_iff_right hx)))
  · let cols : List (Option α) := none :: (xs.filter fun x => decide (x ≠ m)).map some
    have col {x : α} (h : some x ∈ cols) : x ∈ xs ∧ x ≠ m := by
      obtain ⟨y, hy, e⟩ := List.mem_map.mp ((List.mem_cons.mp h).resolve_left fun e => nomatch e)
      obtain ⟨a, b⟩ := List.mem_filter.mp hy
      exact Option.some.inj e ▸ ⟨a, of_decide_eq_true b⟩
    have p := few_rows (said lab) (got P xs T lab) cols 3 (P m) (P n₁) ((h.size m hm).trans (h.size n₁ h₁).symm)
      (by rw [h.size m hm]; decide) fun S hs hS => triples h hx h₇ G L hA hm h₁ n₁T n₁A (fun c hc => ?_)
        (fun x hc => (col (hS _ hc)).1) hs
    · unfold slots
      rw [List.map_map]
      refine carry p fun a ha b _ e => ?_
      have e := List.map_inj_left.mp e
      refine Prod.ext ?_ (e none List.mem_cons_self)
      show mask xs a = without m (full P xs T (bits T b))
      unfold mask without full
      rw [List.filter_filter]
      refine List.filter_congr fun x hx => ?_
      by_cases c : x = m
      · rw [decide_eq_true c, Bool.not_true, Bool.false_and]
        exact decide_eq_false fun h' => (h.over m hm a ha x h').2 c
      · rw [decide_eq_false c, Bool.not_false, Bool.true_and]
        exact e (some x) (.tail _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true c⟩)))
    · match c, hc with
      | none, _ => exact mA
      | some x, hc => exact fun h => (col (hS _ hc)).2 (List.mem_singleton.mp h).symm

/-- **No other slots are right.** -/
theorem Labelled.unique {rs rs' : List (List α × Bool)} (R : Labelled P xs A lab rs) (R' : Labelled P xs A lab rs')
    (hx : xs.Nodup)
    (h₇ : 7 ≤ xs.length) (hA : A.length ≤ 2) : rs.Perm rs' := by
  have p := few_rows slot slot (none :: xs.map some) 3 rs rs' (R.four.trans R'.four.symm)
      (by rw [R.four]; decide) fun S hs hS => by
    obtain ⟨n, hn, no⟩ := Extra.another (few := A ++ S.filterMap id) hx (by
      by_cases c : none ∈ S
      · have := fields_length c; rw [List.length_append]; omega
      · have := List.length_filterMap_le id S; rw [List.length_append]; omega)
    have q := (R.shows n hn fun h => no (List.mem_append_left _ h)).symm.trans
        (R'.shows n hn fun h => no (List.mem_append_left _ h))
    have keep (r : List α × Bool) : S.all (slot (without n r.1, r.2)) = S.all (slot r) := by
      refine Bool.eq_iff_iff.mpr ?_
      rw [List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun c => forall_congr' fun hc => ?_
      match c, hc with
      | none, _ => exact .rfl
      | some x, hc => exact Bool.eq_iff_iff.mp (decide_eq_decide.mpr
          (has_without (fun e => no (List.mem_append_right _ (List.mem_filterMap.mpr
              ⟨some x, hc, congrArg some e⟩))) r.1))
    have := q.countP_eq fun r => S.all (slot r)
    rw [List.countP_map, List.countP_map] at this
    unfold yes
    rwa [show (fun r : List α × Bool => S.all (slot r)) ∘ (fun r => (without n r.1, r.2)) = fun r => S.all
        (slot r) from funext keep]
      at this
  have p := carry (p := id) (p' := id) p fun a ha b hb e => ?_
  · rwa [List.map_id, List.map_id] at p
  · have e := List.map_inj_left.mp e
    refine Prod.ext ?_ (e none List.mem_cons_self)
    show a.1 = b.1
    rw [← R.own a ha, ← R'.own b hb]
    exact List.filter_congr fun x hx => e (some x) (.tail _ (List.mem_map_of_mem hx))

/-- Masks are slots with a label that says nothing, wherever it is asked. -/
theorem Masks.slots {ms : List (List α)} (M : Masks P xs ms) (A : List α) : Labelled P xs A (fun _ => false)
    (ms.map (·, false)) where
  four := (List.length_map _).trans M.four
  own := List.forall_mem_map.mpr M.own
  shows m hm _ := by
    have := (M.shows m hm).map (·, false)
    rw [List.map_map, List.map_map] at this
    rw [List.map_map]
    exact this

/-- Slots of any label have the masks. -/
theorem Labelled.fields {rs : List (List α × Bool)} (R : Labelled P xs A lab rs) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length)
    {ms : List (List α)} (M : Masks P xs ms) (hA : A.length ≤ 2) : (rs.map Prod.fst).Perm ms := by
  have plain : Labelled P xs A (fun _ => false) (rs.map fun r => (r.1, false)) := by
    refine ⟨(List.length_map _).trans R.four, List.forall_mem_map.mpr R.own, fun m hm mA => ?_⟩
    have := (R.shows m hm mA).map fun r => (r.1, false)
    rw [List.map_map, List.map_map] at this
    rw [List.map_map]
    exact this
  have := (plain.unique (M.slots A) hx h₇ hA).map Prod.fst
  rwa [List.map_map, List.map_map, show Prod.fst ∘ (fun d : List α => (d, false)) = id from rfl, List.map_id] at this

/-! ## A key exists -/

/-- Two fields that fill all four cells of four words are a key. -/
theorem key_of_fills (h : Parts 4 P xs) {a b n : α} (hn : n ∈ xs) (na : n ≠ a) (nb : n ≠ b)
    (F : Fills P a b n) : Key P xs [a, b] := by
  have off {m : α} (ma : m ≠ a) (mb : m ≠ b) : m ∉ [a, b] := fun h => (List.mem_cons.mp h).elim ma fun h => mb
      (List.mem_singleton.mp h)
  have d : ((P n).map (bits [a, b])).Nodup := by
    refine (onto (p := [[false, false], [false, true], [true, false], [true, true]]) (by decide)
        (fun l hl => ?_) ?_).nodup_iff.mpr
      (by decide)
    · have at_ (i j : Bool) : [i, j] ∈ (P n).map (bits [a, b]) := by
        obtain ⟨w, hw, e, e'⟩ := F i j
        exact List.mem_map.mpr ⟨w, hw, by show [decide (a ∈ w), decide (b ∈ w)] = _; rw [e, e']⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> exact at_ _ _
    · rw [List.length_map, h.size n hn]; decide
  intro m hm mT u hu v hv e x _ _
  have p := share h hm hn (g := bits [a, b]) (bits_without mT) (bits_without (off na nb))
  rw [inj_of_nodup (p.nodup_iff.mpr d) u hu v hv e]

/-- **There is always a good key.** -/
theorem key (h : Parts 4 P xs) (h₀ : 0 < xs.length) : ∃ T, Good P xs T := by
  by_cases F : ∃ a ∈ xs, ∃ b ∈ xs, ∃ n ∈ xs, n ≠ a ∧ n ≠ b ∧ Fills P a b n
  · obtain ⟨a, _, b, _, n, hn, na, nb, F⟩ := F
    exact ⟨[a, b], key_of_fills h hn na nb F, Nat.le_succ 2, .inl (Nat.le_refl 2)⟩
  have F : ∀ a ∈ xs, ∀ b ∈ xs, ∀ n ∈ xs, n ≠ a → n ≠ b → ¬ Fills P a b n := fun a ha b hb n hn na nb f =>
    F ⟨a, ha, b, hb, n, hn, na, nb, f⟩
  obtain ⟨n₀, h₀⟩ := List.exists_mem_of_length_pos h₀
  obtain ⟨T, sub, sep, len, two⟩ := separate xs (P n₀)
  rw [h.size n₀ h₀] at len two
  have n₀T : n₀ ∉ T := fun hT => by
    obtain ⟨_, u, hu, h'⟩ := sub n₀ hT; exact (h.over n₀ h₀ u hu n₀ h').2 rfl
  rcases two with d | two
  · refine ⟨T, fun n hn nT u hu v hv e x _ _ => ?_, len, .inr F⟩
    rw [inj_of_nodup ((share h hn h₀ (bits_without nT) (bits_without n₀T)).nodup_iff.mpr d) u hu v hv e]
  · refine ⟨n₀ :: T, fun n hn nT u hu v hv e x mx ne => ?_, by rw [List.length_cons]; omega, .inr F⟩
    have e := bits_eq.mp e
    by_cases c : x = n₀
    · exact e x (c ▸ List.mem_cons_self)
    have nT' : n ∉ T := fun h => nT (.tail _ h)
    have p := share h hn h₀ (g := fun w => (bits T w, decide (x ∈ w)))
      (fun w => Prod.ext (bits_without nT' w) (decide_eq_decide.mpr (has_without ne w)))
      fun w => Prod.ext (bits_without n₀T w) (decide_eq_decide.mpr (has_without c w))
    obtain ⟨u', hu', eu⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_map_of_mem hu))
    obtain ⟨v', hv', ev⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_map_of_mem hv))
    obtain ⟨u₁, u₂⟩ := Prod.mk.inj eu
    obtain ⟨v₁, v₂⟩ := Prod.mk.inj ev
    have := sep u' hu' v' hv' (u₁.trans ((bits_eq.mpr fun y hy => e y (.tail _ hy)).trans v₁.symm)) x mx
    exact (decide_eq_decide.mp u₂).symm.trans (this.trans (decide_eq_decide.mp v₂))

/-! ## The result -/

/-- **Four sets of fields give the fields of each view.** Any views on seven fields or more that agree have them. -/
theorem masks (h : Parts 4 P xs) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) : ∃ ms, Masks P xs ms := by
  obtain ⟨T, G⟩ := key h (by omega)
  obtain ⟨rs, R⟩ := labelled (A := []) (lab := fun _ => false) h hx h₇ G (fun _ _ _ => rfl) (Nat.zero_le 2)
  refine ⟨rs.map Prod.fst, (List.length_map _).trans R.four, List.forall_mem_map.mpr R.own, fun m hm => ?_⟩
  have := (R.shows m hm List.not_mem_nil).map Prod.fst
  rwa [List.map_map, List.map_map, show Prod.fst ∘ (fun r : List α × Bool =>
      (without m r.1, r.2)) = without m ∘ Prod.fst from rfl,
    ← List.map_map (g := without m)] at this

/-- **No other sets do.** -/
theorem masks_unique {ms ms' : List (List α)} (M : Masks P xs ms) (M' : Masks P xs ms') (hx : xs.Nodup)
    (h₇ : 7 ≤ xs.length) :
    ms.Perm ms' := by
  have := ((M.slots []).unique (M'.slots []) hx h₇ (Nat.zero_le 2)).map Prod.fst
  rwa [List.map_map, List.map_map, show Prod.fst ∘ (fun d : List α => (d, false)) = id from rfl, List.map_id,
      List.map_id] at this

/-- **Each question has an answer in each slot**, whatever the masks are. -/
theorem marks (h : Parts 4 P xs) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) {ms : List (List α)} (M : Masks P xs ms)
    (q : α × α) :
    ∃ rs, Marks P xs ms q rs := by
  obtain ⟨T, G⟩ := key h (by omega)
  have sees {m : α} (s : Sees m q) : m ∉ [q.1, q.2] := fun h =>
    (List.mem_cons.mp h).elim s.1 fun h => s.2 (List.mem_singleton.mp h)
  obtain ⟨rs, R⟩ := labelled (A := [q.1, q.2]) (lab := says q) h hx h₇ G
    (fun m hm w => says_without ⟨fun e => hm (e ▸ .head _), fun e => hm (e ▸ .tail _ (.head _))⟩ w) (Nat.le_refl 2)
  exact ⟨rs, R.fields hx h₇ M (Nat.le_refl 2), fun m hm s => R.shows m hm (sees s)⟩

/-- **No other answers are right.** -/
theorem marks_unique {ms ms' : List (List α)} {q : α × α} {rs rs' : List (List α × Bool)} (M : Masks P xs ms)
    (M' : Masks P xs ms')
    (R : Marks P xs ms q rs) (R' : Marks P xs ms' q rs') (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) : rs.Perm rs' := by
  have lab {ms : List (List α)} {rs : List (List α × Bool)} (M : Masks P xs ms) (R : Marks P xs ms q rs) :
      Labelled P xs [q.1, q.2] (says q) rs :=
    ⟨(List.length_map _).symm.trans (R.slots.length_eq.trans M.four), fun r hr => M.own _
        (R.slots.mem_iff.mp (List.mem_map_of_mem hr)),
      fun m hm h => R.shows m hm ⟨fun e => h (e ▸ .head _), fun e => h (e ▸ .tail _ (.head _))⟩⟩
  exact (lab M R).unique (lab M' R') hx h₇ (Nat.le_refl 2)

/-! ## Counts -/

/-- How often the slots with the full mask `d` say yes. -/
def times (rs : List (List α × Bool)) (d : List α) : Nat := rs.countP fun r => decide (r.1 = d) && r.2

/-- **A view counts what the slots count**: the words with the fields `e` that say yes are the slots whose mask becomes
`e`. -/
theorem Marks.count {ms : List (List α)} {q : α × α} {rs : List (List α × Bool)} (R : Marks P xs ms q rs) {m : α}
    (hm : m ∈ xs)
    (s : Sees m q) (e : List α) : ((P m).countP fun w => decide (mask xs w = e) && says q w) =
      rs.countP fun r => decide (without m r.1 = e) && r.2 := by
  have := (R.shows m hm s).countP_eq fun r => decide (r.1 = e) && r.2
  rwa [List.countP_map, List.countP_map] at this

/-- **Where a mask keeps apart from the others, a view shows its own count.** -/
theorem Marks.count_apart {ms : List (List α)} {q : α × α} {rs : List (List α × Bool)} (R : Marks P xs ms q rs) {m : α}
    (hm : m ∈ xs)
    (s : Sees m q) {d : List α} (apart : ∀ e ∈ ms, without m e = without m d → e = d) :
    ((P m).countP fun w => decide (mask xs w = without m d) && says q w) = times rs d := by
  rw [R.count hm s]
  refine List.countP_congr fun r hr => ?_
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  exact and_congr_left fun _ => ⟨apart _ (R.slots.mem_iff.mp (List.mem_map_of_mem hr)), congrArg _⟩

/-- **Where only two masks become equal, a view shows the sum.** -/
theorem Marks.count_two {ms : List (List α)} {q : α × α} {rs : List (List α × Bool)} (R : Marks P xs ms q rs) {m : α}
    (hm : m ∈ xs)
    (s : Sees m q) {d e : List α} (ne : d ≠ e) (eq : without m d = without m e)
    (only : ∀ f ∈ ms, without m f = without m d → f = d ∨ f = e) :
    ((P m).countP fun w => decide (mask xs w = without m d) && says q w) = times rs d + times rs e := by
  rw [R.count hm s]
  unfold times
  have mem : ∀ r ∈ rs, r.1 ∈ ms := fun r hr => R.slots.mem_iff.mp (List.mem_map_of_mem hr)
  clear R
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ih := ih fun r hr => mem r (.tail _ hr)
    have o := only r.1 (mem r List.mem_cons_self)
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    by_cases c : r.1 = d
    · rw [c, decide_eq_true rfl, decide_eq_true rfl, decide_eq_false ne]
      cases r.2 <;> simp only [Bool.true_and, Bool.false_and, ite_true, Bool.false_eq_true, ite_false] <;> omega
    · by_cases c' : r.1 = e
      · rw [c', decide_eq_true eq.symm, decide_eq_true rfl, decide_eq_false ne.symm]
        cases r.2 <;> simp only [Bool.true_and, Bool.false_and, ite_true, Bool.false_eq_true, ite_false] <;> omega
      · rw [decide_eq_false c, decide_eq_false c', decide_eq_false fun h => (o h).elim c c']
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]; omega

/-! ## Anchors for the masks -/

/-- **At most three fields tell the masks apart, and at most two if two masks are equal.** -/
theorem Masks.anchors {ms : List (List α)} (M : Masks P xs ms) : ∃ T : List α, (∀ x ∈ T, x ∈ xs) ∧
    (∀ d ∈ ms, ∀ e ∈ ms, bits T d = bits T e → d = e) ∧ T.length ≤ 3 ∧ (ms.Nodup ∨ T.length ≤ 2) := by
  obtain ⟨T, sub, sep, len, two⟩ := separate xs ms
  rw [M.four] at len two
  refine ⟨T, fun x hx => (sub x hx).1, fun d hd e he h => ?_, len, two.imp (fun nd => ?_) fun h => by omega⟩
  · rw [← M.own d hd, ← M.own e he]
    exact List.filter_congr fun x hx => decide_eq_decide.mpr (sep d hd e he h x hx)
  · have := finer (g := id) nd fun u _ v _ e => congrArg (bits T) e
    rwa [List.map_id] at this

/-- **A field that varies among the masks varies in each view that has it**, and the other way round. -/
theorem Masks.mem_iff {ms : List (List α)} (M : Masks P xs ms) {m x : α} (hm : m ∈ xs) (hx : x ∈ xs) (ne : x ≠ m) :
    ((∃ d ∈ ms, x ∈ d) ↔ ∃ w ∈ P m, x ∈ w) ∧ ((∃ d ∈ ms, x ∉ d) ↔ ∃ w ∈ P m, x ∉ w) := by
  have p := M.shows m hm
  have a {d : List α} : x ∈ without m d ↔ x ∈ d := has_without ne d
  have b {w : List α} : x ∈ mask xs w ↔ x ∈ w := mem_mask.trans (and_iff_right hx)
  have to {d : List α} (hd : d ∈ ms) : ∃ w ∈ P m, (x ∈ w ↔ x ∈ d) := by
    obtain ⟨w, hw, e⟩ := List.mem_map.mp (p.mem_iff.mpr (List.mem_map_of_mem hd))
    exact ⟨w, hw, b.symm.trans (e ▸ a)⟩
  have fro {w : List α} (hw : w ∈ P m) : ∃ d ∈ ms, (x ∈ d ↔ x ∈ w) := by
    obtain ⟨d, hd, e⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_map_of_mem hw))
    exact ⟨d, hd, a.symm.trans (e ▸ b)⟩
  refine ⟨⟨fun ⟨d, hd, y⟩ => ?_, fun ⟨w, hw, y⟩ => ?_⟩, ⟨fun ⟨d, hd, y⟩ => ?_, fun ⟨w, hw, y⟩ => ?_⟩⟩
  · exact (to hd).imp fun _ h => ⟨h.1, h.2.mpr y⟩
  · exact (fro hw).imp fun _ h => ⟨h.1, h.2.mpr y⟩
  · exact (to hd).imp fun _ h => ⟨h.1, fun z => y (h.2.mp z)⟩
  · exact (fro hw).imp fun _ h => ⟨h.1, fun z => y (h.2.mp z)⟩

end Cleap.Trace.Obs.FieldsEnv.Masks
