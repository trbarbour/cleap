import Cleap.Bridge.REP137Minority
import Cleap.Bridge.REP139Present
import Cleap.Bridge.REP140Three

/-!
# Cleap.Bridge.REP169Table: the spare words of a table, for any number of them (step REP169)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md. A table with `k` tails more than the least number leaves `k` spare words for each
field `m`, once the required ones are taken out. This module says what is known of them without gluing.

* `Parts k P xs`, `Varies P xs x`, `Shows P xs rows`: the wording that steps REP169 to REP175 share. **`parts_spare`**: spare lists are such parts.
* `has_same`: how many words have a field `x` doesn't depend on the field that is left out.
* **`steady`**: a field that doesn't vary is in no word, or in all words where it can be.
* **`absent_glues`**: if a field is in no word, the words of its own view are the global ones.
* `glues_shows`: global words are global rows.
* `present_tight`: if a field is in all words, the tails without it are a tight table for the others.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Four

variable {α : Type} [DecidableEq α]

/-! ## The shared wording -/

/-- **`k` words for each field, that agree**: each without its field, and any two views on what they share, as multisets. -/
structure Parts (k : Nat) (P : α → List (List α)) (xs : List α) : Prop where
  size : ∀ m ∈ xs, (P m).length = k
  nodup : ∀ m ∈ xs, ∀ w ∈ P m, w.Nodup
  over : ∀ m ∈ xs, ∀ w ∈ P m, ∀ x ∈ w, x ∈ xs ∧ x ≠ m
  agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ((P i).map (without j)).Perm ((P j).map (without i))

/-- The field is in some words of a view and not in others. -/
def Varies (P : α → List (List α)) (xs : List α) (x : α) : Prop :=
  ∃ m ∈ xs, m ≠ x ∧ (∃ u ∈ P m, x ∈ u) ∧ ∃ v ∈ P m, x ∉ v

/-- Two lists of rows say the same to the features `S`, read together, each as often. The rows may be of two kinds. -/
def Like {ρ σ φ : Type} (a : ρ → φ → Bool) (b : σ → φ → Bool) (S : List φ) (A : List ρ) (B : List σ) : Prop :=
  (A.map fun r => S.map (a r)).Perm (B.map fun r => S.map (b r))

/-- **Global rows that show the views**: without each field they say what its words say. -/
def Shows (P : α → List (List α)) (xs : List α) (rows : List (α × α → Bool)) : Prop :=
  ∀ m ∈ xs, ∀ qs : List (α × α), (∀ q ∈ qs, Minority.Sees m q) → Like (fun w q => Minority.says q w) (fun r q => r q) qs (P m) rows

/-- No word has the field. -/
def Nowhere (P : α → List (List α)) (xs : List α) (x : α) : Prop := ∀ m ∈ xs, m ≠ x → ∀ w ∈ P m, x ∉ w

/-- Each word has the field, except in its own view. -/
def Everywhere (P : α → List (List α)) (xs : List α) (x : α) : Prop := ∀ m ∈ xs, m ≠ x → ∀ w ∈ P m, x ∈ w

instance (P : α → List (List α)) (xs : List α) (x : α) : Decidable (Varies P xs x) := inferInstanceAs (Decidable (∃ m ∈ xs, _))
instance (P : α → List (List α)) (xs : List α) (x : α) : Decidable (Nowhere P xs x) := inferInstanceAs (Decidable (∀ m ∈ xs, _))
instance (P : α → List (List α)) (xs : List α) (x : α) : Decidable (Everywhere P xs x) := inferInstanceAs (Decidable (∀ m ∈ xs, _))

/-! ## The spare lists of a table -/

variable {ws : List (List α)} {xs : List α} {P : α → List (List α)} {k : Nat}

/-- **The spare lists of a table with `k` tails too many** are `k` words for each field, and agree. A word that is there twice counts twice. -/
theorem parts_spare (h : Rest.More k ws xs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) : Parts k (Extra.spare ws xs) xs := by
  obtain ⟨size, fit⟩ := Rest.spare_fit h hn h₂
  have tail {m : α} (hm : m ∈ xs) {v : List α} (hv : v ∈ Extra.spare ws xs m) : ∃ w ∈ ws, without m w = v :=
    List.mem_map.mp ((Extra.spare_perm hn h.passes hm).mem_iff.mpr (List.mem_append_right _ hv))
  refine ⟨size, fun m hm v hv => ?_, fun m hm v hv x hx => ?_, fit⟩
  · obtain ⟨w, hw, rfl⟩ := tail hm hv
    exact (h.nodup w hw).sublist List.filter_sublist
  · obtain ⟨w, hw, rfl⟩ := tail hm hv
    exact ⟨h.over w hw x (mem_without.mp hx).1, (mem_without.mp hx).2⟩

/-! ## Presence -/

/-- **How many words have `x`** is the same in each view but its own. -/
theorem has_same (h : Parts k P xs) {x m n : α} (hm : m ∈ xs) (hn : n ∈ xs) (mx : m ≠ x) (nx : n ≠ x) :
    (P m).countP (fun w => decide (x ∈ w)) = (P n).countP fun w => decide (x ∈ w) := by
  by_cases e : m = n
  · rw [e]
  have same {n : α} (nx : n ≠ x) : ((fun w => decide (x ∈ w)) ∘ without n) = fun w : List α => decide (x ∈ w) :=
    funext fun w => decide_eq_decide.mpr (mem_without.trans ⟨And.left, fun hw => ⟨hw, nx.symm⟩⟩)
  have := (h.agree m hm n hn e).countP_eq fun w => decide (x ∈ w)
  rwa [List.countP_map, List.countP_map, same nx, same mx] at this

/-- **A field that doesn't vary is nowhere or everywhere.** -/
theorem steady (h : Parts k P xs) {x : α} (no : ¬ Varies P xs x) : Nowhere P xs x ∨ Everywhere P xs x := by
  by_cases c : Nowhere P xs x
  · exact .inl c
  refine .inr fun m hm mx w hw => ?_
  -- Some word has the field, so each view has one with it.
  obtain ⟨n, hn, nx, u, hu, hx⟩ : ∃ n ∈ xs, n ≠ x ∧ ∃ u ∈ P n, x ∈ u := Decidable.byContradiction fun a =>
    c fun n hn nx u hu hx => a ⟨n, hn, nx, u, hu, hx⟩
  have some : 0 < (P m).countP fun w => decide (x ∈ w) :=
    has_same h hm hn mx nx ▸ List.countP_pos_iff.mpr ⟨u, hu, decide_eq_true hx⟩
  obtain ⟨v, hv, hx⟩ := List.countP_pos_iff.mp some
  exact Decidable.byContradiction fun a => no ⟨m, hm, mx, ⟨v, hv, of_decide_eq_true hx⟩, w, hw, a⟩

omit [DecidableEq α] in
theorem filter_all {p : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.filter p = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filter_cons, h x List.mem_cons_self, ite_eq_left rfl, filter_all fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem without_none {x : α} {w : List α} (h : x ∉ w) : without x w = w :=
  filter_all fun y hy => congrArg not (decide_eq_false fun e : y = x => h (e ▸ hy))

theorem map_without_none {x : α} {ws : List (List α)} (h : ∀ w ∈ ws, x ∉ w) : ws.map (without x) = ws :=
  (List.map_congr_left fun w hw => without_none (h w hw)).trans (List.map_id' ws)

/-- **If no word has `x`, its own view is glued**: its words are over the other fields, and each other view is theirs without one field. -/
theorem absent_glues (h : Parts k P xs) {x : α} (hx : x ∈ xs) (no : Nowhere P xs x) : Rest.Glues P xs (P x) where
  clean w hw := ⟨h.nodup x hx w hw, fun y hy => (h.over x hx w hw y hy).1⟩
  gives m hm := by
    by_cases e : m = x
    · rw [e, map_without_none fun w hw a => (h.over x hx w hw x a).2 rfl]
    · have := h.agree m hm x hx e
      rwa [map_without_none (no m hm e)] at this

/-- **What global words say shows the views.** -/
theorem glues_shows {rs : List (List α)} (G : Rest.Glues P xs rs) : Shows P xs (rs.map fun w q => Minority.says q w) :=
  fun m hm qs hq => by
    have := (G.gives m hm).map fun w => qs.map fun q => Minority.says q w
    unfold Like
    rw [List.map_map] at this ⊢
    refine this.trans (.of_eq (List.map_congr_left fun w _ => List.map_congr_left fun q h => ?_))
    exact Minority.says_without (hq q h) w

/-- **If all words have `x`, its face is tight.** -/
theorem present_tight (h : Rest.More k ws xs) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) {x : α} (hx : x ∈ xs)
    (all : Everywhere (Extra.spare ws xs) xs x) : Tight (keep (without x xs) ws) (without x xs) :=
  (Present.over_spare hn h.passes).tight hn h₃ hx all

end Cleap.Trace.Obs.FieldsEnv.Four
