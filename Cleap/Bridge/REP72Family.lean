import Cleap.Bridge.REP61Tight

/-!
# Cleap.Bridge.REP72Family: tables with bijective deletions and without the empty tail (step REP72)

doc/TASK-LEAN-AFTER-867.md; doc/NOTE-ONE-EXTRA-TAIL.md, case B; doc/DESIGN.md D24, D33, Q22. A *word* is a list without
repetitions of some letters: the tail of an order, its letters the fields that are left.

* **`Bijective`**: erasing any one letter gives each word over the others exactly once. Nothing is said about the empty
  word. **`tight_iff_empty`**: with the empty word this is a tight table of step REP61.
* `Surplus e`: erasing any letter gives each word over the others once, and `e` without that letter once more.
  **`surplus_empty_iff`**: a table has the surplus `[]` exactly if it has the empty word and is bijective once that is taken
  out. `Surplus.length`: such a table has one member more than the least number of step REP46. **`Bijective.covers`**: it
  meets the condition of that step.
* **`Fam`**: a bijective table without the empty word, as a predicate on words. `Fam.single`, `Fam.no_pair`:
  each letter alone is a word, and no two are.
* **`Refuted`**: no such table has certain words. `Refuted.onto`: this stays true if the letters get other names, also
  among more letters. `Refuted.back`: and if all words are read backwards.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Bij

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-! ## Lists of words -/

/-- **A table with bijective deletions** over the letters `xs`. -/
structure Bijective (ws : List (List α)) (xs : List α) : Prop where
  /-- No word is there twice. -/
  distinct : ws.Nodup
  /-- No word has a letter twice. -/
  nodup : ∀ w ∈ ws, w.Nodup
  /-- Each has letters of `xs` only. -/
  over : ∀ w ∈ ws, ∀ x ∈ w, x ∈ xs
  /-- Each word without `m` comes from some word of the table. -/
  each : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → ∃ w ∈ ws, without m w = u
  /-- And from one only. -/
  once : ∀ m ∈ xs, ∀ w ∈ ws, ∀ v ∈ ws, without m w = without m v → w = v

/-- **With the empty word these are the tight tables** of step REP61. -/
theorem tight_iff_empty {ws : List (List α)} {xs : List α} : Tight ws xs ↔ Bijective ws xs ∧ [] ∈ ws :=
  ⟨fun h => ⟨⟨h.distinct, h.nodup, h.over, h.each, h.once⟩, h.empty⟩,
    fun ⟨h, e⟩ => ⟨e, h.distinct, h.nodup, h.over, h.each, h.once⟩⟩

/-- **A table with one surplus word** `e`: for each letter `m`, erasing `m` gives each word over the others once, and `e`
without `m` once more. The table may have `e` or not. -/
structure Surplus (e : List α) (ws : List (List α)) (xs : List α) : Prop where
  /-- No word has a letter twice. -/
  nodup : ∀ w ∈ ws, w.Nodup
  /-- Each has letters of `xs` only. -/
  over : ∀ w ∈ ws, ∀ x ∈ w, x ∈ xs
  /-- What erasing a letter gives, counted. -/
  counts : ∀ m ∈ xs, (ws.map (without m)).Perm (without m e :: seqs (without m xs) xs.length)

theorem mem_erased {m : α} {u xs : List α} : u ∈ seqs (without m xs) xs.length ↔ u.Nodup ∧ ∀ x ∈ u, x ∈ xs ∧ x ≠ m := by
  constructor
  · exact fun h => ⟨nodup_of_mem_seqs h, fun x hx => mem_without.mp (of_mem_seqs h x hx)⟩
  · exact fun ⟨h, hs⟩ => mem_seqs_of h (fun x hx => mem_without.mpr (hs x hx))
      (length_le_of_nodup h fun x hx => (hs x hx).1)

omit [DecidableEq α] [DecidableEq β] in
theorem nodup_map_inj {f : α → β} {l : List α} (h : (l.map f).Nodup) : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  induction l with
  | nil => exact fun _ hx => nomatch hx
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp (List.map_cons ▸ h)
    intro x hx y hy e
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (h₁ (List.mem_map.mpr ⟨y, hy', e.symm⟩)).elim
    · exact (h₁ (List.mem_map.mpr ⟨x, hx', e⟩)).elim
    · exact ih h₂ x hx' y hy' e

omit [DecidableEq α] [DecidableEq β] in
theorem nodup_of_nodup_map {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => .nil
  | _ :: _, h => by
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp (List.map_cons ▸ h)
    exact List.nodup_cons.mpr ⟨fun hx => h₁ (List.mem_map_of_mem hx), nodup_of_nodup_map h₂⟩

omit [DecidableEq α] in
/-- Two lists without repetitions and with the same members. The library's lemma for this uses the axiom of choice. -/
theorem perm_same : ∀ {l r : List α}, l.Nodup → r.Nodup → (∀ x, x ∈ l ↔ x ∈ r) → l.Perm r
  | [], [], _, _, _ => .nil
  | [], y :: _, _, _, h => nomatch (h y).mpr List.mem_cons_self
  | a :: l, r, hl, hr, h => by
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ((h a).mp List.mem_cons_self)
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp hl
    have hr := (List.perm_middle.nodup_iff.mp hr : (a :: (p ++ q)).Nodup)
    obtain ⟨h₃, h₄⟩ := List.nodup_cons.mp hr
    refine ((perm_same h₂ h₄ fun x => ?_).cons a).trans List.perm_middle.symm
    have hm : x ∈ p ++ a :: q ↔ x = a ∨ x ∈ p ++ q := List.perm_middle.mem_iff.trans List.mem_cons
    constructor
    · intro hx
      exact (hm.mp ((h x).mp (List.mem_cons_of_mem _ hx))).resolve_left fun e => h₁ (e ▸ hx)
    · intro hx
      exact (List.mem_cons.mp ((h x).mpr (hm.mpr (.inr hx)))).resolve_left fun e => h₃ (e ▸ hx)

omit [DecidableEq α] [DecidableEq β] in
/-- A member can be put in front. The library's lemma for this uses the axiom of choice. -/
theorem perm_front {γ : Type} [BEq γ] [LawfulBEq γ] {x : γ} : ∀ {l : List γ}, x ∈ l → l.Perm (x :: l.erase x)
  | a :: l, h => by
    rw [List.erase_cons]
    cases e : a == x with
    | true => rw [eq_of_beq e]; exact .refl _
    | false =>
      have ne : x ≠ a := fun e' => by rw [e', beq_self_eq_true] at e; cases e
      exact ((perm_front ((List.mem_cons.mp h).resolve_left ne)).cons a).trans (List.Perm.swap x a _)

/-- Bijective deletions, counted. -/
theorem bijective_iff {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h₀ : xs ≠ []) : Bijective ws xs ↔
    (∀ w ∈ ws, w.Nodup) ∧ (∀ w ∈ ws, ∀ x ∈ w, x ∈ xs) ∧
      ∀ m ∈ xs, (ws.map (without m)).Perm (seqs (without m xs) xs.length) := by
  constructor
  · refine fun h => ⟨h.nodup, h.over, fun m hm => ?_⟩
    refine perm_same (nodup_map h.distinct (h.once m hm)) (seqs_nodup _ (hx.sublist List.filter_sublist)) fun u =>
      ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      exact mem_erased.mpr ⟨(h.nodup w hw).sublist List.filter_sublist, fun x hx =>
        ⟨h.over w hw x (mem_without.mp hx).1, (mem_without.mp hx).2⟩⟩
    · obtain ⟨h₁, h₂⟩ := mem_erased.mp hu
      obtain ⟨w, hw, rfl⟩ := h.each m hm u h₁ h₂
      exact List.mem_map_of_mem hw
  · rintro ⟨h₁, h₂, h₃⟩
    have hn : ∀ m ∈ xs, (ws.map (without m)).Nodup := fun m hm =>
      (h₃ m hm).nodup_iff.mpr (seqs_nodup _ (hx.sublist List.filter_sublist))
    obtain ⟨m₀, hm₀⟩ := List.exists_mem_of_ne_nil _ h₀
    refine ⟨nodup_of_nodup_map (hn m₀ hm₀), h₁, h₂, fun m hm u hu hs => ?_, fun m hm => nodup_map_inj (hn m hm)⟩
    exact List.mem_map.mp ((h₃ m hm).mem_iff.mpr (mem_erased.mpr ⟨hu, hs⟩))

/-- **The empty word is the surplus exactly if the rest has bijective deletions.** One direction adjoins the empty word, the
other takes it out. -/
theorem surplus_iff {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h₀ : xs ≠ []) :
    Surplus [] ([] :: ws) xs ↔ Bijective ws xs := by
  rw [bijective_iff hx h₀]
  constructor
  · exact fun h => ⟨fun w hw => h.nodup w (List.mem_cons_of_mem _ hw), fun w hw => h.over w (List.mem_cons_of_mem _ hw),
      fun m hm => (List.perm_cons _).mp (h.counts m hm)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun m hm => (List.perm_cons _).mpr (h₃ m hm)⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .nil
      · exact h₁ w hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact fun _ h => nomatch h
      · exact h₂ w hw

/-- The same for a table that has the empty word anywhere. -/
theorem surplus_erase {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h₀ : xs ≠ []) (he : [] ∈ ws) :
    Surplus [] ws xs ↔ Bijective (ws.erase []) xs := by
  have p : ws.Perm ([] :: ws.erase []) := perm_front he
  rw [← surplus_iff hx h₀]
  exact ⟨fun h => ⟨fun w hw => h.nodup w (p.mem_iff.mpr hw), fun w hw => h.over w (p.mem_iff.mpr hw),
      fun m hm => (p.map _).symm.trans (h.counts m hm)⟩,
    fun h => ⟨fun w hw => h.nodup w (p.mem_iff.mp hw), fun w hw => h.over w (p.mem_iff.mp hw),
      fun m hm => (p.map _).trans (h.counts m hm)⟩⟩

omit [DecidableEq α] [DecidableEq β] in
/-- A list without repetitions can't be mapped to one in which `u` is twice, if it has at most one member that becomes `u`. -/
theorem not_perm {f : α → β} {l : List α} {u : β} {r : List β} (hn : l.Nodup) (hu : u ∈ r)
    (one : ∀ x ∈ l, ∀ y ∈ l, f x = u → f y = u → x = y) : ¬ (l.map f).Perm (u :: r) := fun h => by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp (h.mem_iff.mpr List.mem_cons_self)
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
  have h' : ((p ++ q).map f).Perm r := by
    refine (List.perm_cons (f x)).mp ?_
    rw [List.map_append, List.map_cons] at h
    rw [List.map_append]
    exact List.perm_middle.symm.trans (e ▸ h)
  obtain ⟨y, hy, e'⟩ := List.mem_map.mp (h'.mem_iff.mpr hu)
  have hn := (List.perm_middle.nodup_iff.mp hn : (x :: (p ++ q)).Nodup)
  have hy' : y ∈ p ++ x :: q := List.perm_middle.mem_iff.mpr (List.mem_cons_of_mem _ hy)
  exact (List.nodup_cons.mp hn).1 (one x hx y hy' e e' ▸ hy)

/-- **A table whose surplus is the empty word has the empty word**, if no word is there twice. Otherwise only the letter `m`
alone would be empty without `m`, and the empty word has to come twice. -/
theorem surplus_empty {ws : List (List α)} {xs : List α} (hn : ws.Nodup) (h₀ : xs ≠ []) (h : Surplus [] ws xs) :
    [] ∈ ws := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ h₀
  by_cases he : [] ∈ ws
  · exact he
  · refine (not_perm hn (mem_erased.mpr ⟨.nil, fun _ h => nomatch h⟩) (fun x hx y hy ex ey => ?_) (h.counts m hm)).elim
    have key : ∀ x ∈ ws, without m x = [] → x = [m] := fun x hx e => by
      rcases put_in (h.nodup x hx) e with rfl | ⟨p, q, e', rfl⟩
      · exact (he hx).elim
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e'.symm
        rfl
    exact (key x hx ex).trans (key y hy ey).symm

/-- **The two forms of case B are equivalent.** A table without repetitions has the surplus `[]` exactly if it has the empty
word and its other words are bijective. -/
theorem surplus_empty_iff {ws : List (List α)} {xs : List α} (hn : ws.Nodup) (hx : xs.Nodup) (h₀ : xs ≠ []) :
    Surplus [] ws xs ↔ [] ∈ ws ∧ Bijective (ws.erase []) xs :=
  ⟨fun h => have he := surplus_empty hn h₀ h; ⟨he, (surplus_erase hx h₀ he).mp h⟩,
    fun ⟨he, h⟩ => (surplus_erase hx h₀ he).mpr h⟩

/-- The number of words over the letters without `m`. -/
theorem erased_length {m : α} {xs : List α} (hx : xs.Nodup) (hm : m ∈ xs) :
    (seqs (without m xs) xs.length).length = arrangements (xs.length - 1) := by
  have len := without_length hx hm
  have hn : (without m xs).Nodup := hx.sublist List.filter_sublist
  rw [seqs_length hn (len ▸ Nat.le_succ _), ← len, Nat.add_sub_cancel]

/-- A bijective table has as many words as there are over one letter less, 1,957 for seven letters. -/
theorem Bijective.length {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h₀ : xs ≠ []) (h : Bijective ws xs) :
    ws.length = arrangements (xs.length - 1) := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ h₀
  rw [← erased_length hx hm, ← (((bijective_iff hx h₀).mp h).2.2 m hm).length_eq, List.length_map]

/-- And a table with one surplus word has one more, 1,958 for seven letters. -/
theorem Surplus.length {e : List α} {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h₀ : xs ≠ [])
    (h : Surplus e ws xs) : ws.length = arrangements (xs.length - 1) + 1 := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ h₀
  rw [← erased_length hx hm, ← List.length_cons (a := without m e), ← (h.counts m hm).length_eq, List.length_map]

/-- **Adjoining the empty word to a bijective table meets the condition** of step REP46, for two letters or more. -/
theorem Bijective.covers {ws : List (List α)} {xs : List α} (h : Bijective ws xs) (h₂ : 2 ≤ xs.length)
    (hx : xs.Nodup) : Passes ([] :: ws) (wanted xs) xs := by
  refine ⟨List.mem_cons_self, fun m hm t ht => ⟨?_, fun _ => ?_⟩⟩
  · have ht := (List.mem_filter.mp ht).1
    obtain ⟨w, hw, e⟩ := h.each m hm (without m t) ((nodup_of_mem_seqs ht).sublist List.filter_sublist) fun x hx =>
      ⟨of_mem_seqs ht x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
    exact ⟨w, List.mem_cons_of_mem _ hw, e⟩
  · -- Some word has the letter `m`: the one that is `[m]` without another letter.
    obtain ⟨m', hm', ne⟩ : ∃ m' ∈ xs, m' ≠ m := by
      obtain ⟨a, b, ha, hb, ne⟩ := two_of hx h₂
      by_cases e : a = m
      · exact ⟨b, hb, fun e' => ne (e.trans e'.symm)⟩
      · exact ⟨a, ha, e⟩
    obtain ⟨w, hw, e⟩ := h.each m' hm' [m] (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩) fun x hx => by
      cases List.mem_singleton.mp hx; exact ⟨hm, ne.symm⟩
    exact ⟨w, List.mem_cons_of_mem _ hw, (mem_without.mp (e ▸ List.mem_cons_self : m ∈ without m' w)).1⟩

/-! ## Predicates on words -/

/-- **A table with bijective deletions and without the empty word**, as a predicate. -/
structure Fam (xs : List α) (F : List α → Prop) : Prop where
  /-- Its words have no letter twice, and letters of `xs` only. -/
  word : ∀ w, F w → w.Nodup ∧ ∀ x ∈ w, x ∈ xs
  /-- Each word without `m` comes from some word of the table. -/
  some : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → ∃ w, F w ∧ without m w = u
  /-- And from one only. -/
  one : ∀ m ∈ xs, ∀ w v, F w → F v → without m w = without m v → w = v
  /-- The empty word isn't there. -/
  none : ¬ F []

theorem Bijective.fam {ws : List (List α)} {xs : List α} (h : Bijective ws xs) (h₀ : [] ∉ ws) : Fam xs (· ∈ ws) where
  word w hw := ⟨h.nodup w hw, h.over w hw⟩
  some m hm u hu hs := h.each m hm u hu hs
  one m hm w v hw hv := h.once m hm w hw v hv
  none := h₀

/-- **Each letter alone is a word**: nothing else but the empty word is empty without it. -/
theorem Fam.single {xs : List α} {F : List α → Prop} (h : Fam xs F) {x : α} (hx : x ∈ xs) : F [x] := by
  obtain ⟨w, hw, e⟩ := h.some x hx [] .nil fun _ h => nomatch h
  rcases put_in (h.word w hw).1 e with rfl | ⟨p, q, e', rfl⟩
  · exact (h.none hw).elim
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e'.symm
    exact hw

/-- **No two letters are a word**: the first alone would be the same without the second. So no order of the pairs can be
assumed here, unlike in a tight table. -/
theorem Fam.no_pair {xs : List α} {F : List α → Prop} (h : Fam xs F) (x y : α) : ¬ F [x, y] := fun hf => by
  have hx := (h.word _ hf).2 x List.mem_cons_self
  have hy := (h.word _ hf).2 y (List.mem_cons_of_mem _ List.mem_cons_self)
  have ne : x ≠ y := fun e => (List.nodup_cons.mp (h.word _ hf).1).1 (e ▸ List.mem_cons_self)
  have e : without y [x, y] = without y [x] := by rw [without_other ne, without_other ne, without_same]
  cases h.one y hy _ _ hf (h.single hx) e

/-- **No table has these words.** -/
def Refuted (xs : List α) (ws : List (List α)) : Prop := ∀ F, Fam xs F → ¬ ∀ w ∈ ws, F w

theorem Refuted.mono {xs : List α} {ws ws' : List (List α)} (h : Refuted xs ws) (hs : ∀ w ∈ ws, w ∈ ws') : Refuted xs ws' :=
  fun F hF hw => h F hF fun w hw' => hw w (hs w hw')

omit [DecidableEq α] [DecidableEq β] in
/-- A list of values of `σ` is the image of a list. -/
theorem exists_word {σ : β → α} {ys : List β} : ∀ {w : List α}, (∀ x ∈ w, ∃ y ∈ ys, σ y = x) →
    ∃ v : List β, (∀ y ∈ v, y ∈ ys) ∧ v.map σ = w
  | [], _ => ⟨[], (fun _ h => nomatch h), rfl⟩
  | x :: w, h => by
    obtain ⟨y, hy, e⟩ := h x List.mem_cons_self
    obtain ⟨v, hv, e'⟩ := exists_word (w := w) fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: v, fun z hz => ?_, by rw [List.map_cons, e, e']⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hv z hz

omit [DecidableEq α] [DecidableEq β] in
/-- A renaming that keeps the letters `ys` apart keeps the words over them apart. -/
theorem word_inj {σ : β → α} {ys : List β} (inj : ∀ x ∈ ys, ∀ y ∈ ys, σ x = σ y → x = y) : ∀ {v w : List β},
    (∀ x ∈ v, x ∈ ys) → (∀ x ∈ w, x ∈ ys) → v.map σ = w.map σ → v = w
  | [], [], _, _, _ => rfl
  | x :: v, y :: w, hv, hw, e => by
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    rw [inj x (hv x List.mem_cons_self) y (hw y List.mem_cons_self) e₁,
      word_inj inj (fun z hz => hv z (List.mem_cons_of_mem _ hz)) (fun z hz => hw z (List.mem_cons_of_mem _ hz)) e₂]

theorem without_onto {σ : β → α} {ys : List β} (inj : ∀ x ∈ ys, ∀ y ∈ ys, σ x = σ y → x = y) {m : β} (hm : m ∈ ys) :
    ∀ {w : List β}, (∀ x ∈ w, x ∈ ys) → without (σ m) (w.map σ) = (without m w).map σ
  | [], _ => rfl
  | x :: w, h => by
    have ih := without_onto inj hm (w := w) fun z hz => h z (List.mem_cons_of_mem _ hz)
    by_cases e : x = m
    · subst e
      rw [List.map_cons, without_same, without_same, ih]
    · rw [List.map_cons, without_other e, List.map_cons,
        without_other fun e' => e (inj x (h x List.mem_cons_self) m hm e'), ih]

/-- **The words over some of the letters are such a table again**, whatever names these letters get. A word that has another
letter is left out as a whole. -/
theorem Fam.onto {xs : List α} {F : List α → Prop} (h : Fam xs F) {σ : β → α} {ys : List β}
    (inj : ∀ x ∈ ys, ∀ y ∈ ys, σ x = σ y → x = y) (sub : ∀ y ∈ ys, σ y ∈ xs) :
    Fam ys fun w => (∀ y ∈ w, y ∈ ys) ∧ F (w.map σ) where
  word w hw := ⟨nodup_of_nodup_map (h.word _ hw.2).1, hw.1⟩
  some m hm u hu hin := by
    have hin' : ∀ x ∈ u, x ∈ ys := fun x hx => (hin x hx).1
    obtain ⟨w, hw, e⟩ := h.some (σ m) (sub m hm) (u.map σ)
      (nodup_map hu fun x hx y hy => inj x (hin' x hx) y (hin' y hy)) (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ⟨sub y (hin' y hy), fun e => (hin y hy).2 (inj y (hin' y hy) m hm e)⟩)
    obtain ⟨v, hv, rfl⟩ := exists_word (σ := σ) (ys := ys) (w := w) (fun x hx => by
      by_cases ex : x = σ m
      · exact ⟨m, hm, ex.symm⟩
      · obtain ⟨y, hy, e'⟩ := List.mem_map.mp (e ▸ mem_without.mpr ⟨hx, ex⟩ : x ∈ u.map σ)
        exact ⟨y, hin' y hy, e'⟩)
    rw [without_onto inj hm hv] at e
    exact ⟨v, ⟨hv, hw⟩, word_inj inj (fun x hx => hv x (mem_without.mp hx).1) hin' e⟩
  one m hm w v hw hv e := word_inj inj hw.1 hv.1 (h.one (σ m) (sub m hm) _ _ hw.2 hv.2 (by
    rw [without_onto inj hm hw.1, without_onto inj hm hv.1, e]))
  none h' := h.none h'.2

/-- **What is refuted stays refuted under other names**, also among more letters. -/
theorem Refuted.onto {xs : List α} {ys : List β} {ws : List (List β)} (h : Refuted ys ws) (hw : ∀ w ∈ ws, ∀ y ∈ w, y ∈ ys)
    {σ : β → α} (inj : ∀ x ∈ ys, ∀ y ∈ ys, σ x = σ y → x = y) (sub : ∀ y ∈ ys, σ y ∈ xs) :
    Refuted xs (ws.map (List.map σ)) := fun _ hF hs =>
  h _ (hF.onto inj sub) fun w hw' => ⟨hw w hw', hs _ (List.mem_map_of_mem hw')⟩

theorem without_reverse {m : α} {w : List α} : without m w.reverse = (without m w).reverse := List.filter_reverse

omit [DecidableEq α] in
theorem nodup_back {w : List α} : w.reverse.Nodup ↔ w.Nodup :=
  List.pairwise_reverse.trans ⟨fun h => h.imp Ne.symm, fun h => h.imp Ne.symm⟩

/-- The words of a table, read backwards. -/
theorem Fam.back {xs : List α} {F : List α → Prop} (h : Fam xs F) : Fam xs fun w => F w.reverse where
  word w hw := ⟨nodup_back.mp (h.word _ hw).1, fun x hx => (h.word _ hw).2 x (List.mem_reverse.mpr hx)⟩
  some m hm u hu hs := by
    obtain ⟨w, hw, e⟩ := h.some m hm u.reverse (nodup_back.mpr hu) fun x hx => hs x (List.mem_reverse.mp hx)
    exact ⟨w.reverse, by rwa [List.reverse_reverse], by rw [without_reverse, e, List.reverse_reverse]⟩
  one m hm w v hw hv e := List.reverse_inj.mp (h.one m hm _ _ hw hv (by rw [without_reverse, without_reverse, e]))
  none := h.none

theorem Refuted.back {xs : List α} {ws : List (List α)} (h : Refuted xs ws) : Refuted xs (ws.map List.reverse) :=
  fun _ hF hs => h _ hF.back fun _ hw => hs _ (List.mem_map_of_mem hw)

end Cleap.Trace.Obs.FieldsEnv.Bij
