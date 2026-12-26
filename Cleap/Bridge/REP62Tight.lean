import Cleap.Bridge.REP53Quick

/-!
# Cleap.Bridge.REP62Tight: tables in which each deletion gives each word once (step REP62)

doc/TASK-LEAN-AFTER-811.md; doc/NOTE-SEVEN-FIELDS.md; doc/DESIGN.md D24, D33, Q22. A *word* is a list without repetitions
of some letters: the tail of an order, its letters the fields that are left. A *table* is a set of words, given as a
predicate.

* **`Tight`**: from the words of the table, each letter `m` once taken out, comes each word over the other letters, and from
  one word of the table only. **`tight_of_least`**: the tails of a family that meets the condition of step REP46, and has
  no more of them than the bound, are such a table.
* **`Normal`**: the table has each pair in the order of the alphabet. This is assumed where it is needed. That each tight
  table has such an order is claimed in the note and not proved here.
* These names are in the namespace `Search`. Step REP61 has a `Tight` of its own, for lists, with the empty tail and
  without a tail twice.
* **`Tight.onto`**: the words of a tight table over some of its letters, renamed, are a tight table.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Search

section Tight

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- **A tight table** over the letters `xs`. -/
structure Tight (xs : List α) (F : List α → Prop) : Prop where
  /-- Its words have no letter twice, and letters of `xs` only. -/
  word : ∀ w, F w → w.Nodup ∧ ∀ x ∈ w, x ∈ xs
  /-- Each word without `m` comes from some word of the table. -/
  some : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → ∃ w, F w ∧ without m w = u
  /-- And from one only. -/
  one : ∀ m ∈ xs, ∀ w v, F w → F v → without m w = without m v → w = v

/-- **A normalized table**: it has the pair `[x, y]` whenever `x` is before `y` in `xs`. -/
def Normal (xs : List α) (F : List α → Prop) : Prop := xs.Pairwise fun x y => F [x, y]

omit [DecidableEq α] [DecidableEq β] in
/-- A list of values of `σ` is the image of a list. -/
theorem exists_map {σ : β → α} {ys : List β} : ∀ {w : List α}, (∀ x ∈ w, ∃ y ∈ ys, σ y = x) →
    ∃ v : List β, (∀ y ∈ v, y ∈ ys) ∧ v.map σ = w
  | [], _ => ⟨[], (fun _ h => nomatch h), rfl⟩
  | x :: w, h => by
    obtain ⟨y, hy, e⟩ := h x List.mem_cons_self
    obtain ⟨v, hv, e'⟩ := exists_map (w := w) fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: v, fun z hz => ?_, by rw [List.map_cons, e, e']⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hv z hz

omit [DecidableEq α] [DecidableEq β] in
/-- A renaming that keeps the letters `ys` apart keeps the words over them apart. -/
theorem map_inj {σ : β → α} {ys : List β} (inj : ∀ x ∈ ys, ∀ y ∈ ys, σ x = σ y → x = y) : ∀ {v w : List β},
    (∀ x ∈ v, x ∈ ys) → (∀ x ∈ w, x ∈ ys) → v.map σ = w.map σ → v = w
  | [], [], _, _, _ => rfl
  | x :: v, y :: w, hv, hw, e => by
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    rw [inj x (hv x List.mem_cons_self) y (hw y List.mem_cons_self) e₁,
      map_inj inj (fun z hz => hv z (List.mem_cons_of_mem _ hz)) (fun z hz => hw z (List.mem_cons_of_mem _ hz)) e₂]

theorem without_rename {σ : β → α} {ys : List β} (inj : ∀ x ∈ ys, ∀ y ∈ ys, σ x = σ y → x = y) {m : β} (hm : m ∈ ys) :
    ∀ {w : List β}, (∀ x ∈ w, x ∈ ys) → without (σ m) (w.map σ) = (without m w).map σ
  | [], _ => rfl
  | x :: w, h => by
    have ih := without_rename inj hm (w := w) fun z hz => h z (List.mem_cons_of_mem _ hz)
    have e : decide (σ x = σ m) = decide (x = m) :=
      decide_eq_decide.mpr ⟨inj x (h x List.mem_cons_self) m hm, congrArg σ⟩
    unfold without at ih ⊢
    rw [List.map_cons, List.filter_cons, List.filter_cons, ih, e]
    cases decide (x = m) <;> rfl

omit [DecidableEq α] [DecidableEq β] in
theorem nodup_map {σ : β → α} {ys : List β} (inj : ∀ x ∈ ys, ∀ y ∈ ys, σ x = σ y → x = y) : ∀ {w : List β},
    (∀ x ∈ w, x ∈ ys) → w.Nodup → (w.map σ).Nodup
  | [], _, _ => .nil
  | x :: w, h, hn => by
    have h' : ∀ z ∈ w, z ∈ ys := fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨a, b⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨fun hx => ?_, nodup_map inj h' b⟩
    obtain ⟨z, hz, e⟩ := List.mem_map.mp hx
    exact a (inj z (h' z hz) x (h x List.mem_cons_self) e ▸ hz)

omit [DecidableEq α] [DecidableEq β] in
theorem nodup_of_map {σ : β → α} : ∀ {w : List β}, (w.map σ).Nodup → w.Nodup
  | [], _ => .nil
  | x :: w, h => by
    obtain ⟨a, b⟩ := List.nodup_cons.mp (List.map_cons ▸ h)
    exact List.nodup_cons.mpr ⟨fun hx => a (List.mem_map_of_mem hx), nodup_of_map b⟩

/-- **The words over some of the letters are a tight table again**, whatever names these letters get. A word that has
another letter is left out as a whole. -/
theorem Tight.onto {xs : List α} {F : List α → Prop} (h : Tight xs F) {σ : β → α} {ys : List β}
    (inj : ∀ x ∈ ys, ∀ y ∈ ys, σ x = σ y → x = y) (sub : ∀ y ∈ ys, σ y ∈ xs) :
    Tight ys fun w => (∀ y ∈ w, y ∈ ys) ∧ F (w.map σ) where
  word w hw := ⟨nodup_of_map (h.word _ hw.2).1, hw.1⟩
  some m hm u hu hin := by
    have hin' : ∀ x ∈ u, x ∈ ys := fun x hx => (hin x hx).1
    obtain ⟨w, hw, e⟩ := h.some (σ m) (sub m hm) (u.map σ) (nodup_map inj hin' hu) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨sub y (hin' y hy), fun e => (hin y hy).2 (inj y (hin' y hy) m hm e)⟩)
    obtain ⟨v, hv, rfl⟩ := exists_map (σ := σ) (ys := ys) (w := w) (fun x hx => by
      by_cases ex : x = σ m
      · exact ⟨m, hm, ex.symm⟩
      · obtain ⟨y, hy, e'⟩ := List.mem_map.mp (e ▸ mem_without.mpr ⟨hx, ex⟩ : x ∈ u.map σ)
        exact ⟨y, hin' y hy, e'⟩)
    rw [without_rename inj hm hv] at e
    exact ⟨v, ⟨hv, hw⟩, map_inj inj (fun x hx => hv x (mem_without.mp hx).1) hin' e⟩
  one m hm w v hw hv e := map_inj inj hw.1 hv.1 (h.one (σ m) (sub m hm) _ _ hw.2 hv.2 (by
    rw [without_rename inj hm hw.1, without_rename inj hm hv.1, e]))

/-- **A family of the least size gives a tight table**: the tails at one place, if there are two fields left or more. -/
theorem tight_of_least {ws : List (List α)} {xs : List α} (hx : xs.Nodup) (h₂ : 2 ≤ xs.length)
    (h : Passes ws (wanted xs) xs) (hl : ws.length ≤ low xs.length) : Tight xs (· ∈ ws) where
  word := (nodup hx h₂ h hl).2
  some m hm u hu hin := by
    obtain ⟨w, hw, e⟩ := List.mem_map.mp (h.onto hx hm u (mem_seqs_of hu (fun x hx' => mem_without.mpr (hin x hx'))
      (length_le_of_nodup hu fun x hx' => (hin x hx').1)))
    exact ⟨w, hw, e⟩
  one m hm w v hw hv e := by
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hw
    rcases List.mem_append.mp hv with hv | hv
    · exact ((one_each hx h₂ h hl hm).2 v (List.mem_append_left _ hv) e.symm).elim
    · rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · exact ((one_each hx h₂ h hl hm).2 v (List.mem_append_right _ hv) e.symm).elim

end Tight

end Cleap.Trace.Obs.FieldsEnv.Search
