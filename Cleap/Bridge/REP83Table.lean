import Cleap.Bridge.REP53Quick

/-!
# Cleap.Bridge.REP83Table: tables with more tails than the least number, and what is left over (step REP83)

doc/TASK-LEAN-AFTER-928.md; doc/DESIGN.md D24, D33, Q22. A table of tails has to give each list over the other fields,
whichever field `m` is erased (step REP46). With more tails than the least number some lists come out more than once.
What is over can be another set of lists for each `m`.

* `times`: how often a list is there. **`Table ws es xs`**: without `m`, the tails `ws` give each list once, and then
  those of `es m`. `tally`, `tally_iff`: a check that sorts the tails by their first member, then by the second.
* `Table.passes`: it is a table that meets the condition of step REP46.
* **`Fits`**: a tail that is in the surplus of every field, once this field is erased.
* **`Table.dup_fits`, `Table.spare_fits`**: a tail that is there twice, or that can be left out, fits.
  **`Table.all_needed`**: so if none fits, the tails differ, and a part of the table meets the condition only if it is
  the whole table.
* `two_fit`: if the surplus comes from two tails, each of them fits.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Left

variable {α : Type} [DecidableEq α]

/-! ## How often a list is there -/

/-- How often `u` is in the list. -/
def times (u : List α) (l : List (List α)) : Nat := (l.filter fun v => decide (v = u)).length

theorem times_nil (u : List α) : times u [] = 0 := rfl

theorem times_cons (u v : List α) (l : List (List α)) : times u (v :: l) = if v = u then times u l + 1 else times u l := by
  unfold times
  by_cases h : v = u
  · rw [ite_eq_left h, List.filter_cons, decide_eq_true h]; rfl
  · rw [ite_eq_right h, List.filter_cons, decide_eq_false h]; rfl

theorem times_pos {u : List α} : ∀ {l : List (List α)}, 0 < times u l ↔ u ∈ l
  | [] => ⟨fun h => absurd h (Nat.lt_irrefl 0), nofun⟩
  | v :: l => by
    rw [times_cons, List.mem_cons]
    by_cases h : v = u
    · rw [ite_eq_left h]; exact ⟨fun _ => .inl h.symm, fun _ => Nat.succ_pos _⟩
    · rw [ite_eq_right h, times_pos]; exact ⟨.inr, fun e => e.resolve_left fun e => h e.symm⟩

/-- Two members at different places with the same image make the image come twice. -/
theorem times_two {f : List α → List α} {a b : List α} {p q : List (List α)} (hb : b ∈ q) (e : f a = f b) :
    2 ≤ times (f a) ((p ++ a :: q).map f) := by
  induction p with
  | nil =>
    show 2 ≤ times (f a) (f a :: q.map f)
    rw [times_cons, ite_eq_left rfl]
    exact Nat.succ_le_succ (times_pos.mpr (e ▸ List.mem_map_of_mem hb))
  | cons c p ih =>
    show 2 ≤ times (f a) (f c :: (p ++ a :: q).map f)
    rw [times_cons]
    split
    · exact Nat.le_succ_of_le ih
    · exact ih

theorem times_under (x : α) (u : List α) : ∀ l : List (List α), times u (under x l) = times (x :: u) l
  | [] => rfl
  | [] :: l => by
    rw [times_cons, ite_eq_right nofun]
    exact times_under x u l
  | (y :: v) :: l => by
    show times u (if y = x then v :: under x l else under x l) = _
    rw [times_cons]
    by_cases h : y = x
    · rw [ite_eq_left h, times_cons, times_under x u l]
      by_cases e : v = u
      · rw [ite_eq_left e, ite_eq_left (by rw [h, e])]
      · rw [ite_eq_right e, ite_eq_right fun e' => e (List.cons.inj e').2]
    · rw [ite_eq_right h, times_under x u l, ite_eq_right fun e' => h (List.cons.inj e').1]

/-- Whether each list without repetitions over `xs`, of at most this length, is once more in `l` than in `e`. -/
def tally : Nat → List (List α) → List (List α) → List α → Bool
  | 0, l, e, _ => decide (times [] l = times [] e + 1)
  | n + 1, l, e, xs => decide (times [] l = times [] e + 1) &&
    xs.all fun x => tally n (under x l) (under x e) (without x xs)

theorem tally_iff : ∀ {n : Nat} {l e : List (List α)} {xs : List α},
    tally n l e xs = true ↔ ∀ u ∈ seqs xs n, times u l = times u e + 1
  | 0, l, e, xs => decide_eq_true_iff.trans
    ⟨fun h u hu => List.mem_singleton.mp hu ▸ h, fun h => h _ List.mem_cons_self⟩
  | n + 1, l, e, xs => by
    unfold tally
    rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
    constructor
    · rintro ⟨h₀, h⟩ u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h₀
      obtain ⟨x, hx, hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      rw [← times_under, ← times_under]
      exact tally_iff.mp (h x hx) v (seqs_without x n xs ▸ hv)
    · refine fun h => ⟨h _ List.mem_cons_self, fun x hx => tally_iff.mpr fun v hv => ?_⟩
      rw [times_under, times_under]
      exact h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x, hx, List.mem_map.mpr ⟨v, (seqs_without x n xs).symm ▸ hv, rfl⟩⟩))

/-! ## Tables with a surplus -/

/-- **The table `ws` with the surplus `es`.** Without `m`, each list over the other fields comes once, and once more for
each time that it is in `es m`. -/
structure Table (ws : List (List α)) (es : α → List (List α)) (xs : List α) : Prop where
  empty : [] ∈ ws
  nodup : ∀ w ∈ ws, w.Nodup
  over : ∀ w ∈ ws, ∀ x ∈ w, x ∈ xs
  quota : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) →
    times u (ws.map (without m)) = times u (es m) + 1

/-- The check. -/
def table (ws : List (List α)) (es : α → List (List α)) (xs : List α) : Bool :=
  bare ws && ws.all (fun w => decide (w.Nodup ∧ ∀ x ∈ w, x ∈ xs)) &&
    xs.all fun m => tally xs.length (ws.map (without m)) (es m) (without m xs)

theorem table_iff {ws : List (List α)} {es : α → List (List α)} {xs : List α} : table ws es xs = true ↔ Table ws es xs := by
  unfold table
  rw [Bool.and_eq_true, Bool.and_eq_true, bare_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩
    refine ⟨h₀, fun w hw => (of_decide_eq_true (h₁ w hw)).1, fun w hw => (of_decide_eq_true (h₁ w hw)).2, ?_⟩
    exact fun m hm u hu hs => tally_iff.mp (h₂ m hm) u (mem_seqs_of hu (fun x hx => mem_without.mpr (hs x hx))
      (length_le_of_nodup hu fun x hx => (hs x hx).1))
  · refine fun h => ⟨⟨h.empty, fun w hw => decide_eq_true ⟨h.nodup w hw, h.over w hw⟩⟩, fun m hm => ?_⟩
    exact tally_iff.mpr fun u hu => h.quota m hm u (nodup_of_mem_seqs hu) fun x hx => mem_without.mp (of_mem_seqs hu x hx)

/-- The tail `w` is in the surplus of every field, once this field is erased. -/
def Fits (w : List α) (es : α → List (List α)) (xs : List α) : Prop := ∀ m ∈ xs, without m w ∈ es m

/-- If the surplus comes from two tails, both of them fit. -/
theorem two_fit {es : α → List (List α)} {xs p q : List α} (h : ∀ m ∈ xs, (es m).Perm [without m p, without m q]) :
    Fits p es xs ∧ Fits q es xs :=
  ⟨fun m hm => (h m hm).mem_iff.mpr List.mem_cons_self,
    fun m hm => (h m hm).mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)⟩

section
variable {ws ws' : List (List α)} {es : α → List (List α)} {xs : List α} (h : Table ws es xs)
include h

theorem Table.at {m : α} (hm : m ∈ xs) {w : List α} (hw : w ∈ ws) :
    times (without m w) (ws.map (without m)) = times (without m w) (es m) + 1 :=
  h.quota m hm _ ((h.nodup w hw).sublist List.filter_sublist) fun x hx =>
    ⟨h.over w hw x (mem_without.mp hx).1, (mem_without.mp hx).2⟩

/-- **It meets the condition of step REP46**, if there are two fields or more. -/
theorem Table.passes {ts : List (List α)} (hx : xs.Nodup) (h₂ : 2 ≤ xs.length) (ht : ∀ t ∈ ts, t ∈ seqs xs xs.length) :
    Passes ws ts xs := by
  have onto : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → ∃ w ∈ ws, without m w = u :=
    fun m hm u hu hs => List.mem_map.mp (times_pos.mp (h.quota m hm u hu hs ▸ Nat.succ_pos _))
  refine ⟨h.empty, fun m hm t hts => ⟨?_, fun _ => ?_⟩⟩
  · have hs := of_mem_seqs (ht t hts)
    exact onto m hm _ ((nodup_of_mem_seqs (ht t hts)).sublist List.filter_sublist) fun x hx =>
      ⟨hs x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  · have : ∃ k ∈ xs, m ≠ k := by
      match xs, h₂, hx with
      | a :: b :: _, _, hx =>
        by_cases e : m = a
        · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, fun e' =>
            (List.nodup_cons.mp hx).1 (e.symm.trans e' ▸ List.mem_cons_self)⟩
        · exact ⟨a, List.mem_cons_self, e⟩
    obtain ⟨k, hk, ne⟩ := this
    obtain ⟨w, hw, e⟩ := onto k hk [m] (List.nodup_cons.mpr ⟨nofun, .nil⟩) fun x hx => List.mem_singleton.mp hx ▸ ⟨hm, ne⟩
    exact ⟨w, hw, (mem_without.mp (e ▸ List.mem_cons_self : m ∈ without k w)).1⟩

/-- Two tails at different places that are the same without `m`: this list is in the surplus of `m`. -/
theorem Table.pair_over {m : α} (hm : m ∈ xs) {a b : List α} {p q : List (List α)} (e : ws = p ++ a :: q) (hb : b ∈ q)
    (s : without m a = without m b) : without m a ∈ es m := by
  have t := h.at hm (e ▸ List.mem_append_right _ List.mem_cons_self : a ∈ ws)
  have two : 2 ≤ times (without m a) (ws.map (without m)) := e ▸ times_two hb s
  rw [t] at two
  exact times_pos.mp (Nat.le_of_succ_le_succ two)

/-- **A tail that is there twice fits.** -/
theorem Table.dup_fits {a : List α} {p q : List (List α)} (e : ws = p ++ a :: q) (ha : a ∈ q) : Fits a es xs :=
  fun _ hm => h.pair_over hm e ha rfl

/-- **A tail that can be left out fits.** -/
theorem Table.spare_fits (hx : xs.Nodup) (hs : ∀ w ∈ ws', w ∈ ws) (p : Passes ws' (wanted xs) xs) {v : List α} (hv : v ∈ ws)
    (hn : v ∉ ws') : Fits v es xs := by
  intro m hm
  obtain ⟨w, hw, e⟩ : ∃ w ∈ ws', without m w = without m v :=
    List.mem_map.mp (p.onto hx hm _ (mem_seqs_of ((h.nodup v hv).sublist List.filter_sublist)
      (fun x hx => mem_without.mpr ⟨h.over v hv x (mem_without.mp hx).1, (mem_without.mp hx).2⟩)
      (Nat.le_trans List.filter_sublist.length_le (length_le_of_nodup (h.nodup v hv) (h.over v hv)))))
  have ne : w ≠ v := fun e => hn (e ▸ hw)
  obtain ⟨a, b, f⟩ := List.append_of_mem hv
  rcases List.mem_append.mp (f ▸ hs w hw) with hw' | hw'
  · obtain ⟨c, d, g⟩ := List.append_of_mem hw'
    have := h.pair_over hm (a := w) (b := v) (p := c) (q := d ++ v :: b) (by rw [f, g, List.append_assoc]; rfl)
      (List.mem_append_right _ List.mem_cons_self) e
    exact e ▸ this
  · exact h.pair_over hm f ((List.mem_cons.mp hw').resolve_left ne) e.symm

/-- **If no tail fits**, all are needed: they differ, and only the whole table meets the condition. -/
theorem Table.all_needed (hx : xs.Nodup) (no : ∀ w, ¬ Fits w es xs) :
    ws.Nodup ∧ ∀ ws' : List (List α), (∀ w ∈ ws', w ∈ ws) → Passes ws' (wanted xs) xs → ∀ w ∈ ws, w ∈ ws' := by
  constructor
  · have : ∀ p q, ws = p ++ q → q.Nodup := fun p q => by
      induction q generalizing p with
      | nil => exact fun _ => .nil
      | cons w q ih =>
        intro e
        exact List.nodup_cons.mpr ⟨fun hw => no w (h.dup_fits e hw), ih (p ++ [w]) (by rw [e, List.append_assoc]; rfl)⟩
    exact this [] ws rfl
  · intro ws' hs p w hw
    by_cases k : w ∈ ws'
    · exact k
    · exact absurd (h.spare_fits hx hs p hw k) (no w)

end

end Cleap.Trace.Obs.FieldsEnv.Left
