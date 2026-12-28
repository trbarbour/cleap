import Cleap.Bridge.REP82Pairs
import Cleap.Bridge.REP81Pairs

/-!
# Cleap.Bridge.REP136Swaps: parts that agree and come from no lists (step REP136)

doc/TASK-LEAN-AFTER-1258.md (#1314), "REP136"; doc/REVIEW-LEAN-AFTER-1258.md; doc/DESIGN.md D24, D33, Q22;
doc/reports/REPORT-REP136.md. Step REP82 shows for two lists: if what is left of them without each field agrees, it
comes from two lists, with seven fields or more. The review found that three lists need more. This is its example, for
any number of lists.

* `Parts`: for each field a list of words without it, which agree on what two of them share, each word as often.
  `Glues`: such parts come from words `g`.
* **`less_parts`**: if words `A` have the words `B` among them without every field, taking `B` out leaves parts that
  agree. `less_glues`: words `g` have these parts exactly if `B ++ g` and `A` are the same without every field.
* `Swaps`: a word, and for each pair of a list a second word that has only this pair turned round.
  **`copy_iff`**: without the field `m` such a word is the first one exactly if `m` is in its pair.
* **`swaps_parts`**: if the pairs have every field, the turned words less the first one are parts that agree.
  **`swaps_none`**: and they come from no words at all, whatever their number `|ps| - 1`.
* `cover_present`, `cover_length`: then the first word has every field, and there are at most `2 |ps|` fields.

Nothing here says that such parts are the spare tails of a table.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Swapped

open Cleap.Trace.Obs.FieldsEnv.Extra (without_comm take_out perm_of_count)
open Cleap.Trace.Obs.FieldsEnv.TwoExtra (keep_without)

variable {α : Type} [DecidableEq α]

/-! ## Parts -/

/-- Rearrangements by counting. The core library's instance uses choice. -/
scoped instance (priority := high) byCount (A B : List (List α)) : Decidable (A.Perm B) :=
  decidable_of_iff (∀ x ∈ A ++ B, A.count x = B.count x) ⟨fun h => perm_of_count fun x => by
    by_cases hx : x ∈ A ++ B
    · exact h x hx
    · rw [List.count_eq_zero.mpr fun e => hx (List.mem_append_left _ e),
        List.count_eq_zero.mpr fun e => hx (List.mem_append_right _ e)], fun h x _ => h.count_eq x⟩

/-- **Parts that agree**: words without their field, and any two parts on what they share, each word as often. -/
structure Parts (T : α → List (List α)) (xs : List α) : Prop where
  nodup : ∀ m ∈ xs, ∀ w ∈ T m, w.Nodup
  over : ∀ m ∈ xs, ∀ w ∈ T m, ∀ x ∈ w, x ∈ xs ∧ x ≠ m
  agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ((T i).map (without j)).Perm ((T j).map (without i))

/-- The words `g` have these parts. -/
def Glues (g : List (List α)) (T : α → List (List α)) (xs : List α) : Prop :=
  ∀ m ∈ xs, (g.map (without m)).Perm (T m)

instance (g : List (List α)) (T : α → List (List α)) (xs : List α) : Decidable (Glues g T xs) :=
  inferInstanceAs (Decidable (∀ m ∈ xs, _))

theorem map_without_comm (i j : α) (g : List (List α)) :
    (g.map (without i)).map (without j) = (g.map (without j)).map (without i) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun w _ => without_comm j i w

/-- **Parts that come from words agree.** -/
theorem Glues.parts {g : List (List α)} {T : α → List (List α)} {xs : List α} (h : Glues g T xs)
    (hg : ∀ w ∈ g, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) : Parts T xs where
  nodup m hm w hw := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((h m hm).mem_iff.mpr hw)
    exact (hg v hv).1.sublist List.filter_sublist
  over m hm w hw x hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((h m hm).mem_iff.mpr hw)
    exact ⟨(hg v hv).2 x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  agree i hi j hj _ := ((h i hi).symm.map _).trans (map_without_comm i j g ▸ (h j hj).map _)

/-! ## Taking words out -/

section Less

variable {A B : List (List α)} {T : α → List (List α)} {xs : List α}

/-- **Parts of `A` less those of `B`.** -/
def Less (A B : List (List α)) (T : α → List (List α)) (xs : List α) : Prop :=
  ∀ m ∈ xs, (A.map (without m)).Perm (B.map (without m) ++ T m)

/-- **They agree**, whether or not they come from words. -/
theorem less_parts (h : Less A B T xs) (hA : ∀ w ∈ A, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) : Parts T xs where
  nodup m hm w hw := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((h m hm).mem_iff.mpr (List.mem_append_right _ hw))
    exact (hA v hv).1.sublist List.filter_sublist
  over m hm w hw x hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((h m hm).mem_iff.mpr (List.mem_append_right _ hw))
    exact ⟨(hA v hv).2 x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  agree i hi j hj _ := by
    have a := (h i hi).map (without j)
    have b := (h j hj).map (without i)
    rw [List.map_append] at a b
    rw [map_without_comm i j A] at a
    rw [← map_without_comm i j B] at b
    exact (List.perm_append_left_iff _).mp (a.symm.trans b)

/-- **Words have these parts exactly if they and `B` together are `A` without every field.** -/
theorem less_glues (h : Less A B T xs) {g : List (List α)} :
    Glues g T xs ↔ ∀ m ∈ xs, ((B ++ g).map (without m)).Perm (A.map (without m)) := by
  refine forall_congr' fun m => imp_congr_right fun hm => ?_
  rw [List.map_append]
  exact ⟨fun e => (e.append_left _).trans (h m hm).symm,
    fun e => (List.perm_append_left_iff _).mp (e.trans (h m hm))⟩

end Less

/-! ## One pair turned round -/

/-- The word has both fields of the pair, in the other order. -/
def Turned (p : α × α) (w : List α) : Prop := TwoExtra.keep p.1 p.2 w = [p.2, p.1]

instance (p : α × α) (w : List α) : Decidable (Turned p w) := inferInstanceAs (Decidable (_ = _))

/-- Erasing a third field doesn't change that. -/
theorem turned_without {p : α × α} {m : α} (h₁ : m ≠ p.1) (h₂ : m ≠ p.2) (w : List α) :
    Turned p (without m w) ↔ Turned p w := by unfold Turned; rw [keep_without h₁ h₂]

/-- **A word `w`, and for each pair `p` of `ps` a word `s p` with only this pair turned round.** Any two pairs leave a
field over, so they can be seen together after some deletion. -/
structure Swaps (w : List α) (ps : List (α × α)) (s : α × α → List α) (xs : List α) : Prop where
  nodup : ps.Nodup
  two : ∀ p ∈ ps, p.1 ≠ p.2
  first : ∀ p ∈ ps, ¬ Turned p w
  turned : ∀ p ∈ ps, ∀ q ∈ ps, Turned q (s p) ↔ q = p
  same : ∀ p ∈ ps, ∀ m, m = p.1 ∨ m = p.2 → without m (s p) = without m w
  seen : ∀ p ∈ ps, ∀ q ∈ ps, ∃ m ∈ xs, (m ≠ p.1 ∧ m ≠ p.2) ∧ m ≠ q.1 ∧ m ≠ q.2

/-- The turned words, less the first word: the parts. -/
def left (w : List α) (ps : List (α × α)) (s : α × α → List α) (m : α) : List (List α) :=
  ((ps.map s).map (without m)).erase (without m w)

section

variable {w : List α} {ps : List (α × α)} {s : α × α → List α} {xs : List α}

/-- **Which field makes a turned word the first one**: exactly those of its pair. -/
theorem copy_iff (h : Swaps w ps s xs) {p : α × α} (hp : p ∈ ps) (m : α) :
    without m (s p) = without m w ↔ m = p.1 ∨ m = p.2 := by
  refine ⟨fun e => ?_, h.same p hp m⟩
  by_cases c : m = p.1 ∨ m = p.2
  · exact c
  · have h₁ : m ≠ p.1 := fun e => c (.inl e)
    have h₂ : m ≠ p.2 := fun e => c (.inr e)
    exact (h.first p hp ((turned_without h₁ h₂ w).mp (e ▸ (turned_without h₁ h₂ (s p)).mpr
      ((h.turned p hp p hp).mpr rfl)))).elim

/-- **So the first word can be taken out without every field exactly if the pairs have all fields.** -/
theorem cover_iff (h : Swaps w ps s xs) : (∀ m ∈ xs, without m w ∈ (ps.map s).map (without m)) ↔
    ∀ m ∈ xs, ∃ p ∈ ps, m = p.1 ∨ m = p.2 := by
  refine forall_congr' fun m => imp_congr_right fun _ => ⟨fun e => ?_, fun ⟨p, hp, e⟩ => ?_⟩
  · obtain ⟨v, hv, e⟩ := List.mem_map.mp e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact ⟨p, hp, (copy_iff h hp m).mp e⟩
  · exact List.mem_map.mpr ⟨s p, List.mem_map_of_mem hp, h.same p hp m e⟩

variable (h : Swaps w ps s xs) (hc : ∀ m ∈ xs, ∃ p ∈ ps, m = p.1 ∨ m = p.2)
include h hc

theorem swaps_less : Less (ps.map s) [w] (left w ps s) xs := fun m hm => take_out ((cover_iff h).mpr hc m hm)

/-- **The parts agree.** -/
theorem swaps_parts (hs : ∀ p ∈ ps, (s p).Nodup ∧ ∀ x ∈ s p, x ∈ xs) : Parts (left w ps s) xs :=
  less_parts (swaps_less h hc) fun v hv => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact hs p hp

/-- For each field there is one part less than there are pairs. -/
theorem left_length {m : α} (hm : m ∈ xs) : (left w ps s m).length + 1 = ps.length := by
  have := (swaps_less h hc m hm).length_eq
  rw [List.length_map, List.length_map, List.length_append] at this
  exact (this.trans (Nat.add_comm ..)).symm

omit h hc in
/-- Properties that hold for no element together need an element each. -/
theorem apart_length : ∀ {qs : List (α × α)} {g : List (List α)}, qs.Nodup → (∀ q ∈ qs, ∃ v ∈ g, Turned q v) →
    (∀ v ∈ g, ∀ p ∈ qs, ∀ q ∈ qs, Turned p v → Turned q v → p = q) → qs.length ≤ g.length
  | [], _, _, _, _ => Nat.zero_le _
  | q :: qs, g, hn, he, ha => by
    obtain ⟨hq, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨v, hv, hqv⟩ := he q List.mem_cons_self
    have p := take_out hv
    rw [p.length_eq]
    refine Nat.succ_le_succ (apart_length hn (fun q' hq' => ?_) fun v' hv' p hp q hq =>
      ha v' (List.mem_of_mem_erase hv') p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
    obtain ⟨v', hv', ht⟩ := he q' (List.mem_cons_of_mem _ hq')
    rcases List.mem_cons.mp (p.mem_iff.mp hv') with e | hv'
    · exact absurd (ha v hv q List.mem_cons_self q' (List.mem_cons_of_mem _ hq') hqv (e ▸ ht) ▸ hq') hq
    · exact ⟨v', hv', ht⟩

/-- **They come from no words.** Each pair is turned in one of the words, and no word can have two turned pairs, since
they are seen together. So there are as many words as pairs, one too many. Fields that a word doesn't have play no part:
`Turned` says that both are there. -/
theorem swaps_none (hx : xs ≠ []) (g : List (List α)) : ¬ Glues g (left w ps s) xs := fun hg => by
  have both := (less_glues (swaps_less h hc)).mp hg
  have back : ∀ m ∈ xs, ∀ v ∈ g, ∃ p ∈ ps, without m v = without m (s p) := fun m hm v hv => by
    obtain ⟨u, hu, e⟩ := List.mem_map.mp ((both m hm).mem_iff.mp
      (List.mem_map_of_mem (List.mem_append_right [w] hv)))
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact ⟨p, hp, e.symm⟩
  have some_word : ∀ q ∈ ps, ∃ v ∈ g, Turned q v := fun q hq => by
    obtain ⟨m, hm, ⟨h₁, h₂⟩, _⟩ := h.seen q hq q hq
    have t := (turned_without h₁ h₂ (s q)).mpr ((h.turned q hq q hq).mpr rfl)
    obtain ⟨u, hu, e⟩ := List.mem_map.mp ((both m hm).mem_iff.mpr (List.mem_map_of_mem (List.mem_map_of_mem hq)))
    have t : Turned q u := (turned_without h₁ h₂ u).mp (e ▸ t)
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (h.first q hq t).elim
    · exact ⟨u, hu, t⟩
  have one : ∀ v ∈ g, ∀ p ∈ ps, ∀ q ∈ ps, Turned p v → Turned q v → p = q := fun v hv p hp q hq tp tq => by
    obtain ⟨m, hm, ⟨h₁, h₂⟩, h₃, h₄⟩ := h.seen p hp q hq
    obtain ⟨r, hr, e⟩ := back m hm v hv
    have a := (h.turned r hr p hp).mp ((turned_without h₁ h₂ _).mp (e ▸ (turned_without h₁ h₂ v).mpr tp))
    have b := (h.turned r hr q hq).mp ((turned_without h₃ h₄ _).mp (e ▸ (turned_without h₃ h₄ v).mpr tq))
    exact a.trans b.symm
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil xs hx
  have l := (hg m hm).length_eq
  rw [List.length_map] at l
  have := apart_length h.nodup some_word one
  have := left_length h hc hm
  omega

/-- **Where presence enters**: the pairs can have every field only if the first word does. -/
theorem cover_present : ∀ m ∈ xs, m ∈ w := fun m hm => by
  obtain ⟨p, hp, e⟩ := hc m hm
  have t : TwoExtra.keep p.1 p.2 (s p) = [p.2, p.1] := (h.turned p hp p hp).mpr rfl
  have there : ∀ x, x = p.1 ∨ x = p.2 → x ∈ s p := fun x hx => (List.mem_filter.mp (show x ∈ TwoExtra.keep p.1 p.2
    (s p) by
      rw [t]; rcases hx with rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self)).1
  -- Erase the other field of the pair: `m` stays, and the turned word is the first one.
  rcases e with e | e
  · have a := mem_without.mpr ⟨there m (.inl e), fun x => h.two p hp (e.symm.trans x)⟩
    rw [h.same p hp p.2 (.inr rfl)] at a
    exact (mem_without.mp a).1
  · have a := mem_without.mpr ⟨there m (.inr e), fun x => h.two p hp (x.symm.trans e)⟩
    rw [h.same p hp p.1 (.inl rfl)] at a
    exact (mem_without.mp a).1

omit h in
/-- **Too many fields for the pairs**: three pairs have six fields at most, and four have eight. -/
theorem cover_length (hn : xs.Nodup) : xs.length ≤ 2 * ps.length := by
  have go : ∀ {l l' : List α}, l.Nodup → (∀ x ∈ l, x ∈ l') → l.length ≤ l'.length := by
    intro l
    induction l with
    | nil => exact fun _ _ => Nat.zero_le _
    | cons x l ih =>
      intro l' hn hs
      obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
      have p := take_out (hs x List.mem_cons_self)
      rw [p.length_eq]
      exact Nat.succ_le_succ (ih hn fun y hy => (List.mem_cons.mp (p.mem_iff.mp
        (hs y (List.mem_cons_of_mem _ hy)))).resolve_left fun e => hx (e ▸ hy))
  have two : ∀ qs : List (α × α), (qs.flatMap fun p => [p.1, p.2]).length = 2 * qs.length := by
    intro qs
    induction qs with
    | nil => rfl
    | cons q qs ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
  rw [← two]
  refine go hn fun x hx => ?_
  obtain ⟨p, hp, e⟩ := hc x hx
  refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
  rcases e with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

end

end Cleap.Trace.Obs.FieldsEnv.Swapped
