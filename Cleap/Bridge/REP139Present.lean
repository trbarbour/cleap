import Cleap.Bridge.REP72Family
import Cleap.Bridge.REP81Pairs
import Cleap.Bridge.REP82Pairs

/-!
# Cleap.Bridge.REP139Present: with four classes of questions, all fields but one are in every spare word (step REP139)

doc/TASK-LEAN-AFTER-1258.md; doc/REVIEW-LEAN-AFTER-1258.md, "Why three spare words are different". A family `P` has some words
for each field `m`, over the other fields. They are to be a table's spare lists (step REP81), but here they are any words.

* The definitions of questions, odd words and classes are step REP137's, word for word. Its module isn't imported, as the
  brief asks. So its results are premises here: `Sorted` has them.
* **`Sorted.one_varies`**: with four classes or more, at most one field is in some words and not in others.
  **`Sorted.present`**: each other field is in all words where it can be.
* **`Over.tight`**: a field that is in all spare lists of some tails gives a tight face. This has nothing to do with classes.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Present

open Extra (spare spare_perm compatible mem_targets targets_nodup targets_swap perm_of_count without_comm)
open Bij (nodup_of_nodup_map nodup_map_inj)

variable {α : Type} [DecidableEq α]

/-! ## The definitions of step REP137 -/

/-- What a word says to a question: whether it has the field, for `(x, x)`, or has `x` before `y`, for `(x, y)`. If one of the
two isn't there, the answer is no. -/
def says (q : α × α) (w : List α) : Bool := if q.1 = q.2 then decide (q.1 ∈ w) else decide (TwoExtra.keep q.1 q.2 w = [q.1, q.2])

/-- The question isn't about the field `m`. -/
def Sees (m : α) (q : α × α) : Prop := m ≠ q.1 ∧ m ≠ q.2

/-- What two or more of three words say. -/
def most (ws : List (List α)) (q : α × α) : Bool := decide (2 ≤ ws.countP (says q))

/-- Whether a word says something else. -/
def odd (ws : List (List α)) (q : α × α) (w : List α) : Bool := says q w != most ws q

/-- One of the words is odd for both questions. -/
def Meets (ws : List (List α)) (q r : α × α) : Prop := ∃ w ∈ ws, odd ws q w = true ∧ odd ws r w = true

/-- **Two questions have the same odd word**, where both can be asked. -/
def Linked (P : α → List (List α)) (xs : List α) (q r : α × α) : Prop := ∃ m ∈ xs, Sees m q ∧ Sees m r ∧ Meets (P m) q r

/-- **The answers to a question differ.** -/
def Varies (P : α → List (List α)) (xs : List α) (q : α × α) : Prop := Linked P xs q q

/-- **Four classes**: four questions that vary, no two with the same odd word. -/
structure Four (P : α → List (List α)) (xs : List α) (q₁ q₂ q₃ q₄ : α × α) : Prop where
  varies : ∀ q ∈ [q₁, q₂, q₃, q₄], Varies P xs q
  apart : [q₁, q₂, q₃, q₄].Pairwise fun q r => ¬ Linked P xs q r

/-! ## The premises -/

instance (m : α) (q : α × α) : Decidable (Sees m q) := inferInstanceAs (Decidable (_ ∧ _))
instance (ws : List (List α)) (q r : α × α) : Decidable (Meets ws q r) := inferInstanceAs (Decidable (∃ w ∈ ws, _))
instance (P : α → List (List α)) (xs : List α) (q : α × α) : Decidable (Varies P xs q) :=
  inferInstanceAs (Decidable (∃ m ∈ xs, _))
instance (P : α → List (List α)) (xs : List α) (q r : α × α) : Decidable (Linked P xs q r) :=
  inferInstanceAs (Decidable (∃ m ∈ xs, _))

variable {P : α → List (List α)} {xs : List α}

/-- **What step REP137 is to prove for triples that agree.** Questions with the same odd word are a class, and four questions
from different classes use all fields. The number of words doesn't matter here. -/
structure Sorted (P : α → List (List α)) (xs : List α) : Prop where
  trans : ∀ {p q r}, Varies P xs p → Varies P xs q → Varies P xs r → Linked P xs p q → Linked P xs q r → Linked P xs p r
  cover : ∀ q₁ q₂ q₃ q₄, Four P xs q₁ q₂ q₃ q₄ → ∀ x ∈ xs, ∃ q ∈ [q₁, q₂, q₃, q₄], x = q.1 ∨ x = q.2

/-- The words fit together in pairs, as the spare lists of a table do (`compatible`). -/
def Fit (P : α → List (List α)) (xs : List α) : Prop :=
  ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ((P i).map (without j)).Perm ((P j).map (without i))

theorem Linked.symm {q r : α × α} : Linked P xs q r → Linked P xs r q
  | ⟨m, hm, h, h', w, hw, o, o'⟩ => ⟨m, hm, h', h, w, hw, o', o⟩

/-- A word says yes only to fields that it has. -/
theorem has_of_says {q : α × α} {w : List α} {x : α} (h : says q w = true) (hx : x = q.1 ∨ x = q.2) : x ∈ w := by
  unfold says at h
  by_cases e : q.1 = q.2
  · rw [ite_eq_left e] at h
    have := of_decide_eq_true h
    exact hx.elim (· ▸ this) (·.trans e.symm ▸ this)
  · rw [ite_eq_right e] at h
    have e := of_decide_eq_true h
    exact (List.mem_filter.mp (e ▸ hx.elim (· ▸ List.mem_cons_self) (· ▸ List.mem_cons_of_mem _ List.mem_cons_self) :
      x ∈ TwoExtra.keep q.1 q.2 w)).1

theorem says_has (x : α) (w : List α) : says (x, x) w = decide (x ∈ w) := ite_eq_left rfl

/-- If the answers to a question differ, some word says yes. -/
theorem Varies.yes {q : α × α} (h : Varies P xs q) : ∃ m ∈ xs, Sees m q ∧ ∃ w ∈ P m, says q w = true := by
  obtain ⟨m, hm, s, _, w, hw, o, _⟩ := h
  refine ⟨m, hm, s, ?_⟩
  cases c : says q w with
  | true => exact ⟨w, hw, c⟩
  | false =>
    -- Then most words say yes.
    have : most (P m) q = true := by
      unfold odd at o
      rw [c] at o
      cases e : most (P m) q with
      | true => rfl
      | false => rw [e] at o; cases o
    exact List.countP_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two (of_decide_eq_true this))

/-- If two words of one field differ in having `x`, one of them is odd. -/
theorem varies_has {m x : α} (hm : m ∈ xs) (ne : m ≠ x) {u v : List α} (hu : u ∈ P m) (hv : v ∈ P m) (h : x ∉ u) (h' : x ∈ v) :
    Varies P xs (x, x) := by
  have pick {w : List α} (hw : w ∈ P m) (o : odd (P m) (x, x) w = true) : Varies P xs (x, x) :=
    ⟨m, hm, ⟨ne, ne⟩, ⟨ne, ne⟩, w, hw, o, o⟩
  cases c : most (P m) (x, x) with
  | true => exact pick hu (by unfold odd; rw [c, says_has, decide_eq_false h]; rfl)
  | false => exact pick hv (by unfold odd; rw [c, says_has, decide_eq_true h']; rfl)

/-! ## One field at most -/

/-- The fields of a question, and of some questions. -/
def names (qs : List (α × α)) : List α := qs.flatMap fun q => [q.1, q.2]

omit [DecidableEq α] in
theorem names_length : ∀ qs : List (α × α), (names qs).length = 2 * qs.length
  | [] => rfl
  | q :: qs => by
    have := names_length qs
    unfold names at this ⊢
    rw [List.flatMap_cons, List.length_append, this, List.length_cons, List.length_cons, List.length_cons, List.length_nil]
    omega

omit [DecidableEq α] in
theorem mem_names {qs : List (α × α)} {x : α} : x ∈ names qs ↔ ∃ q ∈ qs, x = q.1 ∨ x = q.2 := by
  refine List.mem_flatMap.trans (exists_congr fun q => and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩)
  · exact (List.mem_cons.mp h).imp id List.mem_singleton.mp
  · exact h.elim (· ▸ List.mem_cons_self) (· ▸ List.mem_cons_of_mem _ List.mem_cons_self)

variable {q₁ q₂ q₃ q₄ : α × α} {x y : α}

/-- Each field is in one of four questions from different classes. -/
theorem Sorted.all (C : Sorted P xs) {qs : List (α × α)} (hl : qs.length = 4) (hv : ∀ q ∈ qs, Varies P xs q)
    (hd : qs.Pairwise fun q r => ¬ Linked P xs q r) (hx : x ∈ xs) : x ∈ names qs :=
  match qs, hl with
  | [_, _, _, _], _ => mem_names.mpr (C.cover _ _ _ _ ⟨hv, hd⟩ x hx)

/-- All but one of the questions at most are in other classes than `q`. -/
theorem Sorted.others (C : Sorted P xs) {q : α × α} (hq : Varies P xs q) : ∀ {qs : List (α × α)},
    (∀ p ∈ qs, Varies P xs p) → (qs.Pairwise fun q r => ¬ Linked P xs q r) →
    ∃ rs : List (α × α), rs.Sublist qs ∧ qs.length ≤ rs.length + 1 ∧ ∀ p ∈ rs, ¬ Linked P xs q p
  | [], _, _ => ⟨[], .slnil, Nat.zero_le _, nofun⟩
  | p :: qs, hv, hd => by
    obtain ⟨h, hd⟩ := List.pairwise_cons.mp hd
    have hp := hv p List.mem_cons_self
    have hv := fun r hr => hv r (List.mem_cons_of_mem _ hr)
    by_cases c : Linked P xs q p
    · exact ⟨qs, List.sublist_cons_self .., Nat.le_refl _, fun r hr hqr => h r hr (C.trans hp hq (hv r hr) c.symm hqr)⟩
    · obtain ⟨rs, hs, hl, hn⟩ := C.others hq hv hd
      exact ⟨p :: rs, hs.cons_cons p, Nat.succ_le_succ hl, List.forall_mem_cons.mpr ⟨c, hn⟩⟩

/-- **At most one field is in some words and not in others**, if there are four classes or more. -/
theorem Sorted.one_varies (C : Sorted P xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) (F : Four P xs q₁ q₂ q₃ q₄)
    (hx : Varies P xs (x, x)) (hy : Varies P xs (y, y)) : x = y := Decidable.byContradiction fun ne => by
  -- Six names are too few.
  have few {ns : List α} (h : ∀ z ∈ xs, z ∈ ns) (hl : ns.length ≤ 6) : False := by
    have := length_le_of_nodup hn h
    omega
  have one {z t : α} {rs : List (α × α)} (h : z ∈ names ((t, t) :: rs)) : z = t ∨ z ∈ names rs := by
    obtain ⟨q, hq, e⟩ := mem_names.mp h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl (e.elim id id)
    · exact .inr (mem_names.mpr ⟨q, hq, e⟩)
  obtain ⟨rs, hs, hl, no⟩ := C.others hx F.varies F.apart
  have hl : 3 ≤ rs.length := Nat.le_of_succ_le_succ hl
  have hvr := fun q hq => F.varies q (hs.subset hq)
  have hdr := F.apart.sublist hs
  by_cases c : Linked P xs (x, x) (y, y)
  · -- One class: three others have all fields but `x`, and all but `y`.
    have t := List.take_sublist 3 rs
    have l₃ : (rs.take 3).length = 3 := by rw [List.length_take]; omega
    have all {z u : α} (hz : Varies P xs (z, z)) (no : ∀ p ∈ rs.take 3, ¬ Linked P xs (z, z) p) (hu : u ∈ xs) :
        u = z ∨ u ∈ names (rs.take 3) := one (C.all (congrArg (· + 1) l₃)
      (List.forall_mem_cons.mpr ⟨hz, fun q hq => hvr q (t.subset hq)⟩) (List.pairwise_cons.mpr ⟨no, hdr.sublist t⟩) hu)
    refine few (ns := names (rs.take 3)) (fun z hz => ?_) (by rw [names_length, l₃]; decide)
    rcases all hx (fun p hp => no p (t.subset hp)) hz with e | h
    · exact (all hy (fun p hp a => no p (t.subset hp) (C.trans hx hy (hvr p (t.subset hp)) c a)) hz).resolve_left
        fun e' => ne (e.symm.trans e')
    · exact h
  · -- Two classes: with two others these are six fields at most.
    obtain ⟨ts, hs', hl', no'⟩ := C.others hy hvr hdr
    have t := List.take_sublist 2 ts
    have l₂ : (ts.take 2).length = 2 := by rw [List.length_take]; omega
    refine few (ns := x :: y :: names (ts.take 2)) (fun z hz => ?_)
      (by rw [List.length_cons, List.length_cons, names_length, l₂]; decide)
    rcases one (C.all (qs := (x, x) :: (y, y) :: ts.take 2) (congrArg (· + 2) l₂)
      (List.forall_mem_cons.mpr ⟨hx, List.forall_mem_cons.mpr ⟨hy, fun q hq => hvr q (hs'.subset (t.subset hq))⟩⟩)
      (List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨c, fun p hp => no p (hs'.subset (t.subset hp))⟩,
        List.pairwise_cons.mpr ⟨fun p hp => no' p (t.subset hp), (hdr.sublist hs').sublist t⟩⟩) hz) with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (one h))

/-- **No field is absent everywhere**: some word has it. -/
theorem Sorted.somewhere (C : Sorted P xs) (F : Four P xs q₁ q₂ q₃ q₄) (hx : x ∈ xs) : ∃ m ∈ xs, m ≠ x ∧ ∃ w ∈ P m, x ∈ w := by
  obtain ⟨q, hq, e⟩ := C.cover _ _ _ _ F x hx
  obtain ⟨m, hm, s, w, hw, h⟩ := (F.varies q hq).yes
  exact ⟨m, hm, e.elim (· ▸ s.1) (· ▸ s.2), w, hw, has_of_says h e⟩

/-- **A field whose presence doesn't vary is in all words**, for each other field. -/
theorem Sorted.present (C : Sorted P xs) (A : Fit P xs) (F : Four P xs q₁ q₂ q₃ q₄) (hx : x ∈ xs) (no : ¬ Varies P xs (x, x)) :
    ∀ m ∈ xs, m ≠ x → ∀ w ∈ P m, x ∈ w := fun m hm ne w hw => by
  obtain ⟨i, hi, _, v, hv, hxv⟩ := C.somewhere F hx
  -- The words of one field agree.
  have same {v : List α} (hv : v ∈ P m) (h : x ∈ v) : x ∈ w :=
    Decidable.byContradiction fun h' => no (varies_has hm ne hw hv h' h)
  by_cases e : i = m
  · exact same (e ▸ hv) hxv
  · -- Without `m` the word `v` is one of those for `m` without `i`.
    obtain ⟨u, hu, e⟩ := List.mem_map.mp ((A i hi m hm e).mem_iff.mp (List.mem_map_of_mem hv))
    exact same hu (mem_without.mp (e ▸ mem_without.mpr ⟨hxv, ne.symm⟩ : x ∈ without i u)).1

/-! ## Tight faces -/

variable {ws : List (List α)}

/-- **Tails with the words `P` too many**: without `m` they are the lists over the other fields, each once, and `P m`. The
tails may be any lists, but the empty one is there. -/
structure Over (ws : List (List α)) (xs : List α) (P : α → List (List α)) : Prop where
  empty : [] ∈ ws
  all : ∀ m ∈ xs, (ws.map (without m)).Perm (Extra.targets xs m ++ P m)

/-- The spare lists of step REP81. -/
theorem over_spare (hn : xs.Nodup) (h : Passes ws (wanted xs) xs) : Over ws xs (spare ws xs) :=
  ⟨h.1, fun _ => spare_perm hn h⟩

theorem fit_spare (hn : xs.Nodup) (h : Passes ws (wanted xs) xs) : Fit (spare ws xs) xs :=
  fun _ hi _ hj ne => compatible hn h hi hj ne.symm

/-- `P` may be listed in any order, so it fits together as the spare lists do. -/
theorem Over.fit (O : Over ws xs P) (hn : xs.Nodup) : Fit P xs := fun i hi j hj ne => perm_of_count fun v => by
  have both : (ws.map (without i)).map (without j) = (ws.map (without j)).map (without i) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ => without_comm j i w
  have ne := Ne.symm ne
  have e := congrArg (List.count v) both
  rw [((O.all i hi).map (without j)).count_eq, ((O.all j hj).map (without i)).count_eq,
    List.map_append, List.map_append, List.count_append, List.count_append, targets_swap hn hi hj ne v] at e
  exact Nat.add_left_cancel e

/-- Pithout `m`, the tails that lack `x` are the required lists that lack `x`, if all words of `P m` have `x`. -/
theorem Over.face (O : Over ws xs P) {x m : α} (hm : m ∈ without x xs) (h : ∀ w ∈ P m, x ∈ w) :
    ((keep (without x xs) ws).map (without m)).Perm (keep (without x xs) (Extra.targets xs m)) := by
  have e : (keep (without x xs) ws).map (without m) = keep (without x xs) (ws.map (without m)) := by
    unfold keep
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun w _ => Bool.eq_iff_iff.mpr ?_)
    show _ ↔ (without m w).all _ = true
    rw [List.all_eq_true, List.all_eq_true]
    refine ⟨fun a y hy => a y (mem_without.mp hy).1, fun a y hy => ?_⟩
    by_cases c : y = m
    · exact decide_eq_true (c ▸ hm)
    · exact a y (mem_without.mpr ⟨hy, c⟩)
  have none : keep (without x xs) (P m) = [] := by
    cases c : keep (without x xs) (P m) with
    | nil => rfl
    | cons w l =>
      obtain ⟨hw, a⟩ := mem_keep.mp (c ▸ List.mem_cons_self : w ∈ keep (without x xs) (P m))
      exact ((mem_without.mp (a x (h w hw))).2 rfl).elim
  rw [e]
  refine ((O.all m (mem_without.mp hm).1).filter _).trans (.of_eq ?_)
  rw [List.filter_append]
  exact (congrArg _ none).trans (List.append_nil _)

/-- **A field that is in all spare lists gives a tight face**: the tails without it are a tight table for the other fields. -/
theorem Over.tight (O : Over ws xs P) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) {x : α} (hx : x ∈ xs)
    (h : ∀ m ∈ xs, m ≠ x → ∀ w ∈ P m, x ∈ w) : Tight (keep (without x xs) ws) (without x xs) := by
  have hy : (without x xs).Nodup := hn.sublist List.filter_sublist
  have len := without_length hn hx
  obtain ⟨a, b, ha, hb, ab⟩ := two_of hy (by omega)
  have face {m : α} (hm : m ∈ without x xs) := O.face hm fun w => h m (mem_without.mp hm).1 (mem_without.mp hm).2 w
  have nd {m : α} (hm : m ∈ without x xs) : ((keep (without x xs) ws).map (without m)).Nodup :=
    (face hm).nodup_iff.mpr ((targets_nodup hn m).sublist List.filter_sublist)
  refine ⟨mem_keep.mpr ⟨O.empty, nofun⟩, nodup_of_nodup_map (nd ha), fun w hw => ?_, fun w hw => (mem_keep.mp hw).2,
    fun m hm u hu hs => ?_, fun m hm w hw v hv e => nodup_map_inj (nd hm) w hw v hv e⟩
  · -- A field that comes twice comes twice without some other field.
    have one {m d : α} (hm : m ∈ without x xs) (ne : d ≠ m) : w.count d ≤ 1 := by
      have := (mem_targets.mp (mem_keep.mp ((face hm).mem_iff.mp (List.mem_map_of_mem hw))).1).1
      rw [← List.count_filter (p := fun y => decide (y ≠ m)) (decide_eq_true ne)]
      exact List.nodup_iff_count.mp this d
    refine List.nodup_iff_count.mpr fun d => ?_
    by_cases c : d = a
    · exact one hb (c ▸ ab)
    · exact one ha c
  · obtain ⟨w, hw, e⟩ := List.mem_map.mp ((face hm).mem_iff.mpr (mem_keep.mpr ⟨mem_targets.mpr
      ⟨hu, fun y hy => ⟨(mem_without.mp (hs y hy).1).1, (hs y hy).2⟩⟩, fun y hy => (hs y hy).1⟩))
    exact ⟨w, hw, e⟩

end Cleap.Trace.Obs.FieldsEnv.Present
