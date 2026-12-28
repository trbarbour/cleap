import Cleap.Bridge.REP82Pairs

/-!
# Cleap.Bridge.REP137Minority: the odd one of three words, and classes of questions (step REP137)

doc/TASK-LEAN-AFTER-1258.md; doc/REVIEW-LEAN-AFTER-1258.md; doc/DESIGN.md D24, D33, Q22. For each field `m` three words
without `m` are given, as a multiset, so that any two of these triples agree on what they share. Step REP82 glues two words.
Three don't always glue. This module says what is well defined all the same.

* `Parts₃`: the triples. `spare` of step REP81 has this form.
* A **question** is a pair of fields. `says (x, x)`: whether a word has `x`. `says (x, y)`: whether it has `x` before `y`.
  `Sees m q`: the question can be asked without the field `m`.
* `most`: what at least two of three words answer. `odd`: whether a word answers otherwise. **`odd_count`**: at most one of
  three occurrences does, so two equal words are never odd. `Meets ws q r`: one word is odd for both.
* **`meets_iff`**: that doesn't depend on the field `m` that is missing.
* `Linked`: two questions have the same odd word. `Varies`: a question has one. **`linked_equiv`**: with seven fields or more
  this is an equivalence relation on the questions that vary. A **class** is a class of this relation.
* **`four_cover`**: four questions from different classes use all fields.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Minority

variable {α : Type} [DecidableEq α]

/-! ## The definitions -/

/-- **Triples that agree**: each without its field, and any two of them on what they share, as multisets. -/
structure Parts₃ (P : α → List (List α)) (xs : List α) : Prop where
  three : ∀ m ∈ xs, (P m).length = 3
  nodup : ∀ m ∈ xs, ∀ w ∈ P m, w.Nodup
  over : ∀ m ∈ xs, ∀ w ∈ P m, ∀ x ∈ w, x ∈ xs ∧ x ≠ m
  agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ((P i).map (without j)).Perm ((P j).map (without i))

/-- What a word without repetitions says to a question: whether it has the field, for `(x, x)`, or has `x` before `y`, for
`(x, y)`. If one of the two isn't there, the answer is no. `keep` is step REP82's: the word on two fields. -/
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

/-- **At most three classes**: each question that varies has one of three slots, and two have the same slot exactly if they
have the same odd word. -/
structure Slots (P : α → List (List α)) (xs : List α) (slot : α × α → Fin 3) : Prop where
  iff : ∀ q r, Varies P xs q → Varies P xs r → (Linked P xs q r ↔ slot q = slot r)

instance (m : α) (q : α × α) : Decidable (Sees m q) := inferInstanceAs (Decidable (_ ∧ _))
instance (ws : List (List α)) (q r : α × α) : Decidable (Meets ws q r) := inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance (P : α → List (List α)) (xs : List α) (q r : α × α) : Decidable (Linked P xs q r) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))
instance (P : α → List (List α)) (xs : List α) (q : α × α) : Decidable (Varies P xs q) :=
  inferInstanceAs (Decidable (Linked P xs q q))

/-! ## The odd word is well defined -/

variable {P : α → List (List α)} {xs : List α} {ws : List (List α)} {m n : α} {q r s : α × α}

/-- **A question keeps its answer** if another field goes. -/
theorem says_without (h : Sees n q) (w : List α) : says q (without n w) = says q w := by
  unfold says
  by_cases e : q.1 = q.2
  · rw [ite_eq_left e, ite_eq_left e]
    exact decide_eq_decide.mpr (mem_without.trans ⟨And.left, fun hw => ⟨hw, h.1.symm⟩⟩)
  · rw [ite_eq_right e, ite_eq_right e]
    rw [TwoExtra.keep_without h.1 h.2]

/-- A word that says yes has both fields. -/
theorem says_mem {w : List α} (h : says q w = true) : q.1 ∈ w ∧ q.2 ∈ w := by
  unfold says at h
  by_cases e : q.1 = q.2
  · rw [ite_eq_left e] at h
    have := of_decide_eq_true h
    exact ⟨this, e ▸ this⟩
  · rw [ite_eq_right e] at h
    have := of_decide_eq_true h
    have mem {x : α} (hx : x ∈ [q.1, q.2]) : x ∈ w := (List.mem_filter.mp (this ▸ hx)).1
    exact ⟨mem List.mem_cons_self, mem (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- What two triples share is there equally often in both. -/
theorem count_same (h : Parts₃ P xs) (hm : m ∈ xs) (hn : n ∈ xs) {f : List α → Bool} (f₁ : ∀ w, f (without m w) = f w)
    (f₂ : ∀ w, f (without n w) = f w) : (P m).countP f = (P n).countP f := by
  by_cases e : m = n
  · rw [e]
  have := (h.agree m hm n hn e).countP_eq f
  rw [List.countP_map, List.countP_map] at this
  rwa [show f ∘ without n = f from funext f₂, show f ∘ without m = f from funext f₁] at this

theorem most_same (h : Parts₃ P xs) (hm : m ∈ xs) (hn : n ∈ xs) (sm : Sees m q) (sn : Sees n q) :
    most (P m) q = most (P n) q := by
  unfold most
  rw [count_same h hm hn (says_without sm) (says_without sn)]

theorem meets_count : Meets ws q r ↔ 0 < ws.countP fun w => odd ws q w && odd ws r w := by
  rw [List.countP_pos_iff]
  exact exists_congr fun w => and_congr_right fun _ => (Bool.and_eq_true ..).symm.to_iff

/-- **Whether two questions have the same odd word doesn't depend on the missing field.** -/
theorem meets_same (h : Parts₃ P xs) (hm : m ∈ xs) (hn : n ∈ xs) (mq : Sees m q) (mr : Sees m r) (nq : Sees n q)
    (nr : Sees n r) : Meets (P m) q r ↔ Meets (P n) q r := by
  rw [meets_count, meets_count]
  unfold odd
  rw [most_same h hm hn mq nq, most_same h hm hn mr nr, count_same h hm hn
    (fun w => by rw [says_without mq, says_without mr]) fun w => by rw [says_without nq, says_without nr]]

/-- So it can be tested without any field that the questions aren't about. -/
theorem meets_iff (h : Parts₃ P xs) (hm : m ∈ xs) (mq : Sees m q) (mr : Sees m r) : Linked P xs q r ↔ Meets (P m) q r :=
  ⟨fun ⟨_, hn, nq, nr, a⟩ => (meets_same h hn hm nq nr mq mr).mp a, fun a => ⟨m, hm, mq, mr, a⟩⟩

/-- **At most one of three occurrences is odd.** -/
theorem odd_count (h₃ : ws.length = 3) (q : α × α) : ws.countP (odd ws q) ≤ 1 := by
  have e := List.length_eq_countP_add_countP (says q) (l := ws)
  unfold odd
  by_cases c : 2 ≤ ws.countP (says q)
  · have : ws.countP (fun w => says q w != most ws q) = ws.countP fun w => decide ¬ says q w = true :=
      List.countP_congr fun w _ => by unfold most; rw [decide_eq_true c]; cases says q w <;> decide
    omega
  · have : ws.countP (fun w => says q w != most ws q) = ws.countP (says q) :=
      List.countP_congr fun w _ => by unfold most; rw [decide_eq_false c]; cases says q w <;> decide
    omega

/-- Two members that are counted at most once are the same. -/
theorem same_of_count {β : Type} {f : β → Bool} {l : List β} (h : l.countP f ≤ 1) {u v : β} (hu : u ∈ l) (hv : v ∈ l)
    (fu : f u = true) (fv : f v = true) : u = v := by
  rw [List.countP_eq_length_filter] at h
  have hu := List.mem_filter.mpr ⟨hu, fu⟩
  have hv := List.mem_filter.mpr ⟨hv, fv⟩
  match l.filter f, h, hu, hv with
  | [_], _, hu, hv => exact (List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm

/-- **There is one odd word.** -/
theorem odd_unique (h₃ : ws.length = 3) {u v : List α} (hu : u ∈ ws) (hv : v ∈ ws) (ou : odd ws q u = true)
    (ov : odd ws q v = true) : u = v :=
  same_of_count (odd_count h₃ q) hu hv ou ov

/-- A question that varies is about two of the fields. -/
theorem varies_mem (h : Parts₃ P xs) (hv : Varies P xs q) : q.1 ∈ xs ∧ q.2 ∈ xs := by
  obtain ⟨m, hm, _, _, w, hw, o, _⟩ := hv
  have yes {w : List α} (hw : w ∈ P m) (s : says q w = true) : q.1 ∈ xs ∧ q.2 ∈ xs :=
    ⟨(h.over m hm w hw _ (says_mem s).1).1, (h.over m hm w hw _ (says_mem s).2).1⟩
  by_cases c : 2 ≤ (P m).countP (says q)
  · obtain ⟨u, hu, s⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) c)
    exact yes hu s
  · unfold odd most at o
    rw [decide_eq_false c] at o
    refine yes hw ?_
    cases e : says q w with
    | true => rfl
    | false => rw [e] at o; cases o

/-! ## Classes -/

theorem linked_symm (h : Linked P xs q r) : Linked P xs r q := by
  obtain ⟨m, hm, mq, mr, w, hw, a, b⟩ := h
  exact ⟨m, hm, mr, mq, w, hw, b, a⟩

/-- **Three questions are about six fields at most**, so with seven they can be asked together. -/
theorem linked_trans (h : Parts₃ P xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) (a : Linked P xs q r) (b : Linked P xs r s) :
    Linked P xs q s := by
  obtain ⟨m, hm, hf⟩ := Extra.another (few := [q.1, q.2, r.1, r.2, s.1, s.2]) hn h₇
  have ne {x : α} (hx : x ∈ [q.1, q.2, r.1, r.2, s.1, s.2]) : m ≠ x := fun e => hf (e ▸ hx)
  have mq : Sees m q := ⟨ne (.head _), ne (.tail _ (.head _))⟩
  have mr : Sees m r := ⟨ne (.tail _ (.tail _ (.head _))), ne (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have ms : Sees m s := ⟨ne (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    ne (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
  obtain ⟨u, hu, u₁, u₂⟩ := (meets_iff h hm mq mr).mp a
  obtain ⟨v, hv, v₁, v₂⟩ := (meets_iff h hm mr ms).mp b
  cases odd_unique (h.three m hm) hu hv u₂ v₁
  exact ⟨m, hm, mq, ms, u, hu, u₁, v₂⟩

/-- **To have the same odd word is an equivalence relation** on the questions that vary. Only a question that varies is
linked to another one. -/
theorem linked_equiv (h : Parts₃ P xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) :
    (∀ q, Varies P xs q → Linked P xs q q) ∧ (∀ q r, Linked P xs q r → Linked P xs r q) ∧
      (∀ q r s, Linked P xs q r → Linked P xs r s → Linked P xs q s) ∧ ∀ q r, Linked P xs q r → Varies P xs q ∧ Varies P xs r :=
  ⟨fun _ h => h, fun _ _ => linked_symm, fun _ _ _ => linked_trans h hn h₇, fun _ _ a =>
    ⟨linked_trans h hn h₇ a (linked_symm a), linked_trans h hn h₇ (linked_symm a) a⟩⟩

/-! ## Four classes -/

/-- **Questions from four classes use all fields.** Without a field that they don't use there would be four different odd words
among three. -/
theorem four_cover (h : Parts₃ P xs) {q₁ q₂ q₃ q₄ : α × α} (F : Four P xs q₁ q₂ q₃ q₄) :
    ∀ x ∈ xs, ∃ q ∈ [q₁, q₂, q₃, q₄], x = q.1 ∨ x = q.2 := by
  intro x hx
  refine Decidable.byContradiction fun no => ?_
  have sees {q : α × α} (hq : q ∈ [q₁, q₂, q₃, q₄]) : Sees x q := ⟨fun e => no ⟨q, hq, .inl e⟩, fun e => no ⟨q, hq, .inr e⟩⟩
  -- a word for each question, and they are different
  have go : ∀ qs : List (α × α), (∀ q ∈ qs, q ∈ [q₁, q₂, q₃, q₄]) → qs.Pairwise (fun q r => ¬ Linked P xs q r) →
      ∃ us : List (List α), us.length = qs.length ∧ us.Nodup ∧ ∀ u ∈ us, u ∈ P x ∧ ∃ q ∈ qs, odd (P x) q u = true := by
    intro qs
    induction qs with
    | nil => exact fun _ _ => ⟨[], rfl, .nil, List.forall_mem_nil _⟩
    | cons q qs ih =>
      intro hs hp
      obtain ⟨ha, hp⟩ := List.pairwise_cons.mp hp
      obtain ⟨us, hl, hd, hu⟩ := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr)) hp
      have hq := hs q List.mem_cons_self
      obtain ⟨w, hw, o, _⟩ := (meets_iff h hx (sees hq) (sees hq)).mp (F.varies q hq)
      refine ⟨w :: us, congrArg (· + 1) hl, List.nodup_cons.mpr ⟨fun hm => ?_, hd⟩, fun u hu' => ?_⟩
      · obtain ⟨_, r, hr, o'⟩ := hu w hm
        exact ha r hr ⟨x, hx, sees hq, sees (hs r (List.mem_cons_of_mem _ hr)), w, hw, o, o'⟩
      · rcases List.mem_cons.mp hu' with rfl | hu'
        · exact ⟨hw, q, List.mem_cons_self, o⟩
        · obtain ⟨a, r, hr, o'⟩ := hu u hu'
          exact ⟨a, r, List.mem_cons_of_mem _ hr, o'⟩
  obtain ⟨us, hl, hd, hu⟩ := go _ (fun _ h => h) F.apart
  have := length_le_of_nodup hd fun u h => (hu u h).1
  rw [hl, h.three x hx] at this
  exact absurd this (by decide : ¬ 4 ≤ 3)

/-! ## At most three classes -/

/-- One question of each class, from a list of them. -/
def leaders (P : α → List (List α)) (xs : List α) : List (α × α) → List (α × α)
  | [] => []
  | q :: qs => if ∃ r ∈ leaders P xs qs, Linked P xs q r then leaders P xs qs else q :: leaders P xs qs

/-- The questions that vary. -/
def varying (P : α → List (List α)) (xs : List α) : List (α × α) :=
  (xs.flatMap fun x => xs.map (x, ·)).filter fun q => decide (Varies P xs q)

/-- The number of the class of a question. -/
def number (P : α → List (List α)) (xs : List α) (q : α × α) : Nat :=
  (leaders P xs (varying P xs)).findIdx fun r => decide (Linked P xs q r)

/-- **The slots, computed.** -/
def slot (P : α → List (List α)) (xs : List α) (q : α × α) : Fin 3 := if h : number P xs q < 3 then ⟨number P xs q, h⟩ else 0

theorem leaders_spec : ∀ qs : List (α × α), (∀ q ∈ qs, Varies P xs q) → (∀ r ∈ leaders P xs qs, r ∈ qs) ∧
    (leaders P xs qs).Pairwise (fun q r => ¬ Linked P xs q r) ∧ ∀ q ∈ qs, ∃ r ∈ leaders P xs qs, Linked P xs q r
  | [], _ => ⟨fun _ h => h, .nil, List.forall_mem_nil _⟩
  | q :: qs, hv => by
    obtain ⟨h₁, h₂, h₃⟩ := leaders_spec qs fun r hr => hv r (List.mem_cons_of_mem _ hr)
    unfold leaders
    by_cases c : ∃ r ∈ leaders P xs qs, Linked P xs q r
    · rw [ite_eq_left c]
      exact ⟨fun r hr => List.mem_cons_of_mem _ (h₁ r hr), h₂, fun r hr => (List.mem_cons.mp hr).elim (· ▸ c) (h₃ r)⟩
    · rw [ite_eq_right c]
      refine ⟨fun r hr => (List.mem_cons.mp hr).elim (· ▸ List.mem_cons_self) fun hr => List.mem_cons_of_mem _ (h₁ r hr),
        List.pairwise_cons.mpr ⟨fun r hr l => c ⟨r, hr, l⟩, h₂⟩, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨r, List.mem_cons_self, hv r List.mem_cons_self⟩
      · obtain ⟨s, hs, l⟩ := h₃ r hr
        exact ⟨s, List.mem_cons_of_mem _ hs, l⟩

theorem mem_varying (h : Parts₃ P xs) : q ∈ varying P xs ↔ Varies P xs q := by
  refine List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun hv => ⟨?_, decide_eq_true hv⟩⟩
  obtain ⟨h₁, h₂⟩ := varies_mem h hv
  exact List.mem_flatMap.mpr ⟨q.1, h₁, List.mem_map.mpr ⟨q.2, h₂, rfl⟩⟩

theorem place {β : Type} (l : List β) {i j : Nat} (e : i = j) (hi : i < l.length) (hj : j < l.length) : l[i] = l[j] := by
  subst e; rfl

/-- **Without four classes three slots are enough.** -/
theorem slots_of (h : Parts₃ P xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) (no : ∀ q₁ q₂ q₃ q₄, ¬ Four P xs q₁ q₂ q₃ q₄) :
    Slots P xs (slot P xs) := by
  obtain ⟨h₁, h₂, h₃⟩ := leaders_spec (varying P xs) fun q hq => (mem_varying h).mp hq
  have few : (leaders P xs (varying P xs)).length ≤ 3 := by
    match e : leaders P xs (varying P xs) with
    | [] | [_] | [_, _] | [_, _, _] => exact Nat.le_of_ble_eq_true rfl
    | q₁ :: q₂ :: q₃ :: q₄ :: l =>
      rw [e] at h₁ h₂
      have sub : [q₁, q₂, q₃, q₄].Sublist (q₁ :: q₂ :: q₃ :: q₄ :: l) := List.sublist_append_left [q₁, q₂, q₃, q₄] l
      exact (no q₁ q₂ q₃ q₄ ⟨fun q hq => (mem_varying h).mp (h₁ q (sub.subset hq)), h₂.sublist sub⟩).elim
  have small {q : α × α} (hv : Varies P xs q) : number P xs q < (leaders P xs (varying P xs)).length := by
    obtain ⟨r, hr, l⟩ := h₃ q ((mem_varying h).mpr hv)
    exact List.findIdx_lt_length_of_exists ⟨r, hr, decide_eq_true l⟩
  have val {q : α × α} (hv : Varies P xs q) : (slot P xs q).val = number P xs q := by
    unfold slot
    rw [dite_eq_left (Nat.lt_of_lt_of_le (small hv) few)]
  refine ⟨fun q r hq hr => ⟨fun l => ?_, fun e => ?_⟩⟩
  · have : number P xs q = number P xs r := by
      unfold number
      refine congrArg (List.findIdx · _) (funext fun s => decide_eq_decide.mpr ?_)
      exact ⟨linked_trans h hn h₇ (linked_symm l), linked_trans h hn h₇ l⟩
    exact Fin.ext (by rw [val hq, val hr, this])
  · have e : number P xs q = number P xs r := by rw [← val hq, ← val hr, e]
    have a := of_decide_eq_true (List.findIdx_getElem (w := small hq))
    have b := of_decide_eq_true (List.findIdx_getElem (w := small hr))
    have same : (leaders P xs (varying P xs))[number P xs q]'(small hq) = (leaders P xs (varying P xs))[number P xs r]'(small hr) := place _ e _ _
    exact linked_trans h hn h₇ a (same ▸ linked_symm b)

/-- And with slots there aren't four classes. -/
theorem no_four {f : α × α → Fin 3} (S : Slots P xs f) {q₁ q₂ q₃ q₄ : α × α} (F : Four P xs q₁ q₂ q₃ q₄) : False := by
  have hp : ([q₁, q₂, q₃, q₄].map fun q => (f q).val).Nodup := List.pairwise_map.mpr (F.apart.imp_of_mem fun hq hr n e =>
    n ((S.iff _ _ (F.varies _ hq) (F.varies _ hr)).mpr (Fin.ext e)))
  have := length_le_of_nodup (xs := List.range 3) hp fun x hx => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (f q).isLt
  exact absurd this (by decide : ¬ 4 ≤ 3)

end Cleap.Trace.Obs.FieldsEnv.Minority
