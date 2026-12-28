import Cleap.Bridge.REP82Pairs

/-!
# Cleap.Bridge.REP138Slots: three words from what's left of them without each field (step REP138)

doc/TASK-LEAN-AFTER-1258.md; doc/REVIEW-LEAN-AFTER-1258.md; doc/DESIGN.md D24, D33, Q22. For each field `m` three words
without `m` are given, as a multiset, so that any two of these triples agree on what they share. Three words don't always glue.
Here an assignment of three slots to the questions is given too. It tells which words belong together.

* `Parts₃`, `says`, `Sees`, `most`, `odd`, `Meets`: the triples, the questions, and the odd one of three words. The wording is
  that of step REP137, which this module doesn't import.
* **`Assigned`**: for each field `m`, two questions that vary there have the same slot exactly if one word is odd for both.
* `want`: what the word in a slot has to say. `part`: the word of a triple that says it. **`part_perm`**: these three are the
  triple. A slot that no question has gets a word that is never odd.
* **`glue₃`**: the three words, computed. **`glue₃_fits`**: with four fields or more they have the given triples.
* **`glued_iff`**: triples come from three words exactly if they agree and there is an assignment.
-/

namespace Cleap.Trace.Obs.FieldsEnv.ThreeExtra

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

/-- **An assignment of three slots** to the questions: where two questions vary, they have the same slot exactly if they have
the same odd word. Nothing is asked of other questions. -/
def Assigned (P : α → List (List α)) (xs : List α) (f : α × α → Fin 3) : Prop := ∀ m ∈ xs, ∀ q r, Sees m q → Sees m r →
  Meets (P m) q q → Meets (P m) r r → (Meets (P m) q r ↔ f q = f r)

instance (m : α) (q : α × α) : Decidable (Sees m q) := inferInstanceAs (Decidable (_ ∧ _))
instance (ws : List (List α)) (q r : α × α) : Decidable (Meets ws q r) := inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-! ## The odd word is well defined -/

variable {P : α → List (List α)} {xs : List α} {ws : List (List α)} {m n : α} {q r : α × α}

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


/-- Two different places aren't odd for the same question. -/
theorem odd_apart {β : Type} {f : β → Bool} : ∀ {l : List β}, l.countP f ≤ 1 → l.Pairwise fun u v => ¬ (f u = true ∧ f v = true)
  | [], _ => .nil
  | x :: l, h => by
    refine List.pairwise_cons.mpr ⟨fun v hv c => ?_, odd_apart (Nat.le_trans (List.countP_cons ▸ Nat.le_add_right ..) h)⟩
    rw [List.countP_cons_of_pos c.1] at h
    have := List.countP_pos_iff.mpr ⟨v, hv, c.2⟩
    omega

/-! ## Answers determine a word -/

/-- A list without repetitions with at most the two fields, from three answers. -/
theorem two_fields {x y : α} (ne : x ≠ y) {k : List α} (hd : k.Nodup) (ho : ∀ z ∈ k, z = x ∨ z = y) : k =
    if decide (x ∈ k) then (if decide (y ∈ k) then (if decide (k = [x, y]) then [x, y] else [y, x]) else [x])
      else if decide (y ∈ k) then [y] else [] := by
  match k, hd, ho with
  | [], _, _ => rfl
  | [a], _, ho =>
    rcases ho a List.mem_cons_self with rfl | rfl
    · rw [decide_eq_true List.mem_cons_self, decide_eq_false fun h => ne (List.mem_singleton.mp h).symm]; rfl
    · rw [decide_eq_true List.mem_cons_self, decide_eq_false fun h => ne (List.mem_singleton.mp h)]; rfl
  | [a, b], hd, ho =>
    have ab : a ≠ b := fun e => (List.nodup_cons.mp hd).1 (e ▸ List.mem_cons_self)
    rcases ho a List.mem_cons_self with rfl | rfl <;> rcases ho b (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
    · exact (ab rfl).elim
    · rw [decide_eq_true List.mem_cons_self, decide_eq_true (List.mem_cons_of_mem _ List.mem_cons_self), decide_eq_true rfl]
      rfl
    · rw [decide_eq_true List.mem_cons_self, decide_eq_true (List.mem_cons_of_mem _ List.mem_cons_self),
        decide_eq_false fun e => ab (List.cons.inj e).1]
      rfl
    · exact (ab rfl).elim
  | a :: b :: c :: l, hd, ho =>
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp hd
    have hb := (List.nodup_cons.mp hd).1
    have ab : a ≠ b := fun e => ha (e ▸ List.mem_cons_self)
    have ac : a ≠ c := fun e => ha (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have bc : b ≠ c := fun e => hb (e ▸ List.mem_cons_self)
    have oa := ho a List.mem_cons_self
    have ob := ho b (List.mem_cons_of_mem _ List.mem_cons_self)
    have oc := ho c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases oa with rfl | rfl <;> rcases ob with rfl | rfl <;> rcases oc with rfl | rfl <;>
      first | exact (ab rfl).elim | exact (ac rfl).elim | exact (bc rfl).elim

theorem one_field {x : α} {k : List α} (hd : k.Nodup) (ho : ∀ z ∈ k, z = x) : k = if decide (x ∈ k) then [x] else [] := by
  match k, hd, ho with
  | [], _, _ => rfl
  | [a], _, ho => cases ho a List.mem_cons_self; rw [decide_eq_true List.mem_cons_self]; rfl
  | a :: b :: l, hd, ho =>
    exact ((List.nodup_cons.mp hd).1 (ho a List.mem_cons_self ▸ ho b (List.mem_cons_of_mem _ List.mem_cons_self) ▸
      List.mem_cons_self)).elim

theorem mem_keep {x y z : α} {w : List α} : z ∈ TwoExtra.keep x y w ↔ z ∈ w ∧ (z = x ∨ z = y) := by
  unfold TwoExtra.keep; rw [List.mem_filter, decide_eq_true_iff]

/-- The word on two fields, from the answers. -/
theorem keep_says {x y : α} (ne : x ≠ y) {w : List α} (hw : w.Nodup) : TwoExtra.keep x y w =
    if says (x, x) w then (if says (y, y) w then (if says (x, y) w then [x, y] else [y, x]) else [x])
      else if says (y, y) w then [y] else [] := by
  have hx : says (x, x) w = decide (x ∈ w) := ite_eq_left rfl
  have hy : says (y, y) w = decide (y ∈ w) := ite_eq_left rfl
  have hz : says (x, y) w = decide (TwoExtra.keep x y w = [x, y]) := ite_eq_right ne
  have mx : x ∈ TwoExtra.keep x y w ↔ x ∈ w := mem_keep.trans ⟨And.left, fun h => ⟨h, .inl rfl⟩⟩
  have my : y ∈ TwoExtra.keep x y w ↔ y ∈ w := mem_keep.trans ⟨And.left, fun h => ⟨h, .inr rfl⟩⟩
  have h : TwoExtra.keep x y w = _ := two_fields ne
    (hw.sublist (List.filter_sublist : (TwoExtra.keep x y w).Sublist w)) fun z hz => (mem_keep.mp hz).2
  rw [hx, hy, hz]
  rwa [decide_eq_decide.mpr mx, decide_eq_decide.mpr my] at h

theorem keep_one {x : α} {w : List α} (hw : w.Nodup) : TwoExtra.keep x x w = if says (x, x) w then [x] else [] := by
  have hx : says (x, x) w = decide (x ∈ w) := ite_eq_left rfl
  have mx : x ∈ TwoExtra.keep x x w ↔ x ∈ w := mem_keep.trans ⟨And.left, fun h => ⟨h, .inl rfl⟩⟩
  have h : TwoExtra.keep x x w = _ := one_field
    (hw.sublist (List.filter_sublist : (TwoExtra.keep x x w).Sublist w)) fun z hz =>
    (mem_keep.mp hz).2.elim id id
  rw [hx]
  rwa [decide_eq_decide.mpr mx] at h

/-- **Two words with the same answers are the same.** -/
theorem eq_of_says {w v : List α} (hw : w.Nodup) (hv : v.Nodup) (ow : ∀ x ∈ w, x ∈ xs) (ov : ∀ x ∈ v, x ∈ xs)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, says (x, y) w = says (x, y) v) : w = v := by
  refine TwoExtra.eq_of_keep ow ov fun x hx y hy => ?_
  by_cases ne : x = y
  · subst ne
    rw [keep_one hw, keep_one hv, h x hx x hx]
  · rw [keep_says ne hw, keep_says ne hv, h x hx x hx, h y hy y hy, h x hx y hy]

/-! ## The word of each slot -/

/-- **What the word in the slot `i` has to say** where `m` is missing: what most say, unless the question varies and has this
slot. -/
def want (P : α → List (List α)) (f : α × α → Fin 3) (m : α) (i : Fin 3) (q : α × α) : Bool :=
  most (P m) q != decide (Meets (P m) q q ∧ f q = i)

/-- A word that says so. -/
def Fits (P : α → List (List α)) (xs : List α) (f : α × α → Fin 3) (m : α) (i : Fin 3) (w : List α) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, Sees m (x, y) → says (x, y) w = want P f m i (x, y)

instance (P : α → List (List α)) (xs : List α) (f : α × α → Fin 3) (m : α) (i : Fin 3) (w : List α) :
    Decidable (Fits P xs f m i w) := inferInstanceAs (Decidable (∀ _ ∈ _, ∀ _ ∈ _, _ → _))

/-- The word of the slot `i` where `m` is missing. -/
def part (P : α → List (List α)) (xs : List α) (f : α × α → Fin 3) (i : Fin 3) (m : α) : List α :=
  ((P m).find? fun w => decide (Fits P xs f m i w)).getD []

/-- **The three words.** -/
def glue₃ (P : α → List (List α)) (xs : List α) (f : α × α → Fin 3) : List (List α) :=
  [0, 1, 2].map fun i => Extra.glue (part P xs f i) xs

/-! ## A triple is the three words of the slots -/

/-- All questions. -/
def pairs (xs : List α) : List (α × α) := xs.flatMap fun x => xs.map fun y => (x, y)

omit [DecidableEq α] in
theorem mem_pairs {x y : α} : (x, y) ∈ pairs xs ↔ x ∈ xs ∧ y ∈ xs := by
  unfold pairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp h
    cases e; exact ⟨ha, hb⟩
  · exact fun ⟨hx, hy⟩ => ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

/-- The slot of a word, if some question tells it. -/
def label (ws : List (List α)) (xs : List α) (f : α × α → Fin 3) (m : α) (w : List α) : Option (Fin 3) :=
  ((pairs xs).find? fun q => decide (Sees m q) && odd ws q w).map f

theorem label_some {f : α × α → Fin 3} {w : List α} {i : Fin 3} (h : label ws xs f m w = some i) :
    ∃ q, Sees m q ∧ odd ws q w = true ∧ f q = i := by
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp h
  have := List.find?_some hq
  rw [Bool.and_eq_true, decide_eq_true_iff] at this
  exact ⟨q, this.1, this.2, e⟩

theorem label_there {f : α × α → Fin 3} {w : List α} (hq : q ∈ pairs xs) (s : Sees m q) (o : odd ws q w = true) :
    ∃ i, label ws xs f m w = some i := by
  unfold label
  cases h : (pairs xs).find? fun q => decide (Sees m q) && odd ws q w with
  | some r => exact ⟨f r, rfl⟩
  | none =>
    have := List.find?_eq_none.mp h q hq
    rw [decide_eq_true s, o] at this
    exact (this rfl).elim

/-- The six orders of the slots. -/
def orders : List (Fin 3 × Fin 3 × Fin 3) := [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- The slot is free, or it is this one. -/
def suits (o : Option (Fin 3)) (i : Fin 3) : Bool := o.all fun j => j.val == i.val

/-- Two words have different slots, if they have some. -/
def differ : Option (Fin 3) → Option (Fin 3) → Bool
  | some i, some j => i.val != j.val
  | _, _ => true

/-- **Different slots can be filled up**, however many are free. -/
theorem fill : ∀ {a b c : Option (Fin 3)}, differ a b = true → differ a c = true → differ b c = true →
    ∃ o ∈ orders, suits a o.1 = true ∧ suits b o.2.1 = true ∧ suits c o.2.2 = true := by
  have all : ([none, some 0, some 1, some 2].all fun a => [none, some 0, some 1, some 2].all fun b =>
      [none, some 0, some 1, some 2].all fun c => !(differ a b && differ a c && differ b c) ||
        orders.any fun o => suits a o.1 && suits b o.2.1 && suits c o.2.2) = true := rfl
  have mem : ∀ a : Option (Fin 3), a ∈ [none, some 0, some 1, some 2]
    | none => .head _
    | some 0 => .tail _ (.head _)
    | some 1 => .tail _ (.tail _ (.head _))
    | some 2 => .tail _ (.tail _ (.tail _ (.head _)))
  intro a b c ab ac bc
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all a (mem a)) b (mem b)) c (mem c)
  rw [ab, ac, bc] at this
  obtain ⟨o, ho, h⟩ := List.any_eq_true.mp this
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨o, ho, h.1.1, h.1.2, h.2⟩

theorem orders_perm : ∀ o ∈ orders, [o.1, o.2.1, o.2.2].Perm [0, 1, 2] := by
  intro o ho
  rcases ho with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩⟩⟩⟩
  · exact .refl _
  · exact .cons 0 (.swap 1 2 [])
  · exact .swap 0 1 [2]
  · exact (List.Perm.cons 1 (.swap 0 2 [])).trans (.swap 0 1 [2])
  · exact (List.Perm.swap 0 2 [1]).trans (.cons 0 (.swap 1 2 []))
  · exact ((List.Perm.cons 2 (.swap 0 1 [])).trans (.swap 0 2 [1])).trans (.cons 0 (.swap 1 2 []))
  · cases h

/-- **The words of a triple have slots**, three different ones, and each says what its slot wants. -/
theorem placed {f : α × α → Fin 3} (h : Parts₃ P xs) (hf : Assigned P xs f) (hm : m ∈ xs) :
    ∃ zs : List (List α × Fin 3), zs.map Prod.fst = P m ∧ (zs.map Prod.snd).Perm [0, 1, 2] ∧
      ∀ z ∈ zs, Fits P xs f m z.2 z.1 := by
  have h₃ := h.three m hm
  have same : ∀ {q r : α × α} {w : List α}, Sees m q → Sees m r → w ∈ P m → odd (P m) q w = true →
      odd (P m) r w = true → f q = f r := fun sq sr hw oq or =>
    (hf m hm _ _ sq sr ⟨_, hw, oq, oq⟩ ⟨_, hw, or, or⟩).mp ⟨_, hw, oq, or⟩
  have apart : (P m).Pairwise fun u v => differ (label (P m) xs f m u) (label (P m) xs f m v) = true := by
    refine List.Pairwise.imp_of_mem (R := fun u v => ∀ q, ¬ (odd (P m) q u = true ∧ odd (P m) q v = true)) ?_ ?_
    · intro u v hu hv no
      cases eu : label (P m) xs f m u with
      | none => rfl
      | some i => cases ev : label (P m) xs f m v with
        | none => rfl
        | some j =>
          refine bne_iff_ne.mpr fun e' => ?_
          have e := Fin.eq_of_val_eq e'
          obtain ⟨q, sq, oq, fq⟩ := label_some eu
          obtain ⟨r, sr, or, fr⟩ := label_some ev
          obtain ⟨w, hw, wq, wr⟩ := (hf m hm q r sq sr ⟨u, hu, oq, oq⟩ ⟨v, hv, or, or⟩).mpr (fq.trans (e.trans fr.symm))
          have a := odd_unique h₃ hu hw oq wq
          have b := odd_unique h₃ hv hw or wr
          exact no q ⟨oq, b ▸ a ▸ oq⟩
    · exact List.pairwise_iff_forall_sublist.mpr fun s q => List.pairwise_iff_forall_sublist.mp (odd_apart (odd_count h₃ q)) s
  have fits : ∀ zs : List (List α × Fin 3), zs.map Prod.fst = P m → (zs.map Prod.snd).Nodup →
      (∀ z ∈ zs, suits (label (P m) xs f m z.1) z.2 = true) → ∀ z ∈ zs, Fits P xs f m z.2 z.1 := by
    intro zs e hd hs
    have key : ∀ z ∈ zs, ∀ q ∈ pairs xs, Sees m q → odd (P m) q z.1 = true → f q = z.2 := fun z hz q hq s o => by
      obtain ⟨i, hi⟩ := label_there (f := f) hq s o
      have := hs z hz
      rw [hi] at this
      obtain ⟨r, sr, or, fr⟩ := label_some hi
      exact (same s sr (e ▸ List.mem_map_of_mem hz) o or).trans (fr.trans (Fin.eq_of_val_eq (beq_iff_eq.mp this)))
    have inj : ∀ {z y : List α × Fin 3}, z ∈ zs → y ∈ zs → z.2 = y.2 → z = y := by
      clear key hs e
      induction zs with
      | nil => intro _ _ h; cases h
      | cons a l ih =>
        obtain ⟨na, hd⟩ := List.nodup_cons.mp hd
        intro z y hz hy e
        rcases List.mem_cons.mp hz with rfl | hz' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact (na (e ▸ List.mem_map_of_mem hy')).elim
        · exact (na (e ▸ List.mem_map_of_mem hz')).elim
        · exact ih hd hz' hy' e
    intro z hz x hx y hy s
    have hq := mem_pairs.mpr ⟨hx, hy⟩
    have : odd (P m) (x, y) z.1 = decide (Meets (P m) (x, y) (x, y) ∧ f (x, y) = z.2) := by
      cases o : odd (P m) (x, y) z.1 with
      | true => exact (decide_eq_true ⟨⟨z.1, e ▸ List.mem_map_of_mem hz, o, o⟩, key z hz _ hq s o⟩).symm
      | false =>
        refine (decide_eq_false fun ⟨⟨w, hw, ow, _⟩, hi⟩ => ?_).symm
        obtain ⟨y', hy', rfl⟩ := List.mem_map.mp (e ▸ hw)
        rw [inj hz hy' (hi.symm.trans (key y' hy' _ hq s ow)), ow] at o
        cases o
    unfold want
    rw [← this]
    unfold odd
    cases says (x, y) z.1 <;> cases most (P m) (x, y) <;> rfl
  match e : P m, h₃ with
  | [u, v, w], _ =>
    rw [e] at apart fits
    obtain ⟨au, a⟩ := List.pairwise_cons.mp apart
    obtain ⟨o, ho, su, sv, sw⟩ := fill (au v List.mem_cons_self) (au w (.tail _ (.head _)))
      ((List.pairwise_cons.mp a).1 w List.mem_cons_self)
    have p := orders_perm o ho
    refine ⟨[(u, o.1), (v, o.2.1), (w, o.2.2)], rfl, p, fits _ rfl (p.nodup_iff.mpr (by decide)) ?_⟩
    intro z hz
    rcases hz with _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩
    · exact su
    · exact sv
    · exact sw
    · cases h

/-- A word that fits is the word of the slot. -/
theorem part_eq {f : α × α → Fin 3} (h : Parts₃ P xs) (hm : m ∈ xs) {i : Fin 3} {w : List α} (hw : w ∈ P m)
    (hf : Fits P xs f m i w) : part P xs f i m = w := by
  unfold part
  cases e : (P m).find? fun w => decide (Fits P xs f m i w) with
  | none => exact (List.find?_eq_none.mp e w hw (decide_eq_true hf)).elim
  | some v =>
    have hv := List.mem_of_find?_eq_some e
    have fv : Fits P xs f m i v := of_decide_eq_true (List.find?_some (p := fun w => decide (Fits P xs f m i w)) e)
    change v = w
    refine eq_of_says (h.nodup m hm v hv) (h.nodup m hm w hw) (fun x hx => (h.over m hm v hv x hx).1)
      (fun x hx => (h.over m hm w hw x hx).1) fun x hx y hy => ?_
    by_cases s : Sees m (x, y)
    · exact (fv x hx y hy s).trans (hf x hx y hy s).symm
    · have no : ∀ u ∈ P m, says (x, y) u = false := fun u hu => Bool.eq_false_iff.mpr fun a =>
        s ⟨fun e => (h.over m hm u hu _ (says_mem a).1).2 e.symm, fun e => (h.over m hm u hu _ (says_mem a).2).2 e.symm⟩
      rw [no v hv, no w hw]

/-- **The words of the three slots are the triple.** -/
theorem part_perm {f : α × α → Fin 3} (h : Parts₃ P xs) (hf : Assigned P xs f) (hm : m ∈ xs) :
    (([0, 1, 2] : List (Fin 3)).map fun i => part P xs f i m).Perm (P m) := by
  obtain ⟨zs, e, p, fits⟩ := placed h hf hm
  refine (p.symm.map _).trans (.of_eq ?_)
  rw [List.map_map, ← e]
  exact List.map_congr_left fun z hz => part_eq h hm (e ▸ List.mem_map_of_mem hz) (fits z hz)

theorem mem_slots : ∀ i : Fin 3, i ∈ ([0, 1, 2] : List (Fin 3))
  | 0 => .head _
  | 1 => .tail _ (.head _)
  | 2 => .tail _ (.tail _ (.head _))

theorem part_fits {f : α × α → Fin 3} (h : Parts₃ P xs) (hf : Assigned P xs f) (hm : m ∈ xs) (i : Fin 3) :
    part P xs f i m ∈ P m ∧ Fits P xs f m i (part P xs f i m) := by
  obtain ⟨zs, e, p, fits⟩ := placed h hf hm
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (p.mem_iff.mpr (mem_slots i))
  have hw : z.1 ∈ P m := e ▸ List.mem_map_of_mem hz
  rw [part_eq h hm hw (fits z hz)]
  exact ⟨hw, fits z hz⟩

/-! ## Gluing -/

/-- **What a slot wants doesn't depend on the missing field.** -/
theorem want_same {f : α × α → Fin 3} (h : Parts₃ P xs) (hm : m ∈ xs) (hn : n ∈ xs) (sm : Sees m q) (sn : Sees n q)
    (i : Fin 3) : want P f m i q = want P f n i q := by
  unfold want
  rw [most_same h hm hn sm sn, decide_eq_decide.mpr (and_congr_left' (meets_same h hm hn sm sm sn sn))]

/-- **The words of one slot agree.** -/
theorem part_parts {f : α × α → Fin 3} (h : Parts₃ P xs) (hf : Assigned P xs f) (i : Fin 3) :
    Extra.Parts (part P xs f i) xs where
  nodup m hm := h.nodup m hm _ (part_fits h hf hm i).1
  over m hm := h.over m hm _ (part_fits h hf hm i).1
  agree a ha b hb _ := by
    have wa := part_fits h hf ha i
    have wb := part_fits h hf hb i
    have oa := h.over a ha _ wa.1
    have ob := h.over b hb _ wb.1
    refine eq_of_says ((h.nodup a ha _ wa.1).sublist List.filter_sublist) ((h.nodup b hb _ wb.1).sublist List.filter_sublist)
      (fun x hx => (oa x (mem_without.mp hx).1).1) (fun x hx => (ob x (mem_without.mp hx).1).1) fun x hx y hy => ?_
    by_cases sa : Sees a (x, y)
    · by_cases sb : Sees b (x, y)
      · rw [says_without sb, says_without sa, wa.2 x hx y hy sa, wb.2 x hx y hy sb, want_same h ha hb sa sb]
      · rw [Bool.eq_false_iff.mpr fun c => sb ⟨fun e => (mem_without.mp (says_mem c).1).2 e.symm,
          fun e => (mem_without.mp (says_mem c).2).2 e.symm⟩, Bool.eq_false_iff.mpr fun c => sb
          ⟨fun e => (ob _ (mem_without.mp (says_mem c).1).1).2 e.symm,
            fun e => (ob _ (mem_without.mp (says_mem c).2).1).2 e.symm⟩]
    · rw [Bool.eq_false_iff.mpr fun c => sa ⟨fun e => (oa _ (mem_without.mp (says_mem c).1).1).2 e.symm,
        fun e => (oa _ (mem_without.mp (says_mem c).2).1).2 e.symm⟩, Bool.eq_false_iff.mpr fun c => sa
        ⟨fun e => (mem_without.mp (says_mem c).1).2 e.symm, fun e => (mem_without.mp (says_mem c).2).2 e.symm⟩]

/-- **The three words have the given triples**, with four fields or more. -/
theorem glue₃_fits {f : α × α → Fin 3} (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (h : Parts₃ P xs) (hf : Assigned P xs f) :
    ∀ m ∈ xs, ((glue₃ P xs f).map (without m)).Perm (P m) := fun m hm => by
  refine List.Perm.trans (.of_eq ?_) (part_perm h hf hm)
  unfold glue₃
  rw [List.map_map]
  exact List.map_congr_left fun i _ => Extra.glue_fits hn h₄ (part_parts h hf i) m hm

/-- They are ordered subsets of the fields. -/
theorem glue₃_nodup {f : α × α → Fin 3} (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (h : Parts₃ P xs) (hf : Assigned P xs f) :
    (glue₃ P xs f).length = 3 ∧ ∀ w ∈ glue₃ P xs f, w.Nodup ∧ ∀ x ∈ w, x ∈ xs :=
  ⟨rfl, fun w hw => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact Extra.glue_nodup hn h₄ (part_parts h hf i)⟩

/-! ## The converse -/

/-- **The triples of three words**, in any order. -/
structure Glued₃ (us : List (List α)) (P : α → List (List α)) (xs : List α) : Prop where
  three : us.length = 3
  nodup : ∀ w ∈ us, w.Nodup
  over : ∀ w ∈ us, ∀ x ∈ w, x ∈ xs
  fits : ∀ m ∈ xs, (us.map (without m)).Perm (P m)

theorem Glued₃.parts {us : List (List α)} (h : Glued₃ us P xs) : Parts₃ P xs where
  three m hm := (h.fits m hm).length_eq ▸ (List.length_map ..).trans h.three
  nodup m hm w hw := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ((h.fits m hm).mem_iff.mpr hw)
    exact (h.nodup u hu).sublist List.filter_sublist
  over m hm w hw x hx := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ((h.fits m hm).mem_iff.mpr hw)
    exact ⟨h.over u hu x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  agree i hi j hj _ := by
    refine (((h.fits i hi).symm.map _).trans (.of_eq ?_)).trans ((h.fits j hj).map _)
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun w _ => Extra.without_comm j i w

/-- The place of the odd word among the three. -/
def slotOf (us : List (List α)) (q : α × α) : Fin 3 :=
  match us with
  | u :: v :: _ => if odd us q u then 0 else if odd us q v then 1 else 2
  | _ => 0

theorem slotOf_iff {us : List (List α)} (h₃ : us.length = 3) (hq : Meets us q q) (hr : Meets us r r) :
    Meets us q r ↔ slotOf us q = slotOf us r := by
  match us, h₃ with
  | [u, v, w], h₃ =>
    have cq := odd_count h₃ q
    have cr := odd_count h₃ r
    rw [meets_count] at hq hr ⊢
    change _ ↔ (if odd [u, v, w] q u then 0 else if odd [u, v, w] q v then 1 else 2 : Fin 3) =
      if odd [u, v, w] r u then 0 else if odd [u, v, w] r v then 1 else 2
    generalize hoq : odd [u, v, w] q = a at *
    generalize hor : odd [u, v, w] r = b at *
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.countP_nil] at cq cr hq hr ⊢
    revert cq cr hq hr
    generalize a u = a₁, a v = a₂, a w = a₃, b u = b₁, b v = b₂, b w = b₃
    revert a₁ a₂ a₃ b₁ b₂ b₃
    decide

/-- **Three words give an assignment.** -/
theorem Glued₃.assigned {us : List (List α)} (h : Glued₃ us P xs) : Assigned P xs (slotOf us) := by
  intro m hm q r sq sr hq hr
  have most_eq : ∀ {q}, Sees m q → most (P m) q = most us q := fun {q} s => by
    unfold most
    rw [← (h.fits m hm).countP_eq, List.countP_map, show says q ∘ without m = says q from funext (says_without s)]
  have tr : ∀ {q r}, Sees m q → Sees m r → (Meets (P m) q r ↔ Meets us q r) := fun {q r} sq sr => by
    rw [meets_count, meets_count, ← (h.fits m hm).countP_eq, List.countP_map]
    unfold odd
    rw [most_eq sq, most_eq sr]
    refine iff_of_eq (congrArg (0 < List.countP · us) (funext fun w => ?_))
    rw [Function.comp_apply, says_without sq, says_without sr]
  rw [tr sq sr]
  exact slotOf_iff h.three ((tr sq sq).mp hq) ((tr sr sr).mp hr)

/-- **Triples come from three words exactly if they agree and there is an assignment.** -/
theorem glued_iff (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) :
    (∃ us, Glued₃ us P xs) ↔ Parts₃ P xs ∧ ∃ f, Assigned P xs f :=
  ⟨fun ⟨us, h⟩ => ⟨h.parts, slotOf us, h.assigned⟩, fun ⟨h, f, hf⟩ => ⟨glue₃ P xs f, rfl,
    fun w hw => ((glue₃_nodup hn h₄ h hf).2 w hw).1, fun w hw => ((glue₃_nodup hn h₄ h hf).2 w hw).2, glue₃_fits hn h₄ h hf⟩⟩

end Cleap.Trace.Obs.FieldsEnv.ThreeExtra
