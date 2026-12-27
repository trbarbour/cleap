import Cleap.Bridge.REP87Settle

/-!
# Cleap.Bridge.REP103Shared: nine tests where a piece has a choice at the place of the environment's (step REP103)

Brief REP103 of the work packages after #976 (#1017); doc/DESIGN.md D24, D33, Q22. Step REP87 left one case open: `x₁`
settles `x₂`, and a piece tosses at the place where `x₂` begins. A client sees places only, so the toss can pass for the
beginning of `x₂`. This module lets the places collide and compares ends alone.

* `pairs`: a sum over the values of both fields after a state. What `y12` shows fixes it (`pairs_rest`).
* **`Wide`**: ends after `x₂` that look like the fields from the start are at least as many as the runs of `x₂`, for
  each value. Nothing is said about places.
* `enough`, `fewer_ends`: then the count of step REP87 holds without its condition on places.
* **`nine_wide`**: so the nine tests give `y` and `2y`.
* **`wide_once`**: it is so if `x₂` begins with one choice and is then known. **`wide_even`**: or if runs of `x₂` with
  the same value leave equally many ways to read `x₁`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P P' : Pc}

/-! ## Sums over the values of both fields -/

theorem sum_add {β : Type} (f g : β → Nat) (t : Tr β) : t.sum (fun x => f x + g x) = t.sum f + t.sum g := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ h₁ h₂ =>
    show _ + _ = (_ + _) + (_ + _)
    rw [h₁, h₂]; exact Nat.add_add_add_comm ..

theorem sum_mul {β : Type} (f : β → Nat) (k : Nat) (t : Tr β) : t.sum (fun x => f x * k) = t.sum f * k := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ h₁ h₂ =>
    show _ + _ = (_ + _) * k
    rw [h₁, h₂, Nat.add_mul]

/-- The sum of `g` over the values of `x₁` and then of `x₂`. -/
def pairs (W : World S) (g : Bool → Bool → Nat) (s : S) : Nat :=
  (W.ask false s).sum fun z => (W.ask true z.2).sum fun w => g z.1 w.1

variable {g : Bool → Bool → Nat} {v w : Bool}

/-- What `y12` shows after an end fixes the sum. -/
theorem pairs_rest (g : Bool → Bool → Nat) (x : Bool × S) :
    ((rest W x).sum fun | [_, v, w] => g v w | _ => 0) = pairs W g x.2 := by
  unfold rest pairs
  rw [sum_map, sum_bind]
  exact sum_congr fun z _ => sum_map _ _ _

theorem pairs_same {x : Bool × S} {D : Tr (Bool × S)} (c : rest W x = D.bind (rest W)) (g : Bool → Bool → Nat) :
    pairs W g x.2 = D.sum fun y => pairs W g y.2 := by
  rw [← pairs_rest, c, sum_bind]
  exact sum_congr fun y _ => pairs_rest g y

theorem pairs_kn (h : Kn W true w s) : pairs W g s = (W.ask false s).sum fun z => g z.1 w :=
  sum_congr fun _ hz => (h.keep hz).sum

/-- `x₂` may as well be read first. -/
theorem pairs_swap (g : Bool → Bool → Nat) (s : S) : ((W.ask true s).sum fun t => pairs W g t.2) = pairs W g s := by
  have both : ∀ {v w s}, Kn W false v s → Kn W true w s → pairs W g s = g v w := fun h h' => by
    rw [pairs_kn h', h.sum]
  have sw := W.swap true s (pairs W g) fun h h' k k' => (both h' h).trans (both k' k).symm
  refine Eq.trans (sum_congr fun t ht => ?_) (sw.trans (sum_congr fun z hz => sum_congr fun w hw => ?_))
  · rw [pairs_kn (kn_of_mem ht)]
    exact sum_congr fun z hz => (both (kn_of_mem hz) ((kn_of_mem ht).keep hz)).symm
  · exact both ((kn_of_mem hz).keep hw) (kn_of_mem hw)

/-! ## The number of runs after the ends -/

/-- The number of own runs without `x₁`, for each value that `x₂` can show. -/
def last (W : World S) (R : Pc) (s : S) : Nat := (W.ask true s).sum fun w => skip false w.1 R

theorem last_cnt (R : Pc) (x : Bool × S) :
    last W R x.2 = cnt W false x * skip false false R + cnt W true x * skip false true R := by
  unfold last cnt
  rw [← sum_mul, ← sum_mul, ← sum_add]
  refine sum_congr fun z _ => ?_
  cases z.1
  · show _ = 1 * _ + 0 * _; omega
  · show _ = 0 * _ + 1 * _; omega

/-- `size_run` for ends that know `x₂`, summed up. -/
theorem size_ends (R : Pc) {D : Tr (Bool × S)} (k : ∀ y, D.Mem y → Knows W true y.2) :
    (D.sum fun y => (run W R y.2).size) + (D.sum fun y => pairs W (fun _ w => skip false w R) y.2) =
      (D.sum fun y => last W R y.2) + D.sum fun y => pairs W (fun v w => full (vals false v w) R) y.2 := by
  rw [← sum_add, ← sum_add]
  refine sum_congr fun y hy => ?_
  obtain ⟨w, h⟩ := k y hy
  have e : ((W.ask false y.2).sum fun _ => skip false w R) = skip false w R * (W.ask false y.2).size := by
    rw [Nat.mul_comm]
    exact Eq.trans (sum_congr fun _ _ => (Nat.one_mul _).symm) (sum_mul (fun _ => 1) _ _)
  rw [pairs_kn h, pairs_kn h, e, show last W R y.2 = _ from h.sum]
  exact size_run h

/-- **Enough ends**: if for each value of `x₂` the tree `D` has as many ends as `x₂` has runs, then the piece has as
many runs after `D` as after `x₂`. -/
theorem enough {x : Bool × S} (R : Pc) {D : Tr (Bool × S)} (k : ∀ y, D.Mem y → Knows W true y.2)
    (c : rest W x = D.bind (rest W)) (h : ∀ w, cnt W w x ≤ D.sum (cnt W w)) :
    ways W x.2 R ≤ D.sum fun y => (run W R y.2).size := by
  have a := size_ends R k
  have b := size_ends (W := W) R (D := W.ask true x.2) fun y hy => ⟨_, kn_of_mem hy⟩
  rw [pairs_swap, pairs_swap] at b
  rw [← pairs_same c, ← pairs_same c] at a
  have l : ((W.ask true x.2).sum fun y => last W R y.2) ≤ D.sum fun y => last W R y.2 := by
    rw [show ((W.ask true x.2).sum fun y => last W R y.2) = last W R x.2 from
      sum_congr fun y hy => (kn_of_mem hy).sum, last_cnt, sum_congr fun y _ => last_cnt R y, sum_add, sum_mul, sum_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (h false)) (Nat.mul_le_mul_right _ (h true))
  rw [← ways_swap]
  omega

/-- As `fewer` of step REP87, from the ends alone. -/
theorem fewer_ends {b : Bool} (hn : ¬ Knows W true s) (hb : (run W R s).Mem (b, s)) {D : Tr (Bool × S)}
    (k : ∀ y, D.Mem y → Knows W true y.2) (c : rest W (b, s) = D.bind (rest W))
    (r : rerun W R (b, s) = D.bind (rerun W R')) (h : ∀ w, cnt W w (b, s) ≤ D.sum (cnt W w)) :
    ways W s R' < ways W s R := by
  have e : (run W R s).size = D.sum fun y => (run W R' y.2).size := by
    have := congrArg size r
    unfold size at this
    rw [sum_bind] at this
    exact size_rerun.symm.trans (this.trans (sum_congr fun _ _ => size_rerun))
  refine Nat.lt_of_le_of_lt (Nat.le_trans (enough R' k c h) (Nat.le_of_eq e.symm))
    (Nat.lt_of_le_of_ne (sum_le fun x _ => size_pos _) fun same => ?_)
  have := eq_of_sum (fun x _ => size_pos (W.ask true x.2)) same (b, s) hb
  exact hn (knows_of_size (Nat.le_of_eq this.symm))

/-! ## The condition -/

/-- An end that knows `x₂` is where a run of `x₂` ends, or it knows both fields. -/
def Past (W : World S) (s t : S) : Prop :=
  Knows W true t ∧ (Knows W false t ∨ ∃ y, (W.ask true s).Mem y ∧ y.2 = t)

/-- **Ends after `x₂` that look like the fields from the start are, for each value, at least as many as the runs of
`x₂`.** -/
def Wide (W : World S) (s : S) : Prop := ∀ (b : Bool) (D : Tr (Bool × S)), (∀ y, D.Mem y → Past W s y.2) → 2 ≤ D.size →
  rest W (b, s) = D.bind (rest W) → ∀ w, cnt W w (b, s) ≤ D.sum (cnt W w)

/-- `x₂` needs a choice at the start and none after `x₁`: the case that step REP80 leaves. -/
structure Late (W : World S) (s : S) : Prop where
  wait : ¬ Knows W true s
  settle : ∀ t, (W.ask false s).Mem t → Knows W true t.2

theorem past_of (hn : ¬ Knows W true s) {x : Bool × S} (hx : (run W P s).Mem x) (k : Knows W true x.2) :
    Past W s x.2 := by
  refine ⟨k, ?_⟩
  by_cases h : Knows W false x.2
  · exact .inl h
  · rcases skip_of hx h with ⟨e, _⟩ | ⟨y, hy, e, _⟩
    · exact (hn (e ▸ k)).elim
    · exact .inr ⟨y, hy, e⟩

theorem size_pairs (x : Bool × S) : (rest W x).size = pairs W (fun _ _ => 1) x.2 := by
  unfold rest pairs
  rw [size_map]
  exact (sum_bind _ _ _).trans (sum_congr fun z _ => size_map _ _)

theorem pairs_pos (s : S) : 1 ≤ pairs W (fun _ _ => 1) s :=
  Nat.le_trans (W.ask false s).size_pos (sum_le fun z _ => (W.ask true z.2).size_pos)

/-- After `x₂` a client sees less of the fields than at the start. -/
theorem less_after (hn : ¬ Knows W true s) {t : S} (h : Past W s t) :
    pairs W (fun _ _ => 1) t < pairs W (fun _ _ => 1) s := by
  have two := two_of_not hn
  rw [← pairs_swap (s := s)]
  obtain ⟨⟨w, k⟩, ⟨v, k'⟩ | ⟨y, hy, rfl⟩⟩ := h
  · rw [pairs_kn k, k'.sum]
    exact Nat.lt_of_lt_of_le two (sum_le fun y _ => pairs_pos y.2)
  · exact lt_sum (f := fun y => pairs W (fun _ _ => 1) y.2) (fun y => pairs_pos y.2) two hy

/-- An end that doesn't know `x₂` is at the start. -/
theorem Late.start (l : Late W s) {x : Bool × S} (hx : (run W P s).Mem x) (h : ¬ Knows W true x.2) : x.2 = s := by
  rcases skip_of hx h with ⟨e, _⟩ | ⟨y, hy, e, _⟩
  · exact e
  · exact (h (e ▸ l.settle y hy)).elim

/-! ## Comparing the results from the start -/

variable {B : Prop}

/-- **One part always reads `x₂`.** The other one may end at the start, but then its piece has more runs after `x₂`.
The tosses may be anywhere. -/
theorem mix (l : Late W s) (hw : Wide W s) (hR : Loc W s R R' R R') (h : Loc W s R R' P P') : ∀ {D D' : Tr (Bool × S)},
    (∀ x, D.Mem x → (run W P s).Mem x) → (∀ x, D'.Mem x → (run W P' s).Mem x ∧ Knows W true x.2) →
    D.bind (rest W) = D'.bind (rest W) → D.bind (rerun W R) = D'.bind (rerun W R') →
    ParE W (skip false · R) (skip false · R') (ways W s R' < ways W s R) B D D' ∧
      (¬ ways W s R' < ways W s R → ∀ x, D.Mem x → Knows W true x.2) := by
  have past : ∀ {x : Bool × S}, (run W P' s).Mem x ∧ Knows W true x.2 → Past W s x.2 :=
    fun hx => past_of l.wait hx.1 hx.2
  have size_ : ∀ {x x' : Bool × S} {D : Tr (Bool × S)}, D.bind (rest W) = rest W x' → D.Mem x →
      pairs W (fun _ _ => 1) x.2 ≤ pairs W (fun _ _ => 1) x'.2 := by
    intro x x' D c hx
    rw [← size_pairs x', ← c, show (D.bind (rest W)).size = _ from sum_bind _ _ _]
    refine Nat.le_trans (Nat.le_of_eq (size_pairs x).symm) ?_
    clear c
    induction D with
    | leaf _ => cases hx; exact Nat.le_refl _
    | node _ _ _ h₁ h₂ =>
      exact hx.elim (fun hx => Nat.le_trans (h₁ hx) (Nat.le_add_right ..))
        fun hx => Nat.le_trans (h₂ hx) (Nat.le_add_left ..)
  intro D
  induction D with
  | leaf x =>
    intro D' k k' c r
    by_cases kx : Knows W true x.2
    · exact ⟨.of (par₂ hR h (fun y hy => by cases hy; exact ⟨k x rfl, kx⟩) k' c r), fun _ y hy => by cases hy; exact kx⟩
    obtain ⟨b, t⟩ := x
    have e : s = t := (l.start (k _ rfl) kx).symm
    subst e
    match D' with
    | .leaf x' =>
      have a : pairs W (fun _ _ => 1) s ≤ _ := size_ (D := .leaf (b, s)) c rfl
      exact absurd (less_after l.wait (past (k' x' rfl))) (Nat.not_lt.mpr a)
    | .node p u u' =>
      have n := hw b _ (fun y hy => past (k' y hy)) (size_node p u u') c
      have a := fewer_ends l.wait (h.sub (k _ rfl)) (fun y hy => (k' y hy).2) c r n
      exact ⟨.inr ⟨a, n⟩, fun no => (no a).elim⟩
  | node p u u' h₁ h₂ =>
    intro D' k k' c r
    match D' with
    | .leaf x' =>
      have all : ∀ x, (Tr.node p u u').Mem x → Knows W true x.2 := fun x hx => by
        by_cases kx : Knows W true x.2
        · exact kx
        have a := size_ c hx
        rw [l.start (k x hx) kx] at a
        exact absurd (less_after l.wait (past (k' x' rfl))) (Nat.not_lt.mpr a)
      exact ⟨.of (par₂ hR h (fun x hx => ⟨k x hx, all x hx⟩) k' c r), fun _ => all⟩
    | .node _ _ _ =>
      injection c with e c₁ c₂
      injection r with _ r₁ r₂
      obtain ⟨a, a'⟩ := h₁ (fun x hx => k x (.inl hx)) (fun x hx => k' x (.inl hx)) c₁ r₁
      obtain ⟨b, b'⟩ := h₂ (fun x hx => k x (.inr hx)) (fun x hx => k' x (.inr hx)) c₂ r₂
      exact ⟨⟨e, a, b⟩, fun no x hx => hx.elim (a' no x) (b' no x)⟩

theorem mix_ask (l : Late W s) (hw : Wide W s) (hR : Loc W s R R' R R') {A A' : Pc}
    (h : Loc W s R R' P (.ask true A A')) :
    ParE W (skip false · R) (skip false · R') (ways W s R' < ways W s R) B (run W P s) (run W (.ask true A A') s) ∧
      (¬ ways W s R' < ways W s R → ∀ x, (run W P s).Mem x → Knows W true x.2) :=
  mix l hw hR h (fun _ => id) (fun x hx => ⟨hx, asks true A A' s x hx⟩) h.rests h.reruns

/-- As `parE` of step REP87, with places that may collide. -/
theorem parW (l : Late W s) (hw : Wide W s) (hR : Loc W s R R' R R') : ∀ {P P' : Pc}, Loc W s R R' P P' →
    ParE W (skip false · R) (skip false · R') (ways W s R' < ways W s R) (ways W s R < ways W s R')
      (run W P s) (run W P' s) := by
  have first : ∀ {P P' : Pc}, Loc W s R R' P P' → (∀ x, (run W P s).Mem x → Knows W false x.2) →
      Par W (skip false · R) (skip false · R') (run W P s) (run W P' s) := fun h k =>
    par₁ hR h (fun x hx => ⟨hx, k x hx⟩) (fun x hx => ⟨hx, know₁ hR h k x hx⟩) h.rests h.reruns
  have first' : ∀ {P P' : Pc}, Loc W s R R' P P' → (∀ x, (run W P' s).Mem x → Knows W false x.2) →
      Par W (skip false · R) (skip false · R') (run W P s) (run W P' s) := fun h k =>
    first h (know₁ hR.symm h.symm k)
  intro P
  induction P with
  | done b =>
    intro P' h
    match P', h with
    | .done _, h => exact ⟨both_done h, rfl⟩
    | .toss _ _ _, h => exact (not_done h).elim
    | .ask false A B, h => exact .of (first' h (asks false A B s))
    | .ask true A B, h => exact (mix_ask l hw hR h).1
  | toss p A B hA hB =>
    intro P' h
    match P', h with
    | .done _, h => exact (not_done h.symm).elim
    | .toss _ _ _, h => exact ⟨h.toss.1, hA h.toss.2.1, hB h.toss.2.2⟩
    | .ask false A B, h => exact .of (first' h (asks false A B s))
    | .ask true A B, h => exact (mix_ask l hw hR h).1
  | ask f A B _ _ =>
    intro P' h
    cases f
    · exact .of (first h (asks false A B s))
    · exact (mix_ask l hw hR.symm h.symm).1.symm

theorem result_wide (l : Late W s) (hw : Wide W s) (hR : Loc W s R R' R R') :
    Rel (Like₂ W) (run W R s) (run W R' s) ∧ ways W s R = ways W s R' := by
  have p := parW l hw hR hR
  have q := p.symm
  have up : ¬ ways W s R < ways W s R' → ways W s R ≤ ways W s R' := fun n => by
    rw [ways_cnt, ways_cnt]
    exact Nat.add_le_add (p.ways_le hR n false) (p.ways_le hR n true)
  have down : ¬ ways W s R' < ways W s R → ways W s R' ≤ ways W s R := fun n => by
    rw [ways_cnt, ways_cnt]
    exact Nat.add_le_add (q.ways_le hR.symm n false) (q.ways_le hR.symm n true)
  have a : ¬ ways W s R' < ways W s R := fun a => absurd (up (Nat.not_lt.mpr (Nat.le_of_lt a))) (Nat.not_le.mpr a)
  have b : ¬ ways W s R < ways W s R' := fun b => absurd (down (Nat.not_lt.mpr (Nat.le_of_lt b))) (Nat.not_le.mpr b)
  exact ⟨rel_of_par (p.par a b) fun w => Nat.le_antisymm (p.ways_le hR b w) (q.ways_le hR.symm a w),
    Nat.le_antisymm (Nat.not_lt.mp a) (Nat.not_lt.mp b)⟩

/-- **After `x₂`**: the results of the whole pieces agree, or those of the parts. -/
theorem after_wide (l : Late W s) (hw : Wide W s) (r : Rel (Like₂ W) (run W R s) (run W R' s))
    (e : ways W s R = ways W s R') (hR : Loc W s R R' R R') {t : Bool × S} (ht : (W.ask true s).Mem t) :
    ∀ {P P' : Pc}, Loc W s R R' P P' →
      res (run W R t.2) = res (run W R' t.2) ∨ res (run W P t.2) = res (run W P' t.2) := by
  have ask_ : ∀ {P A B : Pc}, Loc W s R R' P (.ask true A B) →
      res (run W R t.2) = res (run W R' t.2) ∨ res (run W P t.2) = res (run W (.ask true A B) t.2) := fun {_ A B} h =>
    after_both r hR ht h ((mix_ask (B := False) l hw hR h).2 (Nat.not_lt.mpr (Nat.le_of_eq e))) (asks true A B s)
  have ask_' : ∀ {P' A B : Pc}, Loc W s R R' (.ask true A B) P' →
      res (run W R t.2) = res (run W R' t.2) ∨ res (run W (.ask true A B) t.2) = res (run W P' t.2) := fun {_ A B} h =>
    after_both r hR ht h (asks true A B s)
      ((mix_ask (B := False) l hw hR.symm h.symm).2 (Nat.not_lt.mpr (Nat.le_of_eq e.symm)))
  intro P
  induction P with
  | done b =>
    intro P' h
    match P', h with
    | .done _, h => exact .inr (congrArg Tr.leaf (both_done h))
    | .toss _ _ _, h => exact (not_done h).elim
    | .ask false A B, h => exact .inr (after_first hR.symm ht h.symm (asks false A B)).symm
    | .ask true A B, h => exact ask_ h
  | toss p A B hA hB =>
    intro P' h
    match P', h with
    | .done _, h => exact (not_done h.symm).elim
    | .toss _ _ _, h =>
      rcases hA h.toss.2.1 with a | a
      · exact .inl a
      rcases hB h.toss.2.2 with b | b
      · exact .inl b
      · refine .inr ?_
        show Tr.node _ _ _ = Tr.node _ _ _
        rw [h.toss.1]
        exact both₂ _ a b
    | .ask false A B, h => exact .inr (after_first hR.symm ht h.symm (asks false A B)).symm
    | .ask true A B, h => exact ask_ h
  | ask f A B _ _ =>
    intro P' h
    cases f
    · exact .inr (after_first hR ht h (asks false A B))
    · exact ask_' h

/-- **The nine tests give `y` and `2y`, wherever the pieces toss, if the environment is `Wide`.** -/
theorem nine_wide (l : Late W s) (hw : Wide W s) (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) :
    Gives W R R' s := by
  have hR := loc_of_nine h
  obtain ⟨r, e⟩ := result_wide l hw hR
  exact gives_of (r.bind fun _ _ _ _ e => congrArg _ e.1) fun t ht => (after_wide l hw r e hR ht hR).elim id id

/-! ## Two kinds of environments -/

/-- The ways to read both fields that show the value `w` of `x₂`. -/
def with₂ (W : World S) (w : Bool) : S → Nat := pairs W fun _ w' => cond (w' == w) 1 0

theorem with_kn {y : Bool × S} (h : Knows W true y.2) (w : Bool) :
    with₂ W w y.2 = cnt W w y * (W.ask false y.2).size := by
  obtain ⟨v, h⟩ := h
  unfold with₂ cnt
  rw [pairs_kn h, h.sum, Nat.mul_comm]
  show _ = _ * cond (v == w) 1 0
  exact Eq.trans (sum_congr fun _ _ => (Nat.one_mul _).symm) (sum_mul (fun _ => 1) _ _)

/-- The same from the start, by the runs of `x₂`. -/
theorem with_start (w : Bool) : with₂ W w s = (W.ask true s).sum fun t => cnt W w t * (W.ask false t.2).size :=
  (pairs_swap _ s).symm.trans (sum_congr fun _ ht => with_kn ⟨_, kn_of_mem ht⟩ w)

theorem cnt_start_sum (b w : Bool) : cnt W w (b, s) = (W.ask true s).sum (cnt W w) :=
  sum_congr fun _ hz => (Kn.sum (f := fun z => cond (z.1 == w) 1 0) (kn_of_mem hz)).symm

theorem cnt_two {D : Tr (Bool × S)} (k : ∀ y, D.Mem y → Knows W true y.2) (w : Bool) :
    D.size = D.sum (cnt W w) + D.sum (cnt W (!w)) := by
  rw [← sum_add]
  refine sum_congr fun y hy => ?_
  obtain ⟨v, h⟩ := k y hy
  unfold cnt
  rw [h.sum, h.sum]
  cases v <;> cases w <;> rfl

/-- There is an end with a value of `x₂` exactly if a client can see this value. -/
theorem none_iff {D : Tr (Bool × S)} (w : Bool) :
    D.sum (cnt W w) = 0 ↔ (D.sum fun y => cnt W w y * (W.ask false y.2).size) = 0 := by
  induction D with
  | leaf y =>
    show _ = 0 ↔ _ * _ = 0
    have := size_pos (W.ask false y.2)
    rw [Nat.mul_eq_zero]
    exact ⟨.inl, fun h => h.elim id fun h => by omega⟩
  | node _ _ _ h₁ h₂ =>
    show _ + _ = 0 ↔ _ + _ = 0
    rw [Nat.add_eq_zero_iff, Nat.add_eq_zero_iff, h₁, h₂]

theorem with_ends {b : Bool} {D : Tr (Bool × S)} (k : ∀ y, D.Mem y → Knows W true y.2)
    (c : rest W (b, s) = D.bind (rest W)) (w : Bool) :
    ((W.ask true s).sum fun t => cnt W w t * (W.ask false t.2).size) =
      D.sum fun y => cnt W w y * (W.ask false y.2).size :=
  (with_start w).symm.trans ((pairs_same c _).trans (sum_congr fun y hy => with_kn (k y hy) w))

/-- **`x₂` begins with one choice at most, and is then known.** -/
theorem wide_once (h : (W.ask true s).size ≤ 2) : Wide W s := by
  intro b D k two c w
  have k := fun y hy => (k y hy).1
  have same : ∀ w, (W.ask true s).sum (cnt W w) = 0 ↔ D.sum (cnt W w) = 0 := fun w => by
    rw [none_iff, none_iff, with_ends k c]
  rw [cnt_start_sum]
  have a := cnt_two (W := W) (D := W.ask true s) (fun y hy => ⟨_, kn_of_mem hy⟩) w
  have a' := cnt_two k w
  have e := (same w).mpr
  have e' := (same (!w)).mp
  rcases Nat.eq_zero_or_pos (D.sum (cnt W w)) with z | z
  · rw [e z]; exact Nat.zero_le _
  rcases Nat.eq_zero_or_pos ((W.ask true s).sum (cnt W (!w))) with z' | z'
  · have := e' z'
    omega
  · omega

/-- **Runs of `x₂` with the same value leave equally many ways to read `x₁`.** -/
theorem wide_even (h : ∀ t t', (W.ask true s).Mem t → (W.ask true s).Mem t' → t.1 = t'.1 →
    (W.ask false t.2).size = (W.ask false t'.2).size) : Wide W s := by
  intro b D k _ c w
  rw [cnt_start_sum]
  rcases all_or (fun t => ¬ t.1 = w) (W.ask true s) with none | ⟨t, ht, hv⟩
  · rw [zero_sum fun t ht => cnt_other (kn_of_mem ht) (none t ht)]
    exact Nat.zero_le _
  have hv : t.1 = w := Decidable.of_not_not hv
  have e := with_ends (fun y hy => (k y hy).1) c w
  have l : ((W.ask true s).sum fun t => cnt W w t * (W.ask false t.2).size) =
      (W.ask true s).sum (cnt W w) * (W.ask false t.2).size := by
    rw [← sum_mul]
    refine sum_congr fun u hu => ?_
    by_cases hu' : u.1 = w
    · rw [h u t hu ht (hu'.trans hv.symm)]
    · rw [cnt_other (kn_of_mem hu) hu', Nat.zero_mul, Nat.zero_mul]
  have r : (D.sum fun y => cnt W w y * (W.ask false y.2).size) ≤ D.sum (cnt W w) * (W.ask false t.2).size := by
    rw [← sum_mul]
    refine sum_le fun y hy => ?_
    obtain ⟨⟨v, ky⟩, p⟩ := k y hy
    by_cases hv' : v = w
    · refine Nat.mul_le_mul_left _ ?_
      rcases p with p | ⟨u, hu, e⟩
      · rw [p.size]; exact size_pos _
      · have : u.1 = v := (kn_of_mem hu).unique (e ▸ ky)
        rw [← e, h u t hu ht (this.trans (hv'.trans hv.symm))]
        exact Nat.le_refl _
    · rw [cnt_other ky hv', Nat.zero_mul]
      exact Nat.zero_le _
  rw [l] at e
  exact Nat.le_of_mul_le_mul_right (e ▸ r) (size_pos _)

end Cleap.Trace.Obs.FieldsEnv.Nine
