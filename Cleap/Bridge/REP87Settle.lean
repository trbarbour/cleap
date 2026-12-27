import Cleap.Bridge.REP80Nine

/-!
# Cleap.Bridge.REP87Settle: nine tests where the first field settles the second one (step REP87)

Brief REP87 of the work packages after #928 (#976); doc/DESIGN.md D24, D33, Q22. Step REP80 shows that nine tests give
`y` and `2y` unless `x₂` waits at the start and never after a run of `x₁`. This module treats two such cases, on trees.

* **`nine_mutual`**: neither field is known at the start, and either one settles the other (`Mutual`).
* **`nine_fresh`**: `x₂` begins with a choice at a place where the two pieces have no toss (`Fresh`).
* `Mutual.stop`, `fewer`: the two counts. If one piece ends where the other one goes on, then it has fewer runs than
  ways to run it after a field, but the tests `1y` and `yy` make the numbers equal, or make both pieces have fewer.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P P' : Pc}

/-! ## The number of runs after the second field -/

/-- Anything before a run gives at least as many runs. -/
theorem size_after (R : Pc) : ∀ (P : Pc) (s : S), (run W R s).size ≤ (run W P s).sum fun x => (run W R x.2).size := by
  intro P
  induction P with
  | done b => exact fun s => Nat.le_refl _
  | toss p A B hA _ => exact fun s => Nat.le_trans (hA s) (Nat.le_add_right ..)
  | ask l A B hA hB =>
    intro s
    rw [sum_ask]
    have swap : ((W.ask l s).sum fun t => (run W R t.2).size) = (run W R s).sum fun x => (W.ask l x.2).size :=
      run_swap (F := fun _ => 1) fun _ _ _ _ => rfl
    refine Nat.le_trans (Nat.le_trans (sum_le fun x _ => size_pos (W.ask l x.2)) (Nat.le_of_eq swap.symm)) ?_
    refine sum_le fun y _ => ?_
    cases y.1
    · exact hA y.2
    · exact hB y.2

/-- The number of ways to read `x₂` and then run the piece. -/
def ways (W : World S) (s : S) (R : Pc) : Nat := (run W R s).sum fun x => (W.ask true x.2).size

theorem ways_swap (R : Pc) : ((W.ask true s).sum fun t => (run W R t.2).size) = ways W s R :=
  run_swap (F := fun _ => 1) fun _ _ _ _ => rfl

/-- Each way ends with one value of `x₂`. -/
theorem ways_cnt (R : Pc) : ways W s R = (run W R s).sum (cnt W false) + (run W R s).sum (cnt W true) := by
  have add : ∀ {β : Type} (f g : β → Nat) (t : Tr β), t.sum (fun x => f x + g x) = t.sum f + t.sum g := by
    intro β f g t
    induction t with
    | leaf _ => rfl
    | node _ _ _ h₁ h₂ =>
      show _ + _ = (_ + _) + (_ + _)
      rw [h₁, h₂]; exact Nat.add_add_add_comm ..
  rw [← add]
  refine sum_congr fun x _ => ?_
  unfold cnt
  rw [← add]
  exact sum_congr fun z _ => by cases z.1 <;> rfl

/-- **A part that ends at the start, while the other one goes on and reads `x₂`**: then the other piece has fewer ways
to run after `x₂`. -/
theorem fewer {b : Bool} (hn : ¬ Knows W true s) (h : Loc W s R R' (.done b) P')
    (k : ∀ x, (run W P' s).Mem x → Knows W true x.2) : ways W s R' < ways W s R := by
  have e : (run W R s).size = (run W P' s).sum fun x => (run W R' x.2).size := by
    have := congrArg size h.reruns
    unfold size at this
    rw [sum_bind, sum_bind] at this
    exact size_rerun.symm.trans (this.trans (sum_congr fun _ _ => size_rerun))
  have low : ways W s R' ≤ (run W R s).size := by
    rw [e, ← ways_swap]
    refine Nat.le_trans (sum_le fun t _ => size_after R' P' t.2) (Nat.le_of_eq ?_)
    refine (run_swap (byValue_size R')).trans (sum_congr fun x hx => ?_)
    obtain ⟨v, kx⟩ := k x hx
    exact kx.sum
  refine Nat.lt_of_le_of_lt low (Nat.lt_of_le_of_ne (sum_le fun x _ => size_pos _) fun same => ?_)
  have := eq_of_sum (fun x _ => size_pos (W.ask true x.2)) same (b, s) (h.sub (show (run W (.done b) s).Mem _ from rfl))
  exact hn (knows_of_size (Nat.le_of_eq this.symm))

/-- For each value of `x₂` there are at least as many ways to run a part and then read `x₂` as there are to read it. -/
theorem cnt_start (b w : Bool) (P : Pc) : cnt W w (b, s) ≤ (run W P s).sum (cnt W w) := by
  rw [cnt_swap]
  refine sum_le fun t _ => ?_
  show cond (t.1 == w) 1 0 ≤ _
  cases t.1 == w
  · exact Nat.le_refl 0
  · exact size_pos _

/-! ## Comparing the results from the start -/

/-- As `Par`, and one side may end earlier with at most as many ways to read `x₂`: `A` holds if it is the first side,
and `B` if it is the second one. -/
def ParE (W : World S) (U U' : Bool → Nat) (A B : Prop) : Tr (Bool × S) → Tr (Bool × S) → Prop
  | .leaf x, .leaf x' => Like₂ W x x'
  | .node p l r, .node q l' r' => p = q ∧ ParE W U U' A B l l' ∧ ParE W U U' A B r r'
  | .leaf x, .node p l r => Par W U U' (.leaf x) (.node p l r) ∨ (A ∧ ∀ w, cnt W w x ≤ (Tr.node p l r).sum (cnt W w))
  | .node p l r, .leaf x => Par W U U' (.node p l r) (.leaf x) ∨ (B ∧ ∀ w, cnt W w x ≤ (Tr.node p l r).sum (cnt W w))

variable {U U' : Bool → Nat} {A B : Prop}

theorem ParE.of : ∀ {D D' : Tr (Bool × S)}, Par W U U' D D' → ParE W U U' A B D D'
  | .leaf _, .leaf _, h => h
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e, .of h₁, .of h₂⟩
  | .leaf _, .node _ _ _, h => .inl h
  | .node _ _ _, .leaf _, h => .inl h

theorem ParE.symm : ∀ {D D' : Tr (Bool × S)}, ParE W U U' A B D D' → ParE W U' U B A D' D
  | .leaf _, .leaf _, h => ⟨h.1.symm, h.2.symm⟩
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e.symm, h₁.symm, h₂.symm⟩
  | .leaf _, .node _ _ _, h => h
  | .node _ _ _, .leaf _, h => h

theorem ParE.le (hB : ¬ B) {w : Bool} (i : U w ≤ U' w) : ∀ {D D' : Tr (Bool × S)}, ParE W U U' A B D D' →
    D.sum (cnt W w) ≤ D'.sum (cnt W w)
  | .leaf _, .leaf _, h => Nat.le_of_eq (cnt_like h)
  | .node _ _ _, .node _ _ _, ⟨_, h₁, h₂⟩ => Nat.add_le_add (h₁.le hB i) (h₂.le hB i)
  | .leaf _, .node _ _ _, h => h.elim (par_le i) fun h => h.2 w
  | .node _ _ _, .leaf _, h => h.elim (par_le i) fun h => (hB h.1).elim

theorem ParE.par (hA : ¬ A) (hB : ¬ B) : ∀ {D D' : Tr (Bool × S)}, ParE W U U' A B D D' → Par W U U' D D'
  | .leaf _, .leaf _, h => h
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e, h₁.par hA hB, h₂.par hA hB⟩
  | .leaf _, .node _ _ _, h => h.elim id fun h => (hA h.1).elim
  | .node _ _ _, .leaf _, h => h.elim id fun h => (hB h.1).elim

/-- **If only the first side ends early, it has at most as many ways.** -/
theorem ParE.ways_le (hR : Loc W s R R' R R') (hB : ¬ B)
    (p : ParE W (skip false · R) (skip false · R') A B (run W R s) (run W R' s)) (w : Bool) :
    (run W R s).sum (cnt W w) ≤ (run W R' s).sum (cnt W w) := by
  rcases Nat.le_total (skip false w R) (skip false w R') with i | i
  · exact p.le hB i
  · exact cnt_ge hR.symm i

/-! ## The place of the second field -/

/-- The piece has a toss with the place `p`. -/
def Pc.Has (p : Option Nat) : Pc → Prop
  | .done _ => False
  | .toss q P Q => p = q ∨ P.Has p ∨ Q.Has p
  | .ask _ P Q => P.Has p ∨ Q.Has p

/-- **`x₂` begins with a choice, and the piece has no toss with the place of that choice.** -/
def Fresh (W : World S) (s : S) (P : Pc) : Prop := ∃ p l r, W.ask true s = .node p l r ∧ ¬ P.Has p

theorem Fresh.open_ (h : Fresh W s P) : ¬ Knows W true s := by
  obtain ⟨p, l, r, e, _⟩ := h
  rintro ⟨v, k⟩
  exact nomatch e.symm.trans k

theorem Fresh.toss {p : Option Nat} {A B : Pc} (h : Fresh W s (.toss p A B)) : Fresh W s A ∧ Fresh W s B := by
  obtain ⟨q, l, r, e, n⟩ := h
  exact ⟨⟨q, l, r, e, fun h => n (.inr (.inl h))⟩, q, l, r, e, fun h => n (.inr (.inr h))⟩

/-- A toss of the piece doesn't look like the beginning of `x₂`. -/
theorem Fresh.apart {p : Option Nat} {A B A' B' : Pc} (f : Fresh W s (.toss p A B))
    (h : Loc W s R R' (.toss p A B) (.ask true A' B')) : False := by
  obtain ⟨q, l, r, e, n⟩ := f
  have h := h.rests
  change Tr.node p _ _ = ((W.ask true s).bind _).bind _ at h
  rw [e] at h
  injection h with h
  exact n (.inl h.symm)

/-- **The trees of the two pieces from the start**, up to ends of one side where the other side goes on. -/
theorem parE (hR : Loc W s R R' R R') : ∀ {P P' : Pc}, Fresh W s P → Fresh W s P' → Loc W s R R' P P' →
    ParE W (skip false · R) (skip false · R') (ways W s R' < ways W s R) (ways W s R < ways W s R')
      (run W P s) (run W P' s) := by
  have first : ∀ {P P' : Pc}, Loc W s R R' P P' → (∀ x, (run W P s).Mem x → Knows W false x.2) →
      Par W (skip false · R) (skip false · R') (run W P s) (run W P' s) := fun h k =>
    par₁ hR h (fun x hx => ⟨hx, k x hx⟩) (fun x hx => ⟨hx, know₁ hR h k x hx⟩) h.rests h.reruns
  have first' : ∀ {P P' : Pc}, Loc W s R R' P P' → (∀ x, (run W P' s).Mem x → Knows W false x.2) →
      Par W (skip false · R) (skip false · R') (run W P s) (run W P' s) := fun h k =>
    first h (know₁ hR.symm h.symm k)
  have wait : ∀ (b : Bool) (A B : Pc), ¬ Knows W true s → ∃ p l r, run W (.ask true A B) s = .node p l r := by
    intro b A B n
    show ∃ p l r, (W.ask true s).bind _ = _
    cases e : W.ask true s with
    | leaf x => exact (n (knows_of_size (by rw [e]; exact Nat.le_refl 1))).elim
    | node p l r => exact ⟨_, _, _, rfl⟩
  intro P
  induction P with
  | done b =>
    intro P' f _ h
    match P', h with
    | .done _, h => exact ⟨both_done h, rfl⟩
    | .toss _ _ _, h => exact (not_done h).elim
    | .ask false A B, h => exact .of (first' h (asks false A B s))
    | .ask true A B, h =>
      have a := fewer f.open_ h (asks true A B s)
      have c := fun w => cnt_start (W := W) (s := s) b w (.ask true A B)
      obtain ⟨p, l, r, e⟩ := wait b A B f.open_
      rw [e] at c ⊢
      exact .inr ⟨a, c⟩
  | toss p A B hA hB =>
    intro P' f f' h
    match P', f', h with
    | .done _, _, h => exact (not_done h.symm).elim
    | .toss _ _ _, f', h => exact ⟨h.toss.1, hA f.toss.1 f'.toss.1 h.toss.2.1, hB f.toss.2 f'.toss.2 h.toss.2.2⟩
    | .ask false A B, _, h => exact .of (first' h (asks false A B s))
    | .ask true A B, _, h => exact (f.apart h).elim
  | ask l A B _ _ =>
    intro P' _ f' h
    cases l
    · exact .of (first h (asks false A B s))
    match P', f', h with
    | .done b, f', h =>
      have a := fewer f'.open_ h.symm (asks true A B s)
      have c := fun w => cnt_start (W := W) (s := s) b w (.ask true A B)
      obtain ⟨p, l, r, e⟩ := wait b A B f'.open_
      rw [e] at c ⊢
      exact .inr ⟨a, c⟩
    | .toss _ _ _, f', h => exact (f'.apart h.symm).elim
    | .ask false A' B', _, h => exact .of (first' h (asks false A' B' s))
    | .ask true A' B', _, h =>
      exact .of (par₂ hR h (fun x hx => ⟨hx, asks true A B s x hx⟩) (fun x hx => ⟨hx, asks true A' B' s x hx⟩)
        h.rests h.reruns)

/-- **`y` agrees**, with the same of `x₂` after it, and there are equally many ways to run after `x₂`. -/
theorem result_fresh (f : Fresh W s R) (f' : Fresh W s R') (hR : Loc W s R R' R R') :
    Rel (Like₂ W) (run W R s) (run W R' s) ∧ ways W s R = ways W s R' := by
  have p := parE hR f f' hR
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

/-! ## The result after `x₂` -/

/-- As `meets` of step REP80, from what `y` shows. -/
theorem meets_of (r : Rel (Like₂ W) (run W R s) (run W R' s)) (hR : Loc W s R R' R R') {t : Bool × S}
    (ht : (W.ask true s).Mem t) {b : Bool} (hb : (run W R s).Mem (b, t.2)) :
    res (run W R t.2) = res (run W R' t.2) := by
  obtain ⟨x', _, ⟨e, c⟩, d⟩ := ((r.and (r.below hR.rests)).and (r.below hR.reruns)).partner hb
  have k : Kn W true t.1 t.2 := kn_of_mem ht
  have k' : Knows W true x'.2 := knows_of_size (Nat.le_of_eq ((size_res e.2).symm.trans (Knows.size ⟨_, k⟩)))
  obtain ⟨_, ⟨v, a, a'⟩, f⟩ := rest_leaf (o := false) c ⟨_, k⟩ k'
  cases k.unique a
  exact (rerun_res d).2.trans (alike (l := false) a' k f.symm)

theorem after_both (r : Rel (Like₂ W) (run W R s) (run W R' s)) (hR : Loc W s R R' R R') {t : Bool × S}
    (ht : (W.ask true s).Mem t) (h : Loc W s R R' P P') (k : ∀ x, (run W P s).Mem x → Knows W true x.2)
    (k' : ∀ x, (run W P' s).Mem x → Knows W true x.2) :
    res (run W R t.2) = res (run W R' t.2) ∨ res (run W P t.2) = res (run W P' t.2) := by
  have there : ∀ {Q : Pc}, (∀ x, (run W Q s).Mem x → Knows W true x.2) →
      (∃ b, (run W Q s).Mem (b, t.2) ∨ (run W Q s).Mem (b, s)) → ∃ b, (run W Q s).Mem (b, t.2) := by
    rintro Q k ⟨b, hb | hb⟩
    · exact ⟨b, hb⟩
    · obtain ⟨v, e⟩ := k _ hb
      cases Kn.only e ht
      exact ⟨b, hb⟩
  rcases all_or (fun x => Knows W false x.2) (run W P t.2) with a | ⟨x, hx, hn⟩
  · rcases all_or (fun x => Knows W false x.2) (run W P' t.2) with a' | ⟨x, hx, hn⟩
    · exact .inr (second_known (h.two t ht) a a')
    · obtain ⟨b, hb⟩ := there k' (stay ht hx hn).1
      exact .inl (meets_of (r.symm.imp fun _ _ _ _ e => ⟨e.1.symm, e.2.symm⟩) hR.symm ht (h.sub' hb)).symm
  · obtain ⟨b, hb⟩ := there k (stay ht hx hn).1
    exact .inl (meets_of r hR ht (h.sub hb))

/-- **After `x₂`**: the results of the whole pieces agree, or those of the parts. -/
theorem after_fresh (r : Rel (Like₂ W) (run W R s) (run W R' s)) (e : ways W s R = ways W s R')
    (hR : Loc W s R R' R R') {t : Bool × S} (ht : (W.ask true s).Mem t) : ∀ {P P' : Pc}, Fresh W s P → Fresh W s P' →
      Loc W s R R' P P' → res (run W R t.2) = res (run W R' t.2) ∨ res (run W P t.2) = res (run W P' t.2) := by
  intro P
  induction P with
  | done b =>
    intro P' f _ h
    match P', h with
    | .done _, h => exact .inr (congrArg Tr.leaf (both_done h))
    | .toss _ _ _, h => exact (not_done h).elim
    | .ask false A B, h => exact .inr (after_first hR.symm ht h.symm (asks false A B)).symm
    | .ask true A B, h => exact (Nat.ne_of_gt (fewer f.open_ h (asks true A B s)) e).elim
  | toss p A B hA hB =>
    intro P' f f' h
    match P', f', h with
    | .done _, _, h => exact (not_done h.symm).elim
    | .toss _ _ _, f', h =>
      rcases hA f.toss.1 f'.toss.1 h.toss.2.1 with a | a
      · exact .inl a
      rcases hB f.toss.2 f'.toss.2 h.toss.2.2 with b | b
      · exact .inl b
      · refine .inr ?_
        show Tr.node _ _ _ = Tr.node _ _ _
        rw [h.toss.1]
        exact both₂ _ a b
    | .ask false A B, _, h => exact .inr (after_first hR.symm ht h.symm (asks false A B)).symm
    | .ask true A B, _, h => exact (f.apart h).elim
  | ask l A B _ _ =>
    intro P' _ f' h
    cases l
    · exact .inr (after_first hR ht h (asks false A B))
    match P', f', h with
    | .done b, f', h => exact (Nat.ne_of_gt (fewer f'.open_ h.symm (asks true A B s)) e.symm).elim
    | .toss _ _ _, f', h => exact (f'.apart h.symm).elim
    | .ask false A' B', _, h => exact .inr (after_first hR.symm ht h.symm (asks false A' B')).symm
    | .ask true A' B', _, h => exact after_both r hR ht h (asks true A B s) (asks true A' B' s)

/-- The tests `y` and `2y`, as `nine_give` of step REP80 has them. -/
def Gives (W : World S) (R R' : Pc) (s : S) : Prop :=
  seen W R [.res] s = seen W R' [.res] s ∧ seen W R [.fld true, .res] s = seen W R' [.fld true, .res] s

theorem gives_of (h : res (run W R s) = res (run W R' s))
    (h₂ : ∀ t, (W.ask true s).Mem t → res (run W R t.2) = res (run W R' t.2)) : Gives W R R' s := by
  have one : ∀ {t : S}, res (run W R t) = res (run W R' t) → seen W R [.res] t = seen W R' [.res] t := fun e =>
    (rel_map e).bind fun _ _ _ _ e => congrArg (fun b => Tr.leaf [b]) e
  exact ⟨one h, bind_congr fun t ht => congrArg (Tr.map (t.1 :: ·)) (one (h₂ t ht))⟩

/-- **The nine tests give `y` and `2y` if the first choice of `x₂` is at a place where the pieces have no toss.** -/
theorem nine_fresh (f : Fresh W s R) (f' : Fresh W s R') (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) :
    Gives W R R' s := by
  have hR := loc_of_nine h
  obtain ⟨r, e⟩ := result_fresh f f' hR
  exact gives_of (r.bind fun _ _ _ _ e => congrArg _ e.1) fun t ht => (after_fresh r e hR ht f f' hR).elim id id

/-! ## Each field settles the other one -/

/-- **Neither field is known, and either one settles the other.** -/
structure Mutual (W : World S) (s : S) : Prop where
  wait : ∀ l, ¬ Knows W l s
  settle : ∀ l x, (W.ask l s).Mem x → Knows W (!l) x.2

/-- A run ends at the start, or it knows both fields. -/
theorem Mutual.ends (m : Mutual W s) {x : Bool × S} (hx : (run W P s).Mem x) :
    x.2 = s ∨ Knows W false x.2 ∧ Knows W true x.2 := by
  by_cases h : Knows W false x.2 ∧ Knows W true x.2
  · exact .inr h
  have go : ∀ l, ¬ Knows W l x.2 → x.2 = s := fun l n => by
    rcases skip_of hx n with h | ⟨y, hy, e, _⟩
    · exact h.1
    · have := m.settle (!l) y hy
      rw [Bool.not_not] at this
      exact (n (e ▸ this)).elim
  by_cases h₁ : Knows W false x.2
  · exact .inl (go true fun h₂ => h ⟨h₁, h₂⟩)
  · exact .inl (go false h₁)

theorem size_rest (x : Bool × S) : (rest W x).size = (W.ask false x.2).sum fun z => (W.ask true z.2).size := by
  unfold rest
  rw [size_map]
  refine (sum_bind _ _ _).trans (sum_congr fun z _ => size_map _ _)

/-- One of two or more terms is less than the sum. -/
theorem lt_sum {β : Type} {f : β → Nat} (h : ∀ y, 1 ≤ f y) : ∀ {D : Tr β} {x : β}, 2 ≤ D.size → D.Mem x →
    f x < D.sum f := by
  have le : ∀ {D : Tr β} {x : β}, D.Mem x → f x ≤ D.sum f := by
    intro D x hx
    induction D with
    | leaf _ => cases hx; exact Nat.le_refl _
    | node _ _ _ h₁ h₂ =>
      exact hx.elim (fun hx => Nat.le_trans (h₁ hx) (Nat.le_add_right ..))
        fun hx => Nat.le_trans (h₂ hx) (Nat.le_add_left ..)
  have pos : ∀ D : Tr β, 1 ≤ D.sum f := fun D => Nat.le_trans D.size_pos (sum_le fun x _ => h x)
  intro D x big hx
  cases D with
  | leaf _ => exact (Nat.not_succ_le_self 1 big).elim
  | node _ l r =>
    show f x < l.sum f + r.sum f
    have a := pos l
    have b := pos r
    rcases hx with hx | hx
    · have := le hx; omega
    · have := le hx; omega

/-- **An end at the start can't stand against a part that goes on.** Then the piece would have as many runs as there are
ways to run it after `x₁`; but there are more, as this end leaves `x₁` open. -/
theorem Mutual.stop (m : Mutual W s) (hR : Loc W s R R' R R') {b : Bool} (hb : (run W R s).Mem (b, s))
    {D : Tr (Bool × S)} (hD : ∀ y, D.Mem y → y.2 = s ∨ Knows W false y.2 ∧ Knows W true y.2) (big : 2 ≤ D.size)
    (c : rest W (b, s) = D.bind (rest W)) (r : rerun W R (b, s) = D.bind (rerun W R')) : False := by
  have both : ∀ y, D.Mem y → Knows W false y.2 ∧ Knows W true y.2 := fun y hy => (hD y hy).elim (fun e => by
    have a : (rest W (b, s)).size = D.sum fun y => (rest W y).size := (congrArg size c).trans (sum_bind _ _ _)
    have i := lt_sum (f := fun y => (rest W y).size) (fun y => size_pos _) big hy
    have same : (rest W y).size = (rest W (b, s)).size := by rw [size_rest, size_rest, e]
    rw [same, ← a] at i
    exact (Nat.lt_irrefl _ i).elim) id
  -- the runs of the other piece, from the values of the fields
  let G : List Bool → Nat := fun | [_, v, w] => full (vals false v w) R' | _ => 0
  have at_ : ∀ {v w : Bool} {t : S}, Kn W false v t → Kn W true w t → (run W R' t).size = full (vals false v w) R' :=
    fun h h' => size_full (vals_kn (l := false) h' h)
  have sums : ∀ x : Bool × S, (rest W x).sum G =
      (W.ask false x.2).sum fun z => (W.ask true z.2).sum fun w => full (vals false z.1 w.1) R' := fun x => by
    unfold rest
    rw [sum_map, sum_bind]
    exact sum_congr fun z _ => sum_map _ _ _
  have n₁ : (run W R s).size = D.sum fun y => (run W R' y.2).size := by
    have := congrArg size r
    unfold size at this
    rw [sum_bind] at this
    exact size_rerun.symm.trans (this.trans (sum_congr fun _ _ => size_rerun))
  have n₂ : (D.sum fun y => (run W R' y.2).size) = (rest W (b, s)).sum G := by
    rw [c, sum_bind]
    refine sum_congr fun y hy => ?_
    obtain ⟨⟨v, h⟩, w, h'⟩ := both y hy
    rw [sums, h.sum, h'.sum]
    exact at_ h h'
  have n₃ : (rest W (b, s)).sum G = (W.ask false s).sum fun t => (run W R t.2).size := by
    rw [sums]
    refine sum_congr fun t ht => ?_
    obtain ⟨w, h'⟩ := m.settle false t ht
    rw [Kn.sum (show Kn W true w t.2 from h')]
    exact (at_ (kn_of_mem ht) h').symm.trans ((hR.one t ht).sum fun _ _ _ _ _ => rfl).symm
  have n₄ : ((W.ask false s).sum fun t => (run W R t.2).size) = (run W R s).sum fun x => (W.ask false x.2).size :=
    run_swap (F := fun _ => 1) fun _ _ _ _ => rfl
  have := eq_of_sum (fun x _ => size_pos (W.ask false x.2)) (n₁.trans (n₂.trans (n₃.trans n₄))) (b, s) hb
  exact m.wait false (knows_of_size (Nat.le_of_eq this.symm))

theorem Mutual.same (m : Mutual W s) (hR : Loc W s R R' R R') : ∀ {D D' : Tr (Bool × S)},
    (∀ x, D.Mem x → (run W R s).Mem x) → (∀ x, D'.Mem x → (run W R' s).Mem x) → D.bind (rest W) = D'.bind (rest W) →
    D.bind (rerun W R) = D'.bind (rerun W R') → res D = res D' := by
  have go : ∀ {R R' : Pc}, Loc W s R R' R R' → ∀ {x : Bool × S} {p l r}, (run W R s).Mem x →
      (∀ y, (Tr.node p l r).Mem y → (run W R' s).Mem y) → rest W x = (Tr.node p l r).bind (rest W) →
      rerun W R x = (Tr.node p l r).bind (rerun W R') → False := by
    rintro R R' hR ⟨b, t⟩ p l r hx hD c e
    rcases m.ends hx with h | ⟨⟨v, h⟩, w, h'⟩
    · cases h
      exact m.stop hR hx (fun y hy => m.ends (hD y hy)) (size_node p l r) c e
    · have : rest W (b, t) = .leaf [b, v, w] := by
        unfold rest
        rw [show W.ask false t = _ from h]
        show ((W.ask true t).bind _).bind _ = _
        rw [show W.ask true t = _ from h']
        rfl
      exact nomatch this.symm.trans c
  intro D
  induction D with
  | leaf x =>
    intro D' k k' c r
    match D' with
    | .leaf x' => exact congrArg Tr.leaf (rerun_res r).1
    | .node _ _ _ => exact (go hR (k x rfl) k' c r).elim
  | node p l r h₁ h₂ =>
    intro D' k k' c r
    match D' with
    | .leaf x' => exact (go hR.symm (k' x' rfl) k c.symm r.symm).elim
    | .node _ _ _ =>
      injection c with e c₁ c₂
      injection r with _ r₁ r₂
      show Tr.node _ _ _ = Tr.node _ _ _
      rw [e]
      exact both₂ _ (h₁ (fun x hx => k x (.inl hx)) (fun x hx => k' x (.inl hx)) c₁ r₁)
        (h₂ (fun x hx => k x (.inr hx)) (fun x hx => k' x (.inr hx)) c₂ r₂)

/-- **The nine tests give `y` and `2y` if each field settles the other one.** -/
theorem nine_mutual (m : Mutual W s) (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) : Gives W R R' s := by
  have hR := loc_of_nine h
  refine gives_of (m.same hR (fun _ => id) (fun _ => id) hR.rests hR.reruns) fun t ht => ?_
  obtain ⟨v, k⟩ := m.settle true t ht
  exact hR.twoone t ht (v, t.2) (Kn.mem k)

end Cleap.Trace.Obs.FieldsEnv.Nine
