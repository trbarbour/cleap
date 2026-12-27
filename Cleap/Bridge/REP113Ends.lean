import Cleap.Bridge.REP103Shared

/-!
# Cleap.Bridge.REP113Ends: where one piece ends at the start and the other one goes on (step REP113)

Brief REP113 of the work packages after #1033 (#1147); doc/DESIGN.md D24, D33, Q22. Step REP103 asks for `Wide`, a
condition on every tree of ends that a client could take for the start. Here the condition is only about the trees that
the two pieces have.

* **`Cut`**: one piece ends at the start, and the other one goes on with the tree `D`. It says all that the tests give.
* `Behind`: the other piece reads `x₂` there. So `D` lies behind a part of the tree of `x₂`.
* `Cmp`, `cmp`: the trees of the two pieces agree but for such places, and those where `x₂` is known.
* **`nine_ends`**: the nine tests give `y` and `2y` if each `D` has, for each value, as many ends as `x₂` has runs.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P P' : Pc}

/-! ## What is left of `x₂` -/

/-- `t` is a part of the tree: the tree itself or what is below one of its nodes. -/
def In {β : Type} (t : Tr β) : Tr β → Prop
  | .leaf y => t = .leaf y
  | .node p l r => t = .node p l r ∨ In t l ∨ In t r

theorem in_self {β : Type} : ∀ t : Tr β, In t t
  | .leaf _ => rfl
  | .node _ _ _ => .inl rfl

theorem in_sides {β : Type} {p : Option Nat} {l r : Tr β} : ∀ {t : Tr β}, In (.node p l r) t → In l t ∧ In r t
  | .leaf _, h => nomatch h
  | .node _ l' r', h => by
    rcases h with h | h | h
    · injection h with _ a b
      subst a; subst b
      exact ⟨.inr (.inl (in_self l)), .inr (.inr (in_self r))⟩
    · exact ⟨.inr (.inl (in_sides h).1), .inr (.inl (in_sides h).2)⟩
    · exact ⟨.inr (.inr (in_sides h).1), .inr (.inr (in_sides h).2)⟩

/-- **The ends `D` lie behind a part of `x₂`**, and know the value that it has shown there. If `x₂` has been read, all
of them know the same value. -/
def Behind (W : World S) (s : S) (D : Tr (Bool × S)) : Prop := (∃ v, ∀ y, D.Mem y → Kn W true v y.2) ∨
  ∃ (t : Tr (Bool × S)) (f : Bool × S → Tr (Bool × S)), In t (W.ask true s) ∧ D = t.bind f ∧
    ∀ y, t.Mem y → ∀ z, (f y).Mem z → Kn W true y.1 z.2

theorem Behind.sides {p : Option Nat} {l r : Tr (Bool × S)} (h : Behind W s (.node p l r)) :
    Behind W s l ∧ Behind W s r := by
  rcases h with ⟨v, h⟩ | ⟨t, f, i, e, h⟩
  · exact ⟨.inl ⟨v, fun y hy => h y (.inl hy)⟩, .inl ⟨v, fun y hy => h y (.inr hy)⟩⟩
  match t with
  | .leaf y =>
    have h := h y rfl
    rw [← show Tr.node p l r = f y from e] at h
    exact ⟨.inl ⟨_, fun z hz => h z (.inl hz)⟩, .inl ⟨_, fun z hz => h z (.inr hz)⟩⟩
  | .node q a b =>
    injection e with _ e₁ e₂
    exact ⟨.inr ⟨a, f, (in_sides i).1, e₁, fun y hy => h y (.inl hy)⟩,
      .inr ⟨b, f, (in_sides i).2, e₂, fun y hy => h y (.inr hy)⟩⟩

theorem behind_ask (A B : Pc) : Behind W s (run W (.ask true A B) s) :=
  .inr ⟨W.ask true s, fun x => cond x.1 (run W B x.2) (run W A x.2), in_self _, rfl, fun y hy z hz => by
    have k := kn_of_mem hy
    refine k.run (P := cond y.1 B A) (x := z) ?_
    revert hz
    show Tr.Mem z (cond y.1 _ _) → _
    cases y.1 <;> exact id⟩

/-! ## The places where one piece ends -/

/-- **The piece `R` ends at the start with `x`, and `R'` goes on with the tree `D`, which reads `x₂`.** -/
structure Cut (W : World S) (s : S) (R R' : Pc) (x : Bool × S) (D : Tr (Bool × S)) : Prop where
  start : x.2 = s
  mem : (run W R s).Mem x
  mem' : ∀ y, D.Mem y → (run W R' s).Mem y
  past : ∀ y, D.Mem y → Past W s y.2
  /-- So the two pieces give different trees. -/
  apart : ¬ res (run W R s) = res (run W R' s)
  two : 2 ≤ D.size
  behind : Behind W s D
  rests : rest W x = D.bind (rest W)
  reruns : rerun W R x = D.bind (rerun W R')

/-- The trees of two pieces, as the tests show them. One side may end where `x₂` is known, or at the start (`Cut`). -/
def Cmp (W : World S) (s : S) (R R' : Pc) : Tr (Bool × S) → Tr (Bool × S) → Prop
  | .leaf x, .leaf x' => Like₂ W x x' ∧ rerun W R x = rerun W R' x'
  | .node p l r, .node q l' r' => p = q ∧ Cmp W s R R' l l' ∧ Cmp W s R R' r r'
  | .leaf x, .node p l r => Par W (skip false · R) (skip false · R') (.leaf x) (.node p l r) ∨
      Cut W s R R' x (.node p l r)
  | .node p l r, .leaf x => Par W (skip false · R) (skip false · R') (.node p l r) (.leaf x) ∨
      Cut W s R' R x (.node p l r)

theorem Cmp.of : ∀ {D D' : Tr (Bool × S)}, Par W (skip false · R) (skip false · R') D D' →
    D.bind (rerun W R) = D'.bind (rerun W R') → Cmp W s R R' D D'
  | .leaf _, .leaf _, h, e => ⟨h, e⟩
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩, r => by
    injection r with _ r₁ r₂
    exact ⟨e, .of h₁ r₁, .of h₂ r₂⟩
  | .leaf _, .node _ _ _, h, _ => .inl h
  | .node _ _ _, .leaf _, h, _ => .inl h

theorem Cmp.symm : ∀ {D D' : Tr (Bool × S)}, Cmp W s R R' D D' → Cmp W s R' R D' D
  | .leaf _, .leaf _, h => ⟨⟨h.1.1.symm, h.1.2.symm⟩, h.2.symm⟩
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e.symm, h₁.symm, h₂.symm⟩
  | .leaf _, .node _ _ _, h => h
  | .node _ _ _, .leaf _, h => h

/-- One part always reads `x₂`. -/
theorem cmp_mix (l : Late W s) (hR : Loc W s R R' R R') (h : Loc W s R R' P P') : ∀ {D D' : Tr (Bool × S)},
    (∀ x, D.Mem x → (run W P s).Mem x) → (∀ x, D'.Mem x → (run W P' s).Mem x ∧ Knows W true x.2) → Behind W s D' →
    (res (run W R s) = res (run W R' s) → res D = res D') → D.bind (rest W) = D'.bind (rest W) →
    D.bind (rerun W R) = D'.bind (rerun W R') → Cmp W s R R' D D' := by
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
    intro D' k k' q g c r
    by_cases kx : Knows W true x.2
    · exact .of (par₂ hR h (fun y hy => by cases hy; exact ⟨k x rfl, kx⟩) k' c r) r
    have e := l.start (k _ rfl) kx
    match D' with
    | .leaf x' =>
      have a : pairs W (fun _ _ => 1) x.2 ≤ _ := size_ (D := .leaf x) c rfl
      rw [e] at a
      exact absurd (less_after l.wait (past (k' x' rfl))) (Nat.not_lt.mpr a)
    | .node p u u' =>
      exact .inr ⟨e, h.sub (k _ rfl), fun y hy => h.sub' (k' y hy).1, fun y hy => past (k' y hy),
        (fun e => nomatch g e), size_node p u u', q, c, r⟩
  | node p u u' h₁ h₂ =>
    intro D' k k' q g c r
    match D' with
    | .leaf x' =>
      have all : ∀ x, (Tr.node p u u').Mem x → Knows W true x.2 := fun x hx => by
        by_cases kx : Knows W true x.2
        · exact kx
        have a := size_ c hx
        rw [l.start (k x hx) kx] at a
        exact absurd (less_after l.wait (past (k' x' rfl))) (Nat.not_lt.mpr a)
      exact .of (par₂ hR h (fun x hx => ⟨k x hx, all x hx⟩) k' c r) r
    | .node _ _ _ =>
      injection c with e c₁ c₂
      injection r with _ r₁ r₂
      have g₁ : res (run W R s) = res (run W R' s) → res u = res _ := fun e => by injection g e
      have g₂ : res (run W R s) = res (run W R' s) → res u' = res _ := fun e => by injection g e
      exact ⟨e, h₁ (fun x hx => k x (.inl hx)) (fun x hx => k' x (.inl hx)) q.sides.1 g₁ c₁ r₁,
        h₂ (fun x hx => k x (.inr hx)) (fun x hx => k' x (.inr hx)) q.sides.2 g₂ c₂ r₂⟩

/-- If the two pieces have the same tree, so have the two parts. -/
def Alike (W : World S) (s : S) (R R' P P' : Pc) : Prop :=
  res (run W R s) = res (run W R' s) → res (run W P s) = res (run W P' s)

theorem Alike.symm (g : Alike W s R R' P P') : Alike W s R' R P' P := fun e => (g e.symm).symm

theorem Alike.toss {p q : Option Nat} {A B A' B' : Pc} (g : Alike W s R R' (.toss p A B) (.toss q A' B')) :
    Alike W s R R' A A' ∧ Alike W s R R' B B' :=
  ⟨fun e => by injection g e, fun e => by injection g e⟩

theorem cmp_ask (l : Late W s) (hR : Loc W s R R' R R') {A A' : Pc} (h : Loc W s R R' P (.ask true A A'))
    (g : Alike W s R R' P (.ask true A A')) : Cmp W s R R' (run W P s) (run W (.ask true A A') s) :=
  cmp_mix l hR h (fun _ => id) (fun x hx => ⟨hx, asks true A A' s x hx⟩) (behind_ask A A') g h.rests h.reruns

/-- **The trees of the two pieces from the start.** There is no condition on the environment but `Late`. -/
theorem cmp (l : Late W s) (hR : Loc W s R R' R R') : ∀ {P P' : Pc}, Loc W s R R' P P' →
    Alike W s R R' P P' → Cmp W s R R' (run W P s) (run W P' s) := by
  have first : ∀ {P P' : Pc}, Loc W s R R' P P' → (∀ x, (run W P s).Mem x → Knows W false x.2) →
      Cmp W s R R' (run W P s) (run W P' s) := fun h k =>
    .of (par₁ hR h (fun x hx => ⟨hx, k x hx⟩) (fun x hx => ⟨hx, know₁ hR h k x hx⟩) h.rests h.reruns) h.reruns
  have first' : ∀ {P P' : Pc}, Loc W s R R' P P' → (∀ x, (run W P' s).Mem x → Knows W false x.2) →
      Cmp W s R R' (run W P s) (run W P' s) := fun h k => first h (know₁ hR.symm h.symm k)
  intro P
  induction P with
  | done b =>
    intro P' h g
    match P', h, g with
    | .done _, h, _ => exact ⟨⟨both_done h, rfl⟩, h.reruns⟩
    | .toss _ _ _, h, _ => exact (not_done h).elim
    | .ask false A B, h, _ => exact first' h (asks false A B s)
    | .ask true A B, h, g => exact cmp_ask l hR h g
  | toss p A B hA hB =>
    intro P' h g
    match P', h, g with
    | .done _, h, _ => exact (not_done h.symm).elim
    | .toss _ _ _, h, g => exact ⟨h.toss.1, hA h.toss.2.1 g.toss.1, hB h.toss.2.2 g.toss.2⟩
    | .ask false A B, h, _ => exact first' h (asks false A B s)
    | .ask true A B, h, g => exact cmp_ask l hR h g
  | ask f A B _ _ =>
    intro P' h g
    cases f
    · exact first h (asks false A B s)
    · exact (cmp_ask l hR.symm h.symm g.symm).symm

/-! ## The nine tests from the trees of the two pieces -/

/-- **Where `R` ends at the start, the ends of `R'` are, for each value, at least as many as the runs of `x₂`.** -/
def Enough (W : World S) (s : S) (R R' : Pc) : Prop := ∀ (b : Bool) (D : Tr (Bool × S)), Cut W s R R' (b, s) D →
  ∀ w, cnt W w (b, s) ≤ D.sum (cnt W w)

theorem Wide.enough (hw : Wide W s) : Enough W s R R' := fun b _ c => hw b _ c.past c.two c.rests

theorem Enough.fewer (hn : ¬ Knows W true s) (a : Enough W s R R') {x : Bool × S} {D : Tr (Bool × S)}
    (c : Cut W s R R' x D) : ways W s R' < ways W s R ∧ ∀ w, cnt W w x ≤ D.sum (cnt W w) := by
  obtain ⟨b, t⟩ := x
  obtain rfl : t = s := c.start
  have n := a b D c
  exact ⟨fewer_ends hn c.mem (fun y hy => (c.past y hy).1) c.rests c.reruns n, n⟩

theorem Cmp.parE (hn : ¬ Knows W true s) (a : Enough W s R R') (a' : Enough W s R' R) : ∀ {D D' : Tr (Bool × S)},
    Cmp W s R R' D D' → ParE W (skip false · R) (skip false · R') (ways W s R' < ways W s R) (ways W s R < ways W s R')
      D D'
  | .leaf _, .leaf _, h => h.1
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e, h₁.parE hn a a', h₂.parE hn a a'⟩
  | .leaf _, .node _ _ _, h => h.imp id (a.fewer hn)
  | .node _ _ _, .leaf _, h => h.imp id (a'.fewer hn)

/-- If all ends of the second side know `x₂` and there is no `Cut` of the first piece, so do those of the first side. -/
theorem Cmp.know (hn : ¬ Knows W true s) (no : ∀ x D, ¬ Cut W s R R' x D) : ∀ {D D' : Tr (Bool × S)},
    Cmp W s R R' D D' → (∀ x, D'.Mem x → Knows W true x.2) → ∀ x, D.Mem x → Knows W true x.2
  | .leaf x, .leaf x', h, k, _, hx => by
    cases hx
    exact knows_of_size (Nat.le_of_eq ((size_res h.1.2).trans (k x' rfl).size))
  | .node _ _ _, .node _ _ _, ⟨_, h₁, h₂⟩, k, x, hx =>
    hx.elim (h₁.know hn no (fun x hx => k x (.inl hx)) x) (h₂.know hn no (fun x hx => k x (.inr hx)) x)
  | .leaf _, .node _ _ _, h, _, _, hx => by
    cases hx
    rcases h with ⟨w, _, k, _⟩ | c
    · exact ⟨w, k⟩
    · exact (no _ _ c).elim
  | .node _ _ _, .leaf x', h, k, x, hx => by
    rcases h with ⟨w, _, _, k⟩ | c
    · exact ⟨w, k x hx⟩
    · exact (hn (c.start ▸ k x' rfl)).elim

theorem result_ends (l : Late W s) (a : Enough W s R R') (a' : Enough W s R' R) (hR : Loc W s R R' R R') :
    Rel (Like₂ W) (run W R s) (run W R' s) ∧ ways W s R = ways W s R' := by
  have p := (cmp l hR hR id).parE l.wait a a'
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
theorem after_ends (l : Late W s) (no : ∀ x D, ¬ Cut W s R R' x D) (no' : ∀ x D, ¬ Cut W s R' R x D)
    (r : Rel (Like₂ W) (run W R s) (run W R' s)) (hR : Loc W s R R' R R') {t : Bool × S} (ht : (W.ask true s).Mem t) :
    ∀ {P P' : Pc}, Loc W s R R' P P' → Alike W s R R' P P' →
      res (run W R t.2) = res (run W R' t.2) ∨ res (run W P t.2) = res (run W P' t.2) := by
  have ask_ : ∀ {P A B : Pc}, Loc W s R R' P (.ask true A B) → Alike W s R R' P (.ask true A B) →
      res (run W R t.2) = res (run W R' t.2) ∨ res (run W P t.2) = res (run W (.ask true A B) t.2) := fun {_ A B} h g =>
    after_both r hR ht h ((cmp_ask l hR h g).know l.wait no (asks true A B s)) (asks true A B s)
  have ask_' : ∀ {P' A B : Pc}, Loc W s R R' (.ask true A B) P' → Alike W s R R' (.ask true A B) P' →
      res (run W R t.2) = res (run W R' t.2) ∨ res (run W (.ask true A B) t.2) = res (run W P' t.2) :=
      fun {_ A B} h g =>
    after_both r hR ht h (asks true A B s) ((cmp_ask l hR.symm h.symm g.symm).know l.wait no' (asks true A B s))
  intro P
  induction P with
  | done b =>
    intro P' h g
    match P', h, g with
    | .done _, h, _ => exact .inr (congrArg Tr.leaf (both_done h))
    | .toss _ _ _, h, _ => exact (not_done h).elim
    | .ask false A B, h, _ => exact .inr (after_first hR.symm ht h.symm (asks false A B)).symm
    | .ask true A B, h, g => exact ask_ h g
  | toss p A B hA hB =>
    intro P' h g
    match P', h, g with
    | .done _, h, _ => exact (not_done h.symm).elim
    | .toss _ _ _, h, g =>
      rcases hA h.toss.2.1 g.toss.1 with a | a
      · exact .inl a
      rcases hB h.toss.2.2 g.toss.2 with b | b
      · exact .inl b
      · refine .inr ?_
        show Tr.node _ _ _ = Tr.node _ _ _
        rw [h.toss.1]
        exact both₂ _ a b
    | .ask false A B, h, _ => exact .inr (after_first hR.symm ht h.symm (asks false A B)).symm
    | .ask true A B, h, g => exact ask_ h g
  | ask f A B _ _ =>
    intro P' h g
    cases f
    · exact .inr (after_first hR ht h (asks false A B))
    · exact ask_' h g

/-- **The nine tests give `y` and `2y` if the ends of the two pieces are always enough.** -/
theorem nine_ends (l : Late W s) (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s)
    (a : Loc W s R R' R R' → Enough W s R R' ∧ Enough W s R' R) : Gives W R R' s := by
  have hR := loc_of_nine h
  obtain ⟨a, a'⟩ := a hR
  obtain ⟨r, e⟩ := result_ends l a a' hR
  have no : ∀ x D, ¬ Cut W s R R' x D := fun _ _ c => Nat.ne_of_gt (a.fewer l.wait c).1 e
  have no' : ∀ x D, ¬ Cut W s R' R x D := fun _ _ c => Nat.ne_of_lt (a'.fewer l.wait c).1 e
  exact gives_of (r.bind fun _ _ _ _ e => congrArg _ e.1) fun t ht => (after_ends l no no' r hR ht hR id).elim id id

end Cleap.Trace.Obs.FieldsEnv.Nine
