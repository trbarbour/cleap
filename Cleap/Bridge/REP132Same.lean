import Cleap.Bridge.REP122Runs

/-!
# Cleap.Bridge.REP132Same: when both pieces end early, and go on alike (step REP132)

Brief REP132 of the work packages after #1201 (#1258); doc/DESIGN.md D24, D33, Q22. Two pieces pass the nine tests. Each
of them ends at the start in some place where the other one goes on (`Cut`). No equation between the counts forbids
that the two trees which go on are the same. This module compares places, and not only counts.

* `Stop`: a place where one piece ends and knows `x₂`, and the other one goes on.
* **`Places`**: the trees of the two pieces agree but for such places and those of `Cut`. `places`: so they do.
* `Off n`: two trees agree but for ends of one where the other one goes on with `n` ends.
* `off_known`: after a run of `x₂`, the other one goes on with as many ends as there are ways to read `x₁`.
* `form_known`: if the trees have one form after one run of `x₂` that leaves `x₁` open, they have after each one.
* **`same_ends`**: so if the two trees show the same, each of their ends that leaves `x₁` open leaves as many ways to
  read it as the tree has ends.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P P' : Pc} {w : Bool}

/-! ## The places where the trees differ -/

/-- **The piece `R` ends with `x` and knows `x₂`, and `R'` goes on with the tree `D`.** -/
structure Stop (W : World S) (s : S) (R R' : Pc) (x : Bool × S) (D : Tr (Bool × S)) : Prop where
  mem : (run W R s).Mem x
  mem' : ∀ y, D.Mem y → (run W R' s).Mem y
  knows : ∃ w, Kn W true w x.2 ∧ ∀ y, D.Mem y → Kn W true w y.2
  two : 2 ≤ D.size
  rests : rest W x = D.bind (rest W)
  reruns : rerun W R x = D.bind (rerun W R')

/-- The trees of two pieces: they agree but for the places of `Stop` and `Cut`. -/
def Places (W : World S) (s : S) (R R' : Pc) : Tr (Bool × S) → Tr (Bool × S) → Prop
  | .leaf x, .leaf x' => Like₂ W x x' ∧ Knows W true x.2 ∧ Knows W true x'.2
  | .node p l r, .node q l' r' => p = q ∧ Places W s R R' l l' ∧ Places W s R R' r r'
  | .leaf x, .node p l r => Stop W s R R' x (.node p l r) ∨ Cut W s R R' x (.node p l r)
  | .node p l r, .leaf x => Stop W s R' R x (.node p l r) ∨ Cut W s R' R x (.node p l r)

theorem places_of (l : Late W s) (ap : ¬ res (run W R s) = res (run W R' s)) : ∀ {D D' : Tr (Bool × S)},
    Cmp W s R R' D D' → (∀ x, D.Mem x → (run W R s).Mem x) → (∀ x, D'.Mem x → (run W R' s).Mem x) →
    D.bind (rest W) = D'.bind (rest W) → D.bind (rerun W R) = D'.bind (rerun W R') → Places W s R R' D D'
  | .leaf x, .leaf x', c, k, k', _, _ => by
    have h := no_common l (k x rfl) (k' x' rfl) ap c.1 c.2
    exact ⟨c.1, h, knows_of_size (Nat.le_of_eq ((size_res c.1.2).symm.trans h.size))⟩
  | .node _ _ _, .node _ _ _, ⟨e, c₁, c₂⟩, k, k', a, b => by
    injection a with _ a₁ a₂
    injection b with _ b₁ b₂
    exact ⟨e, places_of l ap c₁ (fun x hx => k x (.inl hx)) (fun x hx => k' x (.inl hx)) a₁ b₁,
      places_of l ap c₂ (fun x hx => k x (.inr hx)) (fun x hx => k' x (.inr hx)) a₂ b₂⟩
  | .leaf x, .node p u u', c, k, k', a, b =>
    c.imp (fun ⟨w, _, kx, ky⟩ => ⟨k x rfl, k', ⟨w, kx, ky⟩, size_node p u u', a, b⟩) id
  | .node p u u', .leaf x, c, k, k', a, b =>
    c.imp (fun ⟨w, _, kx, ky⟩ => ⟨k' x rfl, k, ⟨w, kx, ky⟩, size_node p u u', a.symm, b.symm⟩) id

/-- **The trees of two pieces that pass the tests and differ.** -/
theorem places (l : Late W s) (hR : Loc W s R R' R R') (ap : ¬ res (run W R s) = res (run W R' s)) :
    Places W s R R' (run W R s) (run W R' s) :=
  places_of l ap (cmp l hR hR id) (fun _ => id) (fun _ => id) hR.rests hR.reruns

theorem Places.symm : ∀ {D D' : Tr (Bool × S)}, Places W s R R' D D' → Places W s R' R D' D
  | .leaf _, .leaf _, h => ⟨⟨h.1.1.symm, h.1.2.symm⟩, h.2.symm⟩
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e.symm, h₁.symm, h₂.symm⟩
  | .leaf _, .node _ _ _, h => h
  | .node _ _ _, .leaf _, h => h

/-! ## Trees of one form, but for ends that go on -/

section Forms

variable {β γ β' γ' : Type}

/-- The two trees agree but for ends of one where the other one goes on with `n` ends. -/
def Off (n : Nat) : Tr β → Tr γ → Prop
  | .leaf _, .leaf _ => True
  | .node p l r, .node q l' r' => p = q ∧ Off n l l' ∧ Off n r r'
  | .leaf _, .node p l r => (Tr.node p l r).size = n
  | .node p l r, .leaf _ => (Tr.node p l r).size = n

/-- The two trees have one form. -/
abbrev Form (t : Tr β) (u : Tr γ) : Prop := Rel (fun _ _ => True) t u

theorem off_map {n : Nat} {f : β → β'} {g : γ → γ'} : ∀ {t : Tr β} {u : Tr γ}, Off n (t.map f) (u.map g) → Off n t u
  | .leaf _, .leaf _, _ => trivial
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e, off_map h₁, off_map h₂⟩
  | .leaf _, .node p l r, h => (size_map g (.node p l r)).symm.trans h
  | .node p l r, .leaf _, h => (size_map f (.node p l r)).symm.trans h

theorem off_to {n : Nat} {f : β → β'} {g : γ → γ'} : ∀ {t : Tr β} {u : Tr γ}, Off n t u → Off n (t.map f) (u.map g)
  | .leaf _, .leaf _, _ => trivial
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e, off_to h₁, off_to h₂⟩
  | .leaf _, .node p l r, h => (size_map g (.node p l r)).trans h
  | .node p l r, .leaf _, h => (size_map f (.node p l r)).trans h

/-- Below two trees of one form. -/
theorem off_below {n : Nat} {f : β → Tr β'} {g : γ → Tr γ'} {A : β → γ → Prop} : ∀ {t : Tr β} {u : Tr γ}, Rel A t u →
    Off n (t.bind f) (u.bind g) → Rel (fun x y => A x y ∧ Off n (f x) (g y)) t u
  | .leaf _, .leaf _, a, h => ⟨a, h⟩
  | .leaf _, .node _ _ _, a, _ => a.elim
  | .node _ _ _, .leaf _, a, _ => a.elim
  | .node _ _ _, .node _ _ _, ⟨e, a₁, a₂⟩, ⟨_, h₁, h₂⟩ => ⟨e, off_below a₁ h₁, off_below a₂ h₂⟩

theorem form_bind {f : β → Tr β'} {g : γ → Tr γ'} : ∀ {t : Tr β} {u : Tr γ}, Rel (fun x y => Form (f x) (g y)) t u →
    Form (t.bind f) (u.bind g)
  | .leaf _, .leaf _, h => h
  | .leaf _, .node _ _ _, h => h.elim
  | .node _ _ _, .leaf _, h => h.elim
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e, form_bind h₁, form_bind h₂⟩

theorem form_map {f : β → β'} {g : γ → γ'} : ∀ {t : Tr β} {u : Tr γ}, Form (t.map f) (u.map g) → Form t u
  | .leaf _, .leaf _, _ => trivial
  | .leaf _, .node _ _ _, h => h.elim
  | .node _ _ _, .leaf _, h => h.elim
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e, form_map h₁, form_map h₂⟩

/-- If each end counts `1` or `N`, and all together count `N`, they are `N` ends, or one. -/
theorem ones {f : β → Nat} {N : Nat} (i : 1 ≤ N) : ∀ {t : Tr β}, (∀ y, t.Mem y → f y = 1 ∨ f y = N) →
    t.size ≤ t.sum f ∧ (t.sum f = t.size ∨ N + t.size ≤ t.sum f + 1)
  | .leaf y, h => by
    rcases h y rfl with e | e
    · exact ⟨Nat.le_of_eq e.symm, .inl e⟩
    · exact ⟨Nat.le_trans i (Nat.le_of_eq e.symm), .inr (Nat.le_of_eq (congrArg (· + 1) e.symm))⟩
  | .node _ l r, h => by
    obtain ⟨a, a'⟩ := ones i fun y hy => h y (.inl hy)
    obtain ⟨b, b'⟩ := ones i fun y hy => h y (.inr hy)
    refine ⟨Nat.add_le_add a b, ?_⟩
    rcases a' with a' | a'
    · rcases b' with b' | b'
      · exact .inl (both₂ (· + ·) a' b')
      · refine .inr ?_
        show N + (l.size + r.size) ≤ l.sum f + r.sum f + 1
        omega
    · refine .inr ?_
      show N + (l.size + r.size) ≤ l.sum f + r.sum f + 1
      omega

end Forms

/-! ## After a run of `x₂` -/

/-- What is left of `x₁`. -/
def left₁ (W : World S) (y : Bool × S) : Tr Bool := res (W.ask false y.2)

theorem two_left {t : S} (h : seen W P [.res, .fld false] t = seen W P' [.res, .fld false] t) :
    (run W P t).bind (left₁ W) = (run W P' t).bind (left₁ W) := by
  have go : ∀ P : Pc, (seen W P [.res, .fld false] t).map (fun q => q.getD 1 false) = (run W P t).bind (left₁ W) := by
    intro P
    show ((run W P t).bind fun x => ((W.ask false x.2).bind fun z => Tr.leaf [z.1]).map (x.1 :: ·)).map _ = _
    unfold map
    rw [bind_bind]
    refine bind_congr fun x _ => ?_
    rw [bind_bind, bind_bind]
    rfl
  rw [← go P, h, go P']

theorem size_left (y : Bool × S) : (left₁ W y).size = (W.ask false y.2).size := size_map _ _

/-- An end after a run of `x₂` has read `x₁`, or is where it started. -/
theorem left_or {t : S} (k : Kn W true w t) {y : Bool × S} (hy : (run W P t).Mem y) :
    (left₁ W y).size = 1 ∨ (left₁ W y).size = (W.ask false t).size := by
  rw [size_left]
  rcases reach (l := false) k hy with e | ⟨v, hv⟩
  · rw [e]; exact .inr rfl
  · exact .inl (Knows.size ⟨v, kn_of_mem hv⟩)

/-- **After a run of `x₂` the other piece goes on with as many ends as there are ways to read `x₁`.** -/
theorem off_known {n : Nat} {t : S} (big : 2 ≤ n) (ne : ¬ (W.ask false t).size = n) : ∀ {D D' : Tr (Bool × S)},
    (∀ y, D.Mem y → (left₁ W y).size = 1 ∨ (left₁ W y).size = (W.ask false t).size) →
    (∀ y, D'.Mem y → (left₁ W y).size = 1 ∨ (left₁ W y).size = (W.ask false t).size) →
    D.bind (left₁ W) = D'.bind (left₁ W) → Off n D D' → Form D D' := by
  have one : ∀ {y : Bool × S} {D : Tr (Bool × S)}, ((left₁ W y).size = 1 ∨ (left₁ W y).size = (W.ask false t).size) →
      (∀ y, D.Mem y → (left₁ W y).size = 1 ∨ (left₁ W y).size = (W.ask false t).size) →
      left₁ W y = D.bind (left₁ W) → D.size = n → False := fun {y D} a b e h => by
    have e := (congrArg size e).trans (sum_bind _ _ D)
    change (left₁ W y).size = D.sum fun y => (left₁ W y).size at e
    obtain ⟨c, c' | c'⟩ := ones (size_pos _) b <;> rcases a with a | a <;> omega
  intro D
  induction D with
  | leaf y =>
    intro D' a b e h
    match D' with
    | .leaf _ => trivial
    | .node _ _ _ => exact (one (a y rfl) b e h).elim
  | node p l r h₁ h₂ =>
    intro D' a b e h
    match D' with
    | .leaf y => exact (one (b y rfl) a e.symm h).elim
    | .node _ _ _ =>
      injection e with _ e₁ e₂
      exact ⟨h.1, h₁ (fun y hy => a y (.inl hy)) (fun y hy => b y (.inl hy)) e₁ h.2.1,
        h₂ (fun y hy => a y (.inr hy)) (fun y hy => b y (.inr hy)) e₂ h.2.2⟩

/-- After a run of `x₂` a piece that asks for it goes on with the part for its value. -/
theorem run_kn {t : S} (k : Kn W true w t) (A B : Pc) : run W (.ask true A B) t = run W (cond w B A) t := by
  show (W.ask true t).bind (fun x => cond x.1 (run W B x.2) (run W A x.2)) = _
  rw [show W.ask true t = _ from k]
  cases w <;> rfl

/-- If the trees have one form, both have read `x₁` or none has. -/
theorem form_reads {t : S} : ∀ {D D' : Tr (Bool × S)}, Form D D' → D.bind (left₁ W) = D'.bind (left₁ W) →
    (∀ y, D.Mem y → Knows W false y.2) → ∀ y, D'.Mem y → Knows W false y.2
  | .leaf _, .leaf y', _, e, k, y, hy => by
    cases hy
    refine knows_of_size ?_
    rw [← size_left, ← show left₁ W _ = left₁ W y' from e, size_left]
    exact Nat.le_of_eq (k _ rfl).size
  | .leaf _, .node _ _ _, h, _, _, _, _ => h.elim
  | .node _ _ _, .leaf _, h, _, _, _, _ => h.elim
  | .node _ _ _, .node _ _ _, ⟨_, h₁, h₂⟩, e, k, y, hy => by
    injection e with _ e₁ e₂
    exact hy.elim (form_reads (t := t) h₁ e₁ (fun y hy => k y (.inl hy)) y)
      (form_reads (t := t) h₂ e₂ (fun y hy => k y (.inr hy)) y)

theorem reads_form : ∀ {D D' : Tr (Bool × S)}, D.bind (left₁ W) = D'.bind (left₁ W) →
    (∀ y, D.Mem y → Knows W false y.2) → (∀ y, D'.Mem y → Knows W false y.2) → Form D D' := by
  have leaf_ : ∀ {y : Bool × S} {D : Tr (Bool × S)}, Knows W false y.2 → 2 ≤ D.size → ¬ left₁ W y = D.bind (left₁ W) :=
    fun {y D} k two e => by
      have e := (congrArg size e).trans (sum_bind _ _ D)
      change (left₁ W y).size = D.sum fun y => (left₁ W y).size at e
      have d : D.size ≤ D.sum fun y => (left₁ W y).size := sum_le fun _ _ => size_pos _
      rw [size_left, k.size] at e
      omega
  intro D
  induction D with
  | leaf y =>
    intro D' e k _
    match D' with
    | .leaf _ => trivial
    | .node p l r => exact (leaf_ (k y rfl) (size_node p l r) e).elim
  | node p l r h₁ h₂ =>
    intro D' e k k'
    match D' with
    | .leaf y => exact (leaf_ (k' y rfl) (size_node p l r) e.symm).elim
    | .node _ _ _ =>
      injection e with e₀ e₁ e₂
      exact ⟨e₀, h₁ e₁ (fun y hy => k y (.inl hy)) fun y hy => k' y (.inl hy),
        h₂ e₂ (fun y hy => k y (.inr hy)) fun y hy => k' y (.inr hy)⟩

/-- A piece that has always read `x₁` after one run of `x₂` that leaves it open, has after each one. -/
theorem reads_other {t u : S} (kt : Kn W true w t) (ku : Kn W true w u) (open_ : ¬ Knows W false t)
    (h : ∀ y, (run W P t).Mem y → Knows W false y.2) : ∀ y, (run W P u).Mem y → Knows W false y.2 := fun y hy => by
  by_cases k : Knows W false y.2
  · exact k
  · obtain ⟨_, i⟩ := skip_known (l := false) hy k (ku.run hy)
    obtain ⟨b, hb⟩ := mem_of_skip (l := false) kt i
    exact (open_ (h _ hb)).elim

/-- **If the trees of two pieces have one form after one run of `x₂` that leaves `x₁` open, they have after each one**
with the same value. -/
theorem form_known {t u : S} (kt : Kn W true w t) (ku : Kn W true w u) (open_ : ¬ Knows W false t) : ∀ {P P' : Pc},
    (run W P t).bind (left₁ W) = (run W P' t).bind (left₁ W) →
    (run W P u).bind (left₁ W) = (run W P' u).bind (left₁ W) →
    Form (run W P t) (run W P' t) → Form (run W P u) (run W P' u) := by
  have first : ∀ {A B P' : Pc}, (run W (.ask false A B) t).bind (left₁ W) = (run W P' t).bind (left₁ W) →
      (run W (.ask false A B) u).bind (left₁ W) = (run W P' u).bind (left₁ W) →
      Form (run W (.ask false A B) t) (run W P' t) → Form (run W (.ask false A B) u) (run W P' u) :=
    fun {A B _} a b f => reads_form b (asks false A B u)
      (reads_other kt ku open_ (form_reads (t := t) f a (asks false A B t)))
  have turn : ∀ {β γ : Type} {t : Tr β} {u : Tr γ}, Form t u → Form u t := fun f => f.symm
  intro P
  induction P with
  | done b =>
    intro P'
    induction P' with
    | done _ => exact fun _ _ _ => trivial
    | toss _ _ _ _ _ => exact fun _ _ f => f.elim
    | ask m A B hA hB =>
      cases m
      · exact fun a b f => turn (first a.symm b.symm (turn f))
      · rw [run_kn kt, run_kn ku]
        cases w
        · exact hA
        · exact hB
  | toss p A B hA hB =>
    intro P'
    induction P' with
    | done _ => exact fun _ _ f => f.elim
    | toss _ _ _ _ _ =>
      intro a b f
      injection a with _ a₁ a₂
      injection b with _ b₁ b₂
      exact ⟨f.1, hA a₁ b₁ f.2.1, hB a₂ b₂ f.2.2⟩
    | ask m A B hA hB =>
      cases m
      · exact fun a b f => turn (first a.symm b.symm (turn f))
      · rw [run_kn kt, run_kn ku]
        cases w
        · exact hA
        · exact hB
  | ask m A B hA hB =>
    intro P'
    cases m
    · exact first
    · rw [run_kn kt, run_kn ku]
      cases w
      · exact hA
      · exact hB

/-! ## The same tree on both sides -/

/-- What the ends of a tree show. -/
def shows (W : World S) (D : Tr (Bool × S)) : Tr (Tr (Bool × Bool)) := D.map fun y => look W y.2

theorem size_look {t : S} (k : Knows W true t) : (look W t).size = (W.ask false t).size := by
  obtain ⟨w, k⟩ := k
  exact (sum_bind _ _ _).trans (sum_congr fun z hz => (size_map _ _).trans (Knows.size ⟨w, k.keep hz⟩))

theorem look_left {t u : S} (kt : Kn W true w t) (ku : Kn W true w u) (e : look W t = look W u) :
    res (W.ask false t) = res (W.ask false u) := by
  have go : ∀ {t : S}, Kn W true w t → (look W t).map Prod.fst = res (W.ask false t) := fun k =>
    (bind_bind _ _ _).trans (bind_congr fun z hz => by
      rw [show W.ask true z.2 = _ from k.keep hz]; rfl)
  rw [← go kt, e, go ku]

/-- The two trees of a place agree but for `n` ends, if no piece ends where it knows `x₂` and the other one goes on. -/
theorem Places.off {n : Nat} (no : ∀ x D, ¬ Stop W s R R' x D) (no' : ∀ x D, ¬ Stop W s R' R x D)
    (h : ∀ x D, Cut W s R R' x D → D.size = n) (h' : ∀ x D, Cut W s R' R x D → D.size = n) :
    ∀ {D D' : Tr (Bool × S)}, Places W s R R' D D' → Off n D D'
  | .leaf _, .leaf _, _ => trivial
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e, h₁.off no no' h h', h₂.off no no' h h'⟩
  | .leaf _, .node _ _ _, c => c.elim (fun c => (no _ _ c).elim) (h _ _)
  | .node _ _ _, .leaf _, c => c.elim (fun c => (no' _ _ c).elim) (h' _ _)

/-- Trees of one form agree. -/
theorem Places.same : ∀ {D D' : Tr (Bool × S)}, Places W s R R' D D' → Form D D' → res D = res D'
  | .leaf _, .leaf _, h, _ => congrArg Tr.leaf h.1.1
  | .leaf _, .node _ _ _, _, f => f.elim
  | .node _ _ _, .leaf _, _, f => f.elim
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩, ⟨_, f₁, f₂⟩ => by
    show Tr.node _ _ _ = Tr.node _ _ _
    rw [e]
    exact both₂ _ (h₁.same f₁) (h₂.same f₂)

theorem res_rerun (x : Bool × S) : (rerun W R x).map (fun q => q.getD 1 false) = res (run W R x.2) := by
  show (((run W R x.2).bind fun y => (Tr.leaf []).map (y.1 :: ·)).map (x.1 :: ·)).map _ = _
  unfold map
  rw [bind_bind, bind_bind]
  rfl

theorem Cut.below {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) :
    res (run W R s) = D.bind fun y => res (run W R' y.2) := by
  have := congrArg (Tr.map fun q => q.getD 1 false) c.reruns
  rw [res_rerun, c.start] at this
  exact this.trans ((bind_bind _ _ _).trans (bind_congr fun y _ => res_rerun y))

/-- **If each piece ends at the start where the other one goes on, and the two trees which go on show the same**, then
each of their ends that leaves `x₁` open leaves as many ways to read it as the tree has ends. -/
theorem same_ends (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (no : ∀ x D, ¬ Stop W s R R' x D)
    (no' : ∀ x D, ¬ Stop W s R' R x D) {x x' : Bool × S} {D D' : Tr (Bool × S)} (c : Cut W s R R' x D)
    (c' : Cut W s R' R x' D') (e : shows W D = shows W D') (h : ∀ x D₁, Cut W s R R' x D₁ → D₁.size = D.size)
    (h' : ∀ x D₁, Cut W s R' R x D₁ → D₁.size = D.size) :
    ∀ q, (shows W D).Mem q → Waits q → q.size = D.size := by
  intro q hq big
  obtain ⟨y₀, hy₀, rfl⟩ := mem_map.mp hq
  have kD := c.knows o l
  have kD' := c'.knows o l
  have pl := places l hR c.apart
  -- after a run of `x₂`
  have after : ∀ y, D.Mem y → ¬ Knows W false y.2 →
      (run W R' y.2).bind (left₁ W) = (run W R y.2).bind (left₁ W) := fun y hy n => by
    rcases (c.past y hy).2 with k | ⟨t, ht, e⟩
    · exact (n k).elim
    · rw [← e]; exact two_left (hR.symm.two t ht)
  change 2 ≤ (look W y₀.2).size at big
  rw [size_look ⟨w, kD y₀ hy₀⟩] at big ⊢
  have open₀ : ¬ Knows W false y₀.2 := fun k => absurd big (by rw [k.size]; decide)
  refine Decidable.byContradiction fun ne => ?_
  -- below each pair of ends
  have off := off_to (f := Prod.fst) (g := Prod.fst) (pl.off no no' h h')
  change Off D.size (res _) (res _) at off
  rw [c.below, c'.below] at off
  have pairs := off_below (rel_map e) off
  have swap : ∀ {y y' : Bool × S}, D.Mem y → D'.Mem y' → look W y.2 = look W y'.2 →
      res (run W R y'.2) = res (run W R y.2) := fun hy hy' e =>
    (alike (l := false) (kD _ hy) (kD' _ hy') (look_left (kD _ hy) (kD' _ hy') e)).symm
  have off₀ : Form (run W R' y₀.2) (run W R y₀.2) := by
    obtain ⟨y', hy', e', off⟩ := pairs.partner hy₀
    rw [swap hy₀ hy' e'] at off
    exact off_known c.two ne (fun y hy => left_or (kD _ hy₀) hy) (fun y hy => left_or (kD _ hy₀) hy)
      (after y₀ hy₀ open₀) (off_map off)
  refine c.apart (pl.same (form_map (f := Prod.fst) (g := Prod.fst) ?_))
  change Form (res _) (res _)
  rw [c.below, c'.below]
  refine form_bind (pairs.imp fun y y' hy hy' ⟨e', _⟩ => ?_)
  rw [swap hy hy' e']
  have back : ∀ {t u : Tr (Bool × S)}, Form t u → Form (res t) (res u) := fun f =>
    form_bind (f.imp fun _ _ _ _ _ => trivial)
  by_cases k : Knows W false y.2
  · -- both fields are known
    obtain ⟨v, k⟩ := k
    have m : (look W s).Mem (v, w) := by
      rw [← c.start, look_same c.rests]
      exact mem_bind.mpr ⟨y, hy, by rw [look_known k (kD y hy)]; rfl⟩
    obtain ⟨z, hz, m⟩ := mem_bind.mp m
    obtain ⟨u, _, e⟩ := mem_map.mp m
    have ez : z.1 = v := by injection e with e; exact e.symm
    have kz := o.settled l hz
    have go : ∀ P : Pc, res (run W P y.2) = res (run W P z.2) := fun P =>
      alike (l := false) (kD y hy) kz (by
        rw [show W.ask false y.2 = _ from k, show W.ask false z.2 = _ from kn_of_mem hz, ez]; rfl)
    rw [go R', go R, hR.onetwo z hz _ kz.mem]
    exact rel_refl fun _ _ => trivial
  · exact back (form_known (kD _ hy₀) (kD _ hy) open₀ (after y₀ hy₀ open₀) (after y hy k) off₀)

end Cleap.Trace.Obs.FieldsEnv.Nine
