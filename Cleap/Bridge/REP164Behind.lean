import Cleap.Bridge.REP155Places

/-!
# Cleap.Bridge.REP164Behind: the tree that goes on is that of one piece behind a part of `x₂` (step REP164)

Brief REP164 of the work packages after #1379 (#1440); doc/DESIGN.md D24, D33, Q22. Two pieces pass the nine tests, one
of them ends at the start, and the other one goes on there. Its ends show together what the start shows. Steps REP122
to REP155 looked at all trees that do. But most of them are the tree of no piece: the other piece doesn't know which run
of `x₂` it has seen, so it goes on alike behind each of them. This is a condition on one tree and needs no numbers.

* `Follows`: the tree `D` is that of one piece behind a part of `x₂`, or all its ends know `x₁`.
* `Rides`, `rides`: it is so wherever one piece ends at the start and the other one goes on.
* `Suffice`, **`nine_follow`**: so the condition of step REP113 is needed only for such trees.
* `plain`: the tree of a piece that knows both fields. `own`: what it can be, if a tree is that of a piece after a run
  of `x₂`. `own_mem`: none is missing.
* **`Held`**: a tree that can go on, decided from what its ends show. `held_of`.
* **`Free₂`**, `Decided`, **`free_env`**: if no tree with too few ends is `Held`, nine tests are enough.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P P' : Pc} {v w : Bool}

/-! ## One piece behind a part of `x₂` -/

theorem In.mem {β : Type} {t : Tr β} {y : β} (h : t.Mem y) : ∀ {u : Tr β}, In t u → u.Mem y
  | .leaf _, i => by cases (show t = _ from i); exact h
  | .node _ _ _, i => by
    rcases i with rfl | i | i
    · exact h
    · exact .inl (i.mem h)
    · exact .inr (i.mem h)

/-- **The tree `D` is that of one piece behind a part of `x₂`**, or all its ends know `x₁`. -/
def Follows (W : World S) (s : S) (D : Tr (Bool × S)) : Prop :=
  (∃ (t : Tr (Bool × S)) (N : Pc), In t (W.ask true s) ∧ D = t.bind fun y => run W N y.2) ∨
    ∀ y, D.Mem y → Knows W false y.2

theorem follows_ask (o : One W s w) (A B : Pc) : Follows W s (run W (.ask true A B) s) :=
  .inl ⟨W.ask true s, cond w B A, in_self _, bind_congr fun y hy => by rw [o y hy]; cases w <;> rfl⟩

theorem Follows.sides {p : Option Nat} {l r : Tr (Bool × S)} (h : Follows W s (.node p l r)) :
    Follows W s l ∧ Follows W s r := by
  rcases h with ⟨t, N, i, e⟩ | h
  · match t with
    | .node q a b =>
      injection e with _ e₁ e₂
      exact ⟨.inl ⟨a, N, (in_sides i).1, e₁⟩, .inl ⟨b, N, (in_sides i).2, e₂⟩⟩
    | .leaf y =>
      have k : Kn W true y.1 y.2 := kn_of_mem (i.mem (t := .leaf y) rfl)
      change Tr.node p l r = run W N y.2 at e
      induction N with
      | done _ => exact nomatch e
      | toss q A B _ _ =>
        injection e with _ e₁ e₂
        exact ⟨.inl ⟨.leaf y, A, i, e₁⟩, .inl ⟨.leaf y, B, i, e₂⟩⟩
      | ask m A B hA hB =>
        cases m
        · have h := asks (W := W) false A B y.2
          rw [← e] at h
          exact ⟨.inr fun z hz => h z (.inl hz), .inr fun z hz => h z (.inr hz)⟩
        · rw [run_kn k] at e
          revert e
          cases y.1
          · exact hA
          · exact hB
  · exact ⟨.inr fun y hy => h y (.inl hy), .inr fun y hy => h y (.inr hy)⟩

/-- Where one of two trees ends at the start and the other one goes on, it is with such a tree. -/
def Rides (W : World S) (s : S) : Tr (Bool × S) → Tr (Bool × S) → Prop
  | .leaf _, .leaf _ => True
  | .node _ l r, .node _ l' r' => Rides W s l l' ∧ Rides W s r r'
  | .leaf x, .node p l r => x.2 = s → Follows W s (.node p l r)
  | .node p l r, .leaf x => x.2 = s → Follows W s (.node p l r)

theorem Rides.symm : ∀ {D D' : Tr (Bool × S)}, Rides W s D D' → Rides W s D' D
  | .leaf _, .leaf _, _ => trivial
  | .node _ _ _, .node _ _ _, ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩
  | .leaf _, .node _ _ _, h => h
  | .node _ _ _, .leaf _, h => h

/-- The second tree is such a tree, and none of its ends is at the start. -/
theorem rides_of : ∀ {D D' : Tr (Bool × S)}, Follows W s D' → (∀ y, D'.Mem y → ¬ y.2 = s) → Rides W s D D'
  | .leaf _, .leaf _, _, _ => trivial
  | .node _ _ _, .node _ _ _, f, n =>
    ⟨rides_of f.sides.1 fun y hy => n y (.inl hy), rides_of f.sides.2 fun y hy => n y (.inr hy)⟩
  | .leaf _, .node _ _ _, f, _ => fun _ => f
  | .node _ _ _, .leaf x, _, n => fun e => (n x rfl e).elim

theorem Late.open (l : Late W s) : ¬ Knows W false s := fun ⟨_, k⟩ => l.wait (l.settle _ k.mem)

/-- **Wherever one piece ends at the start and the other one goes on, it is with the tree of one piece behind a part of
`x₂`.** -/
theorem rides (o : One W s w) (l : Late W s) : ∀ {P P' : Pc}, Loc W s R R' P P' →
    Rides W s (run W P s) (run W P' s) := by
  have ask_ : ∀ {D : Tr (Bool × S)} {m : Bool} {A B : Pc}, Rides W s D (run W (.ask m A B) s) := fun {D m A B} => by
    cases m
    · exact rides_of (.inr (asks false A B s)) fun y hy e => l.open (e ▸ asks false A B s y hy)
    · exact rides_of (follows_ask o A B) fun y hy e => l.wait (e ▸ asks true A B s y hy)
  intro P
  induction P with
  | done b =>
    intro P' h
    match P', h with
    | .done _, _ => trivial
    | .toss _ _ _, h => exact (not_done h).elim
    | .ask _ _ _, _ => exact ask_
  | toss p A B hA hB =>
    intro P' h
    match P', h with
    | .done _, h => exact (not_done h.symm).elim
    | .toss _ _ _, h => exact ⟨hA h.toss.2.1, hB h.toss.2.2⟩
    | .ask _ _ _, _ => exact ask_
  | ask _ _ _ _ _ => exact fun _ => ask_.symm

/-! ## Only such trees matter -/

/-- **Where `R` ends at the start and `R'` goes on with the tree of one piece behind a part of `x₂`, the ends are
enough.** This is step REP113's `Enough` for fewer trees. -/
def Suffice (W : World S) (s : S) (R R' : Pc) : Prop := ∀ (b : Bool) (D : Tr (Bool × S)), Cut W s R R' (b, s) D →
  Follows W s D → ∀ w, cnt W w (b, s) ≤ D.sum (cnt W w)

theorem Suffice.fewer (hn : ¬ Knows W true s) (a : Suffice W s R R') {x : Bool × S} {D : Tr (Bool × S)}
    (c : Cut W s R R' x D) (f : Follows W s D) : ways W s R' < ways W s R ∧ ∀ w, cnt W w x ≤ D.sum (cnt W w) := by
  obtain ⟨b, t⟩ := x
  obtain rfl : t = s := c.start
  have n := a b D c f
  exact ⟨fewer_ends hn c.mem (fun y hy => (c.past y hy).1) c.rests c.reruns n, n⟩

theorem Cmp.parF (hn : ¬ Knows W true s) (a : Suffice W s R R') (a' : Suffice W s R' R) : ∀ {D D' : Tr (Bool × S)},
    Cmp W s R R' D D' → Rides W s D D' →
    ParE W (skip false · R) (skip false · R') (ways W s R' < ways W s R) (ways W s R < ways W s R') D D'
  | .leaf _, .leaf _, h, _ => h.1
  | .node _ _ _, .node _ _ _, ⟨e, h₁, h₂⟩, ⟨g₁, g₂⟩ => ⟨e, h₁.parF hn a a' g₁, h₂.parF hn a a' g₂⟩
  | .leaf _, .node _ _ _, h, g => h.imp id fun c => a.fewer hn c (g c.start)
  | .node _ _ _, .leaf _, h, g => h.imp id fun c => a'.fewer hn c (g c.start)

/-- The trees of the two pieces have the same ends. -/
theorem same_follow (o : One W s w) (l : Late W s) (a : Suffice W s R R') (a' : Suffice W s R' R)
    (hR : Loc W s R R' R R') : Rel (Like₂ W) (run W R s) (run W R' s) := by
  have p := (cmp l hR hR id).parF l.wait a a' (rides o l hR)
  have q := p.symm
  have up : ¬ ways W s R < ways W s R' → ways W s R ≤ ways W s R' := fun n => by
    rw [ways_cnt, ways_cnt]
    exact Nat.add_le_add (p.ways_le hR n false) (p.ways_le hR n true)
  have down : ¬ ways W s R' < ways W s R → ways W s R' ≤ ways W s R := fun n => by
    rw [ways_cnt, ways_cnt]
    exact Nat.add_le_add (q.ways_le hR.symm n false) (q.ways_le hR.symm n true)
  have a : ¬ ways W s R' < ways W s R := fun a => absurd (up (Nat.not_lt.mpr (Nat.le_of_lt a))) (Nat.not_le.mpr a)
  have b : ¬ ways W s R < ways W s R' := fun b => absurd (down (Nat.not_lt.mpr (Nat.le_of_lt b))) (Nat.not_le.mpr b)
  exact rel_of_par (p.par a b) fun w => Nat.le_antisymm (p.ways_le hR b w) (q.ways_le hR.symm a w)

/-- **The nine tests give `y` and `2y` if the ends of these trees are always enough.** -/
theorem nine_follow (o : One W s w) (l : Late W s) (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s)
    (a : Loc W s R R' R R' → Suffice W s R R' ∧ Suffice W s R' R) : Gives W R R' s := by
  have hR := loc_of_nine h
  have r := same_follow o l (a hR).1 (a hR).2 hR
  have e : res (run W R s) = res (run W R' s) := r.bind fun _ _ _ _ e => congrArg _ e.1
  exact gives_of e fun t ht =>
    (after_ends l (fun _ _ c => c.apart e) (fun _ _ c => c.apart e.symm) r hR ht hR id).elim id id

/-! ## What the ends of such a tree show -/

/-- The tree of a piece that knows both fields, without what it gives. -/
def plain (v w : Bool) : Pc → Tr Unit
  | .done _ => .leaf ()
  | .toss p P Q => .node p (plain v w P) (plain v w Q)
  | .ask false P Q => cond v (plain v w Q) (plain v w P)
  | .ask true P Q => cond w (plain v w Q) (plain v w P)

/-- The form of a tree all of whose ends know both fields. -/
def bare : Tr (Tr (Bool × Bool)) → Option (Tr Unit)
  | .leaf (.leaf _) => some (.leaf ())
  | .leaf (.node _ _ _) => none
  | .node p l r => (bare l).bind fun a => (bare r).map (Tr.node p a)

/-- The tree that stands behind each leaf of the first one, if that gives the second one. -/
def strip {β : Type} : Tr β → Tr Unit → List (Tr Unit)
  | .leaf _, f => [f]
  | .node p a b, .node q l r => if p = q then (strip a l).filter (· ∈ strip b r) else []
  | .node _ _ _, .leaf _ => []

/-- **The own trees that a piece can have**, if `q` is left after a run of `x₂`, and the piece goes on there with ends
that show `D`. It ends, it tosses, or it reads `x₁`. -/
def own (q : Tr (Bool × Bool)) : Tr (Tr (Bool × Bool)) → List (Tr Unit)
  | .leaf t => (bare (.leaf t)).toList.flatMap (strip q) ++ if t = q then [.leaf ()] else []
  | .node p l r => (bare (.node p l r)).toList.flatMap (strip q) ++
      (own q l).flatMap fun a => (own q r).map (Tr.node p a)

/-- The own trees that a piece can have, if it goes on with ends that show `D` behind the runs `t` of `x₂`: they are
the same behind each run. -/
def common (W : World S) : Tr (Bool × S) → Tr (Tr (Bool × Bool)) → List (Tr Unit)
  | .leaf y, D => own (look W y.2) D
  | .node _ a b, .node _ l r => (common W a l).filter (· ∈ common W b r)
  | .node _ _ _, .leaf _ => []

theorem strip_mem {β γ : Type} (C : Tr Unit) (g : β → γ) : ∀ t : Tr β, C ∈ strip (t.map g) (t.bind fun _ => C)
  | .leaf _ => List.mem_singleton_self _
  | .node p l r => by
    show C ∈ if p = p then _ else _
    rw [ite_eq_left rfl]
    exact List.mem_filter.mpr ⟨strip_mem C g l, decide_eq_true (strip_mem C g r)⟩

theorem own_bare {q : Tr (Bool × Bool)} {f M : Tr Unit} (m : M ∈ strip q f) : ∀ {D : Tr (Tr (Bool × Bool))},
    bare D = some f → M ∈ own q D
  | .leaf _, e => List.mem_append_left _ (by rw [e]; exact List.mem_flatMap.mpr ⟨f, List.mem_singleton_self _, m⟩)
  | .node _ _ _, e => List.mem_append_left _ (by rw [e]; exact List.mem_flatMap.mpr ⟨f, List.mem_singleton_self _, m⟩)

/-- Where both fields are known. -/
theorem bare_known {t : S} (k : Kn W false v t) (k' : Kn W true w t) : ∀ N : Pc,
    bare (shows W (run W N t)) = some (plain v w N)
  | .done _ => by
    show bare (.leaf (look W t)) = _
    rw [look_known k k']; rfl
  | .toss p A B => by
    show (bare (shows W (run W A t))).bind (fun a => (bare (shows W (run W B t))).map (Tr.node p a)) = _
    rw [bare_known k k' A, bare_known k k' B]; rfl
  | .ask false A B => by
    have a := bare_known k k' A
    have b := bare_known k k' B
    show bare (shows W ((W.ask false t).bind fun x => cond x.1 (run W B x.2) (run W A x.2))) = _
    rw [show W.ask false t = _ from k]
    cases v
    · exact a
    · exact b
  | .ask true A B => by
    have a := bare_known k k' A
    have b := bare_known k k' B
    rw [run_kn k']
    cases w
    · exact a
    · exact b

theorem bare_bind {C : Tr Unit} {f : Bool × S → Tr (Bool × S)} : ∀ {t : Tr (Bool × S)},
    (∀ y, t.Mem y → bare (shows W (f y)) = some C) → bare (shows W (t.bind f)) = some (t.bind fun _ => C)
  | .leaf y, h => h y rfl
  | .node p l r, h => by
    show (bare (shows W (l.bind f))).bind (fun a => (bare (shows W (r.bind f))).map (Tr.node p a)) = _
    rw [bare_bind fun y hy => h y (.inl hy), bare_bind fun y hy => h y (.inr hy)]; rfl

/-- **No own tree is missing.** -/
theorem own_mem {t : S} (k : Kn W true w t) (one : ∀ z, (W.ask false t).Mem z → z.1 = v) : ∀ N : Pc,
    plain v w N ∈ own (look W t) (shows W (run W N t))
  | .done b => by
    refine List.mem_append_right _ ?_
    rw [ite_eq_left rfl]
    exact List.mem_singleton_self _
  | .toss p A B => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, own_mem k one A,
      List.mem_map.mpr ⟨_, own_mem k one B, rfl⟩⟩)
  | .ask true A B => by
    have a := own_mem k one A
    have b := own_mem k one B
    rw [run_kn k]
    cases w
    · exact a
    · exact b
  | .ask false A B => by
    have e : look W t = (W.ask false t).map fun z => (z.1, w) := bind_congr fun z hz => by
      rw [show W.ask true z.2 = _ from k.keep hz]; rfl
    rw [e]
    refine own_bare (strip_mem _ _ _) (bare_bind fun z hz => ?_)
    have kz : Kn W false v z.2 := one z hz ▸ kn_of_mem hz
    rw [one z hz]
    cases v
    · exact bare_known kz (k.keep hz) A
    · exact bare_known kz (k.keep hz) B

theorem common_mem (N : Pc) : ∀ {t : Tr (Bool × S)}, (∀ y, t.Mem y → Kn W true w y.2) →
    (∀ y, t.Mem y → ∀ z, (W.ask false y.2).Mem z → z.1 = v) →
    plain v w N ∈ common W t (shows W (t.bind fun y => run W N y.2))
  | .leaf y, k, one => own_mem (k y rfl) (one y rfl) N
  | .node _ _ _, k, one => List.mem_filter.mpr
      ⟨common_mem N (fun y hy => k y (.inl hy)) fun y hy => one y (.inl hy),
        decide_eq_true (common_mem N (fun y hy => k y (.inr hy)) fun y hy => one y (.inr hy))⟩

/-! ## The condition -/

/-- **A tree that can go on where the other piece ends at the start**, by what its ends show: behind some part of `x₂`
one own tree fits each run. -/
def Held (W : World S) (s : S) (D : Tr (Tr (Bool × Bool))) : Prop := ∃ t ∈ pieces (W.ask true s), ¬ common W t D = []
instance : DecidablePred (Held W s) := fun _ => inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- After each run of `x₂` the field `x₁` always shows `v`. -/
def OneFirst (W : World S) (s : S) (v : Bool) : Prop :=
  ∀ y ∈ leafs (W.ask true s), ∀ z ∈ leafs (W.ask false y.2), z.1 = v
instance : Decidable (OneFirst W s v) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

theorem mem_leafs {β : Type} {y : β} : ∀ {t : Tr β}, t.Mem y → y ∈ leafs t
  | .leaf _, h => List.mem_singleton.mpr h
  | .node _ _ _, h => List.mem_append.mpr (h.imp mem_leafs mem_leafs)

theorem held_of (o : One W s w) (one : OneFirst W s v) {t : Tr (Bool × S)} {N : Pc} (i : In t (W.ask true s)) :
    Held W s (shows W (t.bind fun y => run W N y.2)) :=
  ⟨t, pieces_mem i, List.ne_nil_of_mem (common_mem (v := v) (w := w) N
    (fun y hy => o y (i.mem hy) ▸ kn_of_mem (i.mem hy))
    fun y hy z hz => one y (mem_leafs (i.mem hy)) z (mem_leafs hz))⟩

/-- **The condition on the environment**: both fields show one value each, `x₁` has at least as many ways as `x₂` has
runs, and no tree with too few ends can be that of one piece behind a part of `x₂`. -/
structure Free (W : World S) (s : S) (v w : Bool) : Prop where
  first : OneFirst W s v
  one : One W s w
  more : (W.ask true s).size ≤ (look W s).size
  none : ∀ D ∈ onward W s w, D.size < (W.ask true s).size → ¬ Held W s D

instance [Decidable (One W s w)] : Decidable (Free W s v w) :=
  decidable_of_iff (OneFirst W s v ∧ One W s w ∧ (W.ask true s).size ≤ (look W s).size ∧
      ∀ D ∈ onward W s w, D.size < (W.ask true s).size → ¬ Held W s D)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- **Then the ends of these trees are enough**, for any two pieces that pass the tests. -/
theorem free_suffice (h : Free W s v w) (l : Late W s) : Suffice W s R R' := by
  intro b D c f u
  have o := h.one
  by_cases e : u = w
  · subst e
    rw [cnt_start_sum, sum_congr (g := fun _ => 1) fun t ht => cnt_kn (o t ht ▸ kn_of_mem ht),
      sum_congr (t := D) (g := fun _ => 1) fun y hy => cnt_kn (c.knows o l y hy)]
    refine Nat.le_of_not_lt fun few => ?_
    rcases f with ⟨t, N, i, rfl⟩ | k
    · exact h.none _ (c.onward o l) (Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _)) few) (held_of o h.first i)
    · refine absurd h.more (Nat.not_le.mpr (Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) few))
      rw [show look W s = D.bind fun y => look W y.2 from c.start ▸ look_same c.rests]
      refine (sum_bind _ _ _).trans (sum_congr fun y hy => ?_)
      obtain ⟨_, k⟩ := k y hy
      rw [look_known k (c.knows o l y hy)]; rfl
  · rw [cnt_start_sum, zero_sum fun t ht => cnt_other (kn_of_mem ht) fun h => e (h.symm.trans (o t ht))]
    exact Nat.zero_le _

/-! ## For programs -/

open KicsLean Uses

variable {d : Tm [] Duo} {e e' : Part}

/-- **The condition `Free`**, for a program. -/
def Free₂ (d : Tm [] Duo) : Prop := ∃ v w, Free (world₂ d) empty v w
instance : Decidable (Free₂ d) := inferInstanceAs (Decidable (∃ _ _, _))

/-- **In one environment of this kind nine tests give `y` and `2y`**, wherever the pieces toss. -/
theorem free_env (k : Free₂ d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  have ⟨_, _, k⟩ := k
  env_of (fun _ _ _ _ all => (leaves_or _ _).elim (fun l => nine_give l all) fun l =>
    nine_follow k.one l all fun _ => ⟨free_suffice k l, free_suffice k l⟩) h

/-- **The environments for which nine tests are proved to do**: those of step REP155, and the kind of this step. -/
def Decided (d : Tm [] Duo) : Prop := Placed d ∨ Free₂ d

theorem decided_env (k : Decided d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  k.elim (placed_env · h) (free_env · h)

end Cleap.Trace.Obs.FieldsEnv.Nine
