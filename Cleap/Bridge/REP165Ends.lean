import Cleap.Bridge.REP164Behind

/-!
# Cleap.Bridge.REP165Ends: where a piece ends that has read `x₂` and not `x₁` (step REP165)

Brief REP165 of the work packages after #1379 (#1440); doc/DESIGN.md D24, D33, Q22. Two pieces pass the nine tests, and
one of them ends at the start where the other one goes on with too few ends. What the earlier steps leave open are
trees whose counts allow this. This module asks for the place of some ends which those counts leave out: a piece has
read `x₂`, not `x₁`, and ends where the tree `q` is left. What does the other piece do there?

* `hits_start`: how many such ends a piece has. No bound any more, but an equation.
* **`Places.meet`**: either both pieces end in one such place, or each such end lies inside a tree that goes on where
  the other piece ends at the start.
* `same_skips`: in the first case the pieces have equally many own runs without `x₁`, and they do the same behind `q`.
* `lone_met`, `twin_met`: in the second case the counts have no solution.
* **`Blocked`**, `not_few`: the condition on one tree that goes on, by what its ends show. Each end counts once.
* **`Met₂`**, **`met_env`**: the condition on an environment, for programs.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P : Pc} {v w : Bool} {ω : Wt} {q : Tr (Bool × Bool)}

/-! ## The ends where `q` is left -/

theorem hits_known (big : Waits q) {v : Bool} {t : S} (k : Kn W true v t) (b : Bool) : ∀ P : Pc,
    wsum ω (hits W q) (run W P t) = wskip ω v P * hits W q (b, t)
  | .done _ => (Nat.one_mul _).symm
  | .toss p A B => by
    show _ * _ + _ * _ = (_ + _) * _
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, ← hits_known big k b A, ← hits_known big k b B]
  | .ask false A B => by
    rw [wsum_zero fun y hy => hits_zero big (asks false A B t y hy)]
    exact (Nat.zero_mul _).symm
  | .ask true A B => by
    rw [wsum_ask, k.wsum]
    cases v
    · exact hits_known big k b A
    · exact hits_known big k b B

/-- **How often a piece ends where `q` is left**: once for each run of `x₂` that leaves `q`, and each own run without
`x₁` that does not end at the start. -/
theorem hits_start (o : One W s w) (l : Late W s) (big : Waits q) : ∀ P : Pc, wsum ω (hits W q) (run W P s) +
    wsum ω (hits W q) (W.ask true s) * early W s ω P = wsum ω (hits W q) (W.ask true s) * wskip ω w P
  | .done b => by
    have a : wsum ω (hits W q) (run W (.done b) s) = 0 := ite_eq_right fun h => l.wait h.1
    have b : early W s ω (.done b) = 1 := opens_not l.wait
    rw [a, b, Nat.zero_add]; rfl
  | .toss p A B => by
    have a := congrArg (ω p false * ·) (hits_start o l big A)
    have b := congrArg (ω p true * ·) (hits_start o l big B)
    show (_ * _ + _ * _) + _ * (_ * _ + _ * _) = _ * (_ * _ + _ * _)
    simp only [Nat.mul_add] at a b ⊢
    rw [Nat.mul_left_comm (wsum ω (hits W q) (W.ask true s)), Nat.mul_left_comm (wsum ω (hits W q) (W.ask true s)),
      Nat.mul_left_comm (wsum ω (hits W q) (W.ask true s)), Nat.mul_left_comm (wsum ω (hits W q) (W.ask true s)),
      Nat.add_add_add_comm]
    exact both₂ (· + ·) a b
  | .ask false A B => by
    have a : wsum ω (hits W q) (run W (.ask false A B) s) = 0 :=
      wsum_zero fun y hy => hits_zero big (asks false A B s y hy)
    have b : early W s ω (.ask false A B) = 0 := wsum_zero fun y hy => by
      obtain ⟨t, ht, hy⟩ := mem_ask.mp hy
      exact opens_kn ((l.settle t ht).run hy)
    rw [a, b]; rfl
  | .ask true A B => by
    have e : wskip ω w (.ask true A B) = wskip ω w (cond w B A) := by cases w <;> rfl
    have b : early W s ω (.ask true A B) = 0 := wsum_zero fun y hy => opens_kn (asks true A B s y hy)
    rw [b, Nat.mul_zero, Nat.add_zero, wsum_ask, e, Nat.mul_comm, ← wsum_mul]
    refine wsum_congr fun t ht => ?_
    have k := kn_of_mem ht
    rw [o t ht] at k ⊢
    exact hits_known big k t.1 _

/-- Both pieces end in one place, have read `x₂`, and leave `q`. -/
structure Meet (W : World S) (s : S) (R R' : Pc) (q : Tr (Bool × Bool)) (x x' : Bool × S) : Prop where
  mem : (run W R s).Mem x
  mem' : (run W R' s).Mem x'
  knows : Knows W true x.2
  knows' : Knows W true x'.2
  left : look W x.2 = q
  left' : look W x'.2 = q
  reruns : rerun W R x = rerun W R' x'

/-- **Both pieces end in one place where `q` is left, or each such end lies in a tree that goes on** where the other
piece ends at the start. All these trees have `c` such ends. -/
theorem Places.meet (l : Late W s) {c : Nat} (no : ∀ x D, ¬ Stop W s R R' x D) (no' : ∀ x D, ¬ Stop W s R' R x D)
    (h : ∀ x D, Cut W s R R' x D → Follows W s D → wsum unit (hits W q) D = c)
    (h' : ∀ x D, Cut W s R' R x D → Follows W s D → wsum unit (hits W q) D = c) : ∀ {G G' : Tr (Bool × S)},
    Places W s R R' G G' → Rides W s G G' → (∀ x, G.Mem x → (run W R s).Mem x) →
    (∀ x, G'.Mem x → (run W R' s).Mem x) → G.bind (rest W) = G'.bind (rest W) →
    G.bind (rerun W R) = G'.bind (rerun W R') → (∃ x x', Meet W s R R' q x x') ∨
      wsum unit (hits W q) G = c * wsum unit (opens W) G' ∧ wsum unit (hits W q) G' = c * wsum unit (opens W) G
  | .leaf x, .leaf x', pl, _, k, k', a, b => by
    have e : look W x.2 = look W x'.2 := look_same (D := .leaf x') a
    by_cases g : look W x.2 = q
    · exact .inl ⟨x, x', k x rfl, k' x' rfl, pl.2.1, pl.2.2, g, e ▸ g, b⟩
    · refine .inr ⟨?_, ?_⟩
      · rw [show wsum unit (hits W q) (Tr.leaf x) = 0 from ite_eq_right fun h => g h.2,
          show wsum unit (opens W) (Tr.leaf x') = 0 from opens_kn pl.2.2]; rfl
      · rw [show wsum unit (hits W q) (Tr.leaf x') = 0 from ite_eq_right fun h => g (e.trans h.2),
          show wsum unit (opens W) (Tr.leaf x) = 0 from opens_kn pl.2.1]; rfl
  | .node p _ _, .node _ _ _, ⟨_, p₁, p₂⟩, ⟨f₁, f₂⟩, k, k', a, b => by
    injection a with _ a₁ a₂
    injection b with _ b₁ b₂
    rcases p₁.meet l no no' h h' f₁ (fun x hx => k x (.inl hx)) (fun x hx => k' x (.inl hx)) a₁ b₁ with m | ⟨x, y⟩
    · exact .inl m
    rcases p₂.meet l no no' h h' f₂ (fun x hx => k x (.inr hx)) (fun x hx => k' x (.inr hx)) a₂ b₂ with m | ⟨x', y'⟩
    · exact .inl m
    refine .inr ⟨?_, ?_⟩
    · show 1 * _ + 1 * _ = c * (1 * _ + 1 * _)
      rw [x, x', Nat.mul_add]; simp only [Nat.one_mul]
    · show 1 * _ + 1 * _ = c * (1 * _ + 1 * _)
      rw [y, y', Nat.mul_add]; simp only [Nat.one_mul]
  | .leaf x, .node p u u', pl, f, _, _, _, _ => by
    rcases pl with pl | pl
    · exact (no _ _ pl).elim
    · have n : ¬ Knows W true x.2 := pl.start ▸ l.wait
      refine .inr ⟨?_, ?_⟩
      · rw [show wsum unit (hits W q) (Tr.leaf x) = 0 from ite_eq_right fun h => n h.1,
          wsum_zero (f := opens W) fun y hy => opens_kn (pl.past y hy).1]; rfl
      · rw [h _ _ pl (f pl.start), show wsum unit (opens W) (Tr.leaf x) = 1 from opens_not n, Nat.mul_one]
  | .node p u u', .leaf x, pl, f, _, _, _, _ => by
    rcases pl with pl | pl
    · exact (no' _ _ pl).elim
    · have n : ¬ Knows W true x.2 := pl.start ▸ l.wait
      refine .inr ⟨?_, ?_⟩
      · rw [h' _ _ pl (f pl.start), show wsum unit (opens W) (Tr.leaf x) = 1 from opens_not n, Nat.mul_one]
      · rw [show wsum unit (hits W q) (Tr.leaf x) = 0 from ite_eq_right fun h => n h.1,
          wsum_zero (f := opens W) fun y hy => opens_kn (pl.past y hy).1]; rfl

/-- If no tree of one piece goes on where `R'` ends at the start, `R'` never ends there. -/
theorem Places.none (no : ∀ x D, Cut W s R' R x D → ¬ Follows W s D) : ∀ {G G' : Tr (Bool × S)},
    Places W s R R' G G' → Rides W s G G' → wsum ω (opens W) G' = 0
  | .leaf _, .leaf _, c, _ => opens_kn c.2.2
  | .node _ _ _, .node _ _ _, ⟨_, c₁, c₂⟩, ⟨f₁, f₂⟩ => by
    unfold wsum
    rw [c₁.none no f₁, c₂.none no f₂, Nat.mul_zero, Nat.mul_zero]
  | .leaf _, .node _ _ _, c, _ => wsum_zero fun y hy =>
      opens_kn (c.elim (fun c => c.knows.imp fun _ h => h.2 y hy) fun c => (c.past y hy).1)
  | .node _ _ _, .leaf _, c, f =>
      c.elim (fun c => opens_kn (c.knows.imp fun _ h => h.1)) fun c => (no _ _ c (f c.start)).elim

/-! ## Both pieces end in one such place -/

/-- **Then the pieces have equally many own runs without `x₁`.** -/
theorem same_skips (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (big : Waits q) {x x' : Bool × S}
    (m : Meet W s R R' q x x') : wskip unit w R = wskip unit w R' := by
  have kn : ∀ {P : Pc} {x : Bool × S}, (run W P s).Mem x → Knows W true x.2 → Kn W true w x.2 :=
    fun h ⟨_, k⟩ => o.val l h k ▸ k
  have k := kn m.mem m.knows
  have k' := kn m.mem' m.knows'
  have size_ : ∀ {x : Bool × S}, Knows W true x.2 → look W x.2 = q → wsize unit (W.ask false x.2) = q.size :=
    fun k e => by rw [wsize_unit, ← size_look k, e]
  have n' : ¬ Knows W false x'.2 := fun h => by
    have := size_ m.knows' m.left'
    rw [h.wsize] at this
    unfold Waits at big
    omega
  have a := wsize_run (ω := unit) k R
  have b := wsize_run (ω := unit) k' R'
  have t : wtotal W x'.2 unit w R = wtotal W x'.2 unit w R' := wtotal_same hR (skip_known (l := false) m.mem' n' k').1
  have f := look_sum (ω := unit) k (D := .leaf x') (fun y hy => by cases hy; exact k')
    (m.left.trans m.left'.symm) fun v => wfull unit (vals false v w) R
  have e : wsize unit (run W R x.2) = wsize unit (run W R' x'.2) := wsize_res (rerun_res m.reruns).2
  rw [size_ m.knows m.left] at a
  rw [size_ m.knows' m.left'] at b
  change _ = wtotal W x'.2 unit w R at f
  change _ = _ + wtotal W x'.2 unit w R' at b
  rw [f] at a
  unfold Waits at big
  obtain ⟨j, e'⟩ : ∃ j, q.size = j + 2 := ⟨q.size - 2, by omega⟩
  rw [e', Nat.mul_add] at a b
  have z : wskip unit w R * (j + 1) = wskip unit w R' * (j + 1) := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos j) z

/-- **Then the same tree can't go on for both pieces**, if its ends leave `q` or know both fields. -/
theorem same_met (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') {x x' : Bool × S} (m : Meet W s R R' q x x')
    {z z' : Bool × S} {D D' : Tr (Bool × S)} (c : Cut W s R R' z D) (c' : Cut W s R' R z' D')
    (e : shows W D' = shows W D) (h : ∀ t ∈ leafs (shows W D), t = q ∨ t.size = 1) : False := by
  have kn : ∀ {P : Pc} {x : Bool × S}, (run W P s).Mem x → Knows W true x.2 → Kn W true w x.2 :=
    fun h ⟨_, k⟩ => o.val l h k ▸ k
  have k := kn m.mem m.knows
  have k' := kn m.mem' m.knows'
  have like : ∀ {t u : S} (P : Pc), Kn W true w t → Kn W true w u → look W t = look W u →
      res (run W P t) = res (run W P u) := fun P kt ku e => alike (l := false) kt ku (look_left kt ku e)
  refine c.apart ?_
  rw [c.below, c'.below]
  refine (rel_map e.symm).bind fun y y' hy hy' e => ?_
  have ky := c.knows o l y hy
  rw [like R (c'.knows o l y' hy') ky e.symm]
  rcases h _ (mem_leafs (mem_map.mpr ⟨y, hy, rfl⟩)) with g | g
  · rw [like R' ky k' (g.trans m.left'.symm), like R ky k (g.trans m.left.symm)]
    exact (rerun_res m.reruns).2.symm
  · -- both fields are known
    obtain ⟨v, kv⟩ : Knows W false y.2 := knows_of_size (Nat.le_of_eq ((size_look ⟨w, ky⟩).symm.trans g))
    have i : (look W s).Mem (v, w) := by
      rw [← c.start, look_same c.rests]
      exact mem_bind.mpr ⟨y, hy, by rw [look_known kv ky]; rfl⟩
    obtain ⟨u, hu, i⟩ := mem_bind.mp i
    obtain ⟨_, _, e⟩ := mem_map.mp i
    have ev : u.1 = v := by injection e with e; exact e.symm
    have ku := o.settled l hu
    have go : ∀ P : Pc, res (run W P y.2) = res (run W P u.2) := fun P =>
      alike (l := false) ky ku (by
        rw [show W.ask false y.2 = _ from kv, show W.ask false u.2 = _ from kn_of_mem hu, ev]; rfl)
    rw [go R', go R, hR.onetwo u hu _ ku.mem]

/-! ## The counts -/

/-- The first piece ends at the start `e` times and never leaves `q`, and its `u` own runs without `x₁` are these ends.
The second one never ends at the start. -/
theorem lone_met {K B n c κ u u' e : Nat} (i : 1 ≤ e) (one : 1 ≤ κ) (ne : ¬ c * B + κ = c * n + κ * B)
    (h₁ : u * K + u' * B + e = u' * n + u * B + K * e) (a : κ * e = κ * u) (b : κ * u' = c * e) : False := by
  obtain rfl := Nat.eq_of_mul_eq_mul_left one a
  rw [Nat.mul_comm e K] at h₁
  have h : u' * B + e = u' * n + e * B := by omega
  have h := congrArg (κ * ·) h
  simp only [Nat.mul_add] at h
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, b, Nat.mul_right_comm, Nat.mul_right_comm c e n, ← Nat.mul_assoc κ e B,
    Nat.mul_right_comm κ e B, ← Nat.add_mul, ← Nat.add_mul] at h
  exact ne (Nat.eq_of_mul_eq_mul_right i h)

/-- Each piece ends where `q` is left only in trees that go on where the other one ends at the start. -/
theorem twin_met {K B n c κ u u' e e' : Nat} (i : 1 ≤ e) (ne : ¬ c * K + κ = κ * n + c * n)
    (h₁ : u * K + u' * B + e = u' * n + u * B + K * e) (h₂ : u' * K + u * B + e' = u * n + u' * B + K * e')
    (a : c * e' + κ * e = κ * u) (b : c * e + κ * e' = κ * u') : False := by
  have h : (u + u') * K + (e + e') = (u + u') * n + K * (e + e') := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have t : κ * (u + u') = (c + κ) * (e + e') := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have i : 1 ≤ e + e' := Nat.le_trans i (Nat.le_add_right ..)
  generalize e + e' = E at h t i
  have h : κ * _ = κ * _ := congrArg (κ * ·) h
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, t, Nat.mul_right_comm,
    Nat.mul_right_comm _ _ n, ← Nat.add_mul, ← Nat.add_mul] at h
  have h := Nat.eq_of_mul_eq_mul_right i h
  simp only [Nat.add_mul] at h
  omega

/-- Two trees with `n` ends each differ in enough places, if `x₂` has `K` runs. -/
def Differs (K n : Nat) (D D' : Tr (Tr (Bool × Bool))) : Prop := (n - 1) * (K - n) < beyond unit D D' * (K - 1)
instance {K n : Nat} {D D' : Tr (Tr (Bool × Bool))} : Decidable (Differs K n D D') :=
  inferInstanceAs (Decidable (_ < _))

/-- Two trees can't differ in so many places if the pieces have equally many own runs without `x₁`. -/
theorem differs_not {K B n b u e : Nat} (i : 1 ≤ u) (j : 1 ≤ K) (k : n ≤ K) (h : (n - 1) * (K - n) < b * (K - 1))
    (h₁ : u * K + u * B + e = u * n + u * B + K * e) (le : u * b ≤ (n - 1) * e) : False := by
  obtain ⟨g, rfl⟩ : ∃ g, K = n + g := ⟨K - n, by omega⟩
  obtain ⟨f, e'⟩ : ∃ f, n + g = f + 1 := ⟨n + g - 1, by omega⟩
  have one : u * g = f * e := by
    have : (n + g) * e = f * e + e := by rw [e', Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_add] at h₁
    omega
  rw [Nat.add_sub_cancel_left, e', Nat.add_sub_cancel] at h
  have h := Nat.mul_lt_mul_of_pos_left h i
  have le := Nat.mul_le_mul_right f le
  rw [Nat.mul_left_comm, one, Nat.mul_comm f e, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  omega

/-- `Bars` with equality. It is enough, since a piece that ends elsewhere has other own runs than those that end at
the start. -/
def BarsLe (B d N n : Nat) : Prop := (B - 1) * (N - n) ≤ (N - 1) * (B - d)
instance (B d N n : Nat) : Decidable (BarsLe B d N n) := inferInstanceAs (Decidable (_ ≤ _))

theorem barsLe_not {K B d N n u u' e : Nat} (two : 2 ≤ K) (lt : e < u) (i : n ≤ N) (j : 2 ≤ N)
    (b : 2 ≤ B) (h : u * K + u' * B + e = u' * d + u * B + K * e) (h' : u' * n + u * N = u + u' * N) :
    ¬ BarsLe B d N n := by
  intro bad
  unfold BarsLe at bad
  have a : u' * B + u < u' * d + u * B := by
    obtain ⟨g, rfl⟩ : ∃ g, u = e + g := ⟨u - e, by omega⟩
    have : 2 * g ≤ K * g := Nat.mul_le_mul_right g two
    rw [Nat.mul_comm (e + g) K, Nat.mul_add] at h
    omega
  obtain ⟨B, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = n + m := ⟨N - n, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, n + m = c + 1 := ⟨n + m - 1, by omega⟩
  rw [Nat.add_sub_cancel_left, hc, Nat.add_sub_cancel, Nat.add_sub_cancel] at bad
  have h' : u' * m = u * c := by
    rw [Nat.mul_add u' n m, hc, Nat.mul_succ] at h'
    omega
  have a : u' * (B + 1 - d) < u * B := by
    by_cases hd : B + 1 ≤ d
    · rw [Nat.sub_eq_zero_of_le hd, Nat.mul_zero]
      exact Nat.mul_pos (by omega) (by omega)
    · obtain ⟨r, hr⟩ : ∃ r, B + 1 = d + r := ⟨B + 1 - d, by omega⟩
      rw [show B + 1 - d = r by omega]
      have e := Nat.mul_add u' d r
      rw [← hr] at e
      rw [Nat.mul_succ u B] at a
      omega
  have x := Nat.mul_lt_mul_of_pos_right a (show 0 < c by omega)
  have y := Nat.mul_le_mul_left u' bad
  rw [Nat.mul_right_comm u B c, ← h'] at x
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm u' B m, Nat.mul_right_comm u' c] at y
  omega

/-! ## The condition on the environment -/

/-- How many ends show `q`. -/
def marks (q : Tr (Bool × Bool)) (D : Tr (Tr (Bool × Bool))) : Nat := wsum unit (fun t => if t = q then 1 else 0) D

theorem hits_marks {D : Tr (Bool × S)} (k : ∀ y, D.Mem y → Knows W true y.2) :
    wsum unit (hits W q) D = marks q (shows W D) :=
  (wsum_congr fun y hy => by
    unfold hits
    by_cases e : look W y.2 = q
    · rw [ite_eq_left ⟨k y hy, e⟩, ite_eq_left e]
    · rw [ite_eq_right fun h => e h.2, ite_eq_right e]).trans (wsum_map _ _ _).symm

section Condition

variable (W : World S) (s : S) (v w : Bool) (q : Tr (Bool × Bool))

/-- The number of runs of `x₂`. -/
abbrev runs₂ : Nat := wsize unit (W.ask true s)
/-- How many of them leave `q`. -/
abbrev leave : Nat := wsum unit (hits W q) (W.ask true s)

/-- All trees of one piece with as many ends as `D` have equally many that leave `q`, if these are too few ends. -/
def Level (D : Tr (Tr (Bool × Bool))) : Prop := ∀ D₁ ∈ onward W s w, D₁.size < (W.ask true s).size →
  Held W s D₁ → wsize unit D₁ = wsize unit D → marks q D₁ = marks q D
instance {D : Tr (Tr (Bool × Bool))} : Decidable (Level W s w q D) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- The trees `D` and `D'` can't go on for the two pieces. Either the counts of the whole pieces refute this. Or they
are the same tree, which step REP132 excludes. Or they have equally many ends, those that leave `q` have no place, and
the two trees are the same or differ enough. -/
def Clash (D D' : Tr (Tr (Bool × Bool))) : Prop :=
  Twin (runs₂ W s) (wboth W s unit) (wsize unit D) (wsize unit D') ∨ SameTree D D' ∨
    wsize unit D' = wsize unit D ∧
      ¬ marks q D * runs₂ W s + leave W s q = leave W s q * wsize unit D + marks q D * wsize unit D ∧
      (D' = D ∧ (∀ t ∈ leafs D, t = q ∨ t.size = 1) ∨ Differs (runs₂ W s) (wsize unit D) D D' ∨
        Differs (runs₂ W s) (wsize unit D) D' D)
instance {D D' : Tr (Tr (Bool × Bool))} : Decidable (Clash W s q D D') := inferInstanceAs (Decidable (_ ∨ _))

/-- **The tree `D` can't go on where the other piece ends at the start**, since an end that leaves `q` has no place. All
ends count once. -/
structure Blocked (D : Tr (Tr (Bool × Bool))) : Prop where
  big : Waits q
  some : 1 ≤ leave W s q
  /-- The piece can't end elsewhere where the other one goes on. -/
  halt : ∀ h ∈ halts W s w, BarsLe (wboth W s unit) (wsize unit D) (wsize unit h.1) (wsize unit h.2)
  level : Level W s w q D
  /-- Only one piece ends at the start. -/
  lone : Lone (runs₂ W s) (wboth W s unit) (wsize unit D) ∨
    ¬ marks q D * wboth W s unit + leave W s q = marks q D * wsize unit D + leave W s q * wboth W s unit
  /-- Both pieces do, and the tree `D'` goes on for the other one. -/
  twin : ∀ D' ∈ onward W s w, (D'.size < (W.ask true s).size → Held W s D') →
    (∀ h ∈ halts W s w, BarsLe (wboth W s unit) (wsize unit D') (wsize unit h.1) (wsize unit h.2) ∨
      runs₂ W s ≤ wsize unit D') ∧ Clash W s q D D'

instance (D : Tr (Tr (Bool × Bool))) : Decidable (Blocked W s w q D) :=
  decidable_of_iff (Waits q ∧ 1 ≤ leave W s q ∧
      (∀ h ∈ halts W s w, BarsLe (wboth W s unit) (wsize unit D) (wsize unit h.1) (wsize unit h.2)) ∧
      Level W s w q D ∧
      (Lone (runs₂ W s) (wboth W s unit) (wsize unit D) ∨
        ¬ marks q D * wboth W s unit + leave W s q = marks q D * wsize unit D + leave W s q * wboth W s unit) ∧
      ∀ D' ∈ onward W s w, (D'.size < (W.ask true s).size → Held W s D') →
        (∀ h ∈ halts W s w, BarsLe (wboth W s unit) (wsize unit D') (wsize unit h.1) (wsize unit h.2) ∨
          runs₂ W s ≤ wsize unit D') ∧ Clash W s q D D')
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- **The condition on the environment**: both fields show one value each, and each tree of one piece with too few ends
is blocked. -/
structure Met : Prop where
  first : OneFirst W s v
  one : One W s w
  usable : Usable W s unit
  more : (W.ask true s).size ≤ (look W s).size
  few : ∀ D ∈ onward W s w, D.size < (W.ask true s).size → Held W s D →
    ∃ q ∈ shown W w (W.ask true s), Blocked W s w q D

instance [Decidable (One W s w)] : Decidable (Met W s v w) :=
  decidable_of_iff (OneFirst W s v ∧ One W s w ∧ Usable W s unit ∧ (W.ask true s).size ≤ (look W s).size ∧
      ∀ D ∈ onward W s w, D.size < (W.ask true s).size → Held W s D →
        ∃ q ∈ shown W w (W.ask true s), Blocked W s w q D)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

end Condition

/-- With too few ends the tree is `Held`. -/
theorem held_few (o : One W s w) (one : OneFirst W s v) (l : Late W s) (more : (W.ask true s).size ≤ (look W s).size)
    {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) (f : Follows W s D) (few : D.size < (W.ask true s).size) :
    Held W s (shows W D) := by
  rcases f with ⟨t, N, i, rfl⟩ | k
  · exact held_of o one i
  · refine absurd more (Nat.not_le.mpr (Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) few))
    rw [show look W s = D.bind fun y => look W y.2 from c.start ▸ look_same c.rests]
    refine (sum_bind _ _ _).trans (sum_congr fun y hy => ?_)
    obtain ⟨_, k⟩ := k y hy
    rw [look_known k (c.knows o l y hy)]; rfl

/-- **The two pieces pass the nine tests, and one ends at the start: then the other one does not go on with fewer ends
than there are runs of `x₂`.** -/
theorem not_few_met (h : Met W s v w) (l : Late W s) (hR : Loc W s R R' R R') {x : Bool × S} {D : Tr (Bool × S)}
    (c : Cut W s R R' x D) (f : Follows W s D) : ¬ D.size < (W.ask true s).size := by
  intro few
  have o := h.one
  have pos : Counts unit := fun _ _ => Nat.le_refl 1
  have u := h.usable
  obtain ⟨q, _, b⟩ := h.few _ (c.onward o l)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _)) few) (held_few o h.first l h.more c f few)
  have pl := places l hR c.apart
  have rd := rides (R := R) (R' := R') o l hR
  have two : 2 ≤ wsize unit (W.ask true s) := Nat.le_trans (two_of_not l.wait) (sum_le_wsum pos _)
  have few' : wsize unit D < wsize unit (W.ask true s) := by rw [wsize_unit, wsize_unit]; exact few
  have all := fun x D₁ (c₁ : Cut W s R R' x D₁) => cut_same pos o l hR u c c₁
  have hs := hits_start (ω := unit) o l b.big
  have e₁ := cut_eq o l hR u.1 c
  have i₁ : 1 ≤ early W s unit R := opens_pos_w pos l c.mem c.start
  -- where a piece ends and knows `x₂`
  have bar : ∀ {R R' : Pc} {x z : Bool × S} {D T : Tr (Bool × S)}, Loc W s R R' R R' → Cut W s R R' x D →
      Stop W s R R' z T → BarsLe (wboth W s unit) (wsize unit (shows W D)) (wsize unit (look W z.2))
        (wsize unit (shows W T)) → False := fun {R R' _ z _ _} hR c st h => by
    obtain ⟨e, i, _, n⟩ := stop_eq (ω := unit) o hR l pos st
    rw [wsize_shows, wsize_shows] at h
    have kz : Knows W true z.2 := st.knows.imp fun _ h => h.1
    have big : 2 ≤ (look W z.2).size := Nat.lt_of_not_le fun g => n (knows_of_size (size_look kz ▸ g))
    have a := hits_start (ω := unit) o l (q := look W z.2) big R
    have one : 1 ≤ wsum unit (hits W (look W z.2)) (run W R s) := by
      have a : hits W (look W z.2) z = 1 := ite_eq_left ⟨kz, rfl⟩
      exact Nat.le_trans (a ▸ mem_le st.mem) (sum_le_wsum pos _)
    refine barsLe_not two (Nat.lt_of_not_le fun g => ?_) i (by rw [wsize_unit]; exact big)
      (Nat.le_trans two (Nat.le_of_lt u.2)) (cut_eq o l hR u.1 c) e h
    have := Nat.mul_le_mul_left (wsum unit (hits W (look W z.2)) (W.ask true s)) g
    omega
  have no : ∀ z T, ¬ Stop W s R R' z T := fun z T st =>
    bar hR c st (b.halt _ (st.halts o l (stop_eq (ω := unit) o hR l pos st).2.2.2))
  -- the other piece ends elsewhere, and the trees that go on for it have no fewer ends than `x₂` has runs
  have less : ∀ {z : Bool × S} {T : Tr (Bool × S)} {a' : Nat}, Stop W s R' R z T →
      wsize unit (W.ask true s) ≤ a' → (∀ x D₁, Cut W s R' R x D₁ → wsize unit D₁ = a') → False :=
    fun {z T a'} st i' all' => by
    have e := ways_le o l hR u.1 (pl.ways pos l no all all')
    have lt := (stop_eq (ω := unit) o hR.symm l pos st).2.2.1
    have a := Nat.mul_le_mul_right (early W s unit R) (Nat.le_of_lt few')
    have a' := Nat.mul_le_mul_right (early W s unit R') i'
    obtain ⟨g, hg⟩ : ∃ g, wboth W s unit = wsize unit (W.ask true s) + g := ⟨_, (Nat.add_sub_cancel' (Nat.le_of_lt
      u.2)).symm⟩
    have j : 1 ≤ g := by have := u.2; omega
    have := Nat.mul_lt_mul_of_pos_right lt j
    rw [hg, Nat.mul_add, Nat.mul_add] at e
    omega
  -- all trees that go on have equally many ends which leave `q`
  have level : ∀ {R R' : Pc} {x : Bool × S} {D₁ : Tr (Bool × S)}, Cut W s R R' x D₁ → Follows W s D₁ →
      wsize unit D₁ = wsize unit D → wsum unit (hits W q) D₁ = marks q (shows W D) := fun {_ _ _ D₁} c₁ f₁ e => by
    have few₁ : D₁.size < (W.ask true s).size := by rw [← wsize_unit, ← wsize_unit, e]; exact few'
    rw [hits_marks fun y hy => ⟨w, c₁.knows o l y hy⟩]
    refine b.level _ (c₁.onward o l) ?_ (held_few o h.first l h.more c₁ f₁ few₁) ?_
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _)) few₁
    · rw [wsize_shows, wsize_shows, e]
  have cuts' : ∀ {x' : Bool × S} {D' : Tr (Bool × S)}, Cut W s R' R x' D' → ¬ Follows W s D' := fun {x' D'} c' f' => by
    have t := b.twin _ (c'.onward o l) fun g => held_few o h.first l h.more c' f'
      (Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _).symm) g)
    have all' := fun x D₁ (c₁ : Cut W s R' R x D₁) => cut_same pos o l hR.symm u c' c₁
    have no' : ∀ z T, ¬ Stop W s R' R z T := fun z T st => by
      rcases t.1 _ (st.halts o l (stop_eq (ω := unit) o hR.symm l pos st).2.2.2) with g | i
      · exact bar hR.symm c' st g
      · rw [wsize_shows (D := D')] at i
        exact less st i all'
    have e₂ := cut_eq o l hR.symm u.1 c'
    have i₂ : 1 ≤ early W s unit R' := opens_pos_w pos l c'.mem c'.start
    have t := t.2
    unfold Clash at t
    rw [wsize_shows, wsize_shows] at t
    unfold runs₂ at t
    rcases t with t | t | ⟨n, ne, t⟩
    · have a := ways_le o l hR u.1 (pl.ways pos l no all all')
      have a' := ways_le o l hR.symm u.1 (pl.symm.ways pos l no' all' all)
      exact twin_not t i₁ i₂ (opens_le l _) (opens_le l _) e₁ e₂ (by omega)
    · exact excluded_same o l u hR no no' c c' t
    · have all'' := fun x D₁ (c₁ : Cut W s R' R x D₁) => (all' x D₁ c₁).trans n
      rcases pl.meet (q := q) l no no' (fun x D₁ c₁ f₁ => level c₁ f₁ (all x D₁ c₁))
        (fun x D₁ c₁ f₁ => level c₁ f₁ (all'' x D₁ c₁)) rd (fun _ => id) (fun _ => id) hR.rests hR.reruns with
        ⟨y, y', m⟩ | ⟨a, a'⟩
      · -- both pieces end in one place
        have same := same_skips o l hR b.big m
        rw [n] at e₂
        rcases t with ⟨e, t⟩ | t | t
        · exact same_met o l hR m c c' e t
        · unfold Differs at t
          rw [show beyond unit (shows W D) (shows W D') = beyond unit D D' from beyond_map _ _ _ _] at t
          refine differs_not (cut_some pos o l hR u c) (Nat.le_trans (by decide) two) (Nat.le_of_lt few') t
            (e := early W s unit R) (B := wboth W s unit) (same ▸ e₁) ?_
          have := beyond_le o l hR (wsize_pos pos _) no no' all all'' same.symm
            (fun y hy => ⟨c.past y hy, c.knows o l y hy⟩) (c'.knows o l)
            ((look_same c.rests).symm.trans ((c.start.trans c'.start.symm) ▸ look_same c'.rests)) c.below c'.below pl
          exact same ▸ this
        · unfold Differs at t
          rw [show beyond unit (shows W D') (shows W D) = beyond unit D' D from beyond_map _ _ _ _] at t
          refine differs_not (cut_some pos o l hR.symm u c') (Nat.le_trans (by decide) two) (Nat.le_of_lt few') t
            (e := early W s unit R') (B := wboth W s unit) (same.symm ▸ e₂) ?_
          have := beyond_le o l hR.symm (wsize_pos pos _) no' no all'' all same
            (fun y hy => ⟨c'.past y hy, c'.knows o l y hy⟩) (c.knows o l)
            ((look_same c'.rests).symm.trans ((c'.start.trans c.start.symm) ▸ look_same c.rests)) c'.below c.below
            pl.symm
          exact same.symm ▸ this
      · have g := hs R
        have g' := hs R'
        rw [a] at g
        rw [a'] at g'
        rw [n] at e₂
        exact twin_met i₁ ne e₁ e₂ g g'
  -- so only one piece ends at the start
  have never : early W s unit R' = 0 := pl.none (fun _ _ c' => cuts' c') rd
  have none : ∀ x D₁, ¬ Cut W s R' R x D₁ := fun _ _ c' =>
    absurd never (Nat.ne_of_gt (opens_pos_w pos l c'.mem c'.start))
  have no' : ∀ z T, ¬ Stop W s R' R z T := fun z T st =>
    less st (Nat.le_refl _) fun _ _ c' => (none _ _ c').elim
  have e₃ : wskip unit w R' * wsize unit (W.ask true s) + wskip unit w R * wboth W s unit +
      wsize unit (W.ask true s) * early W s unit R = wskip unit w R * wsize unit (W.ask true s) +
        wskip unit w R' * wboth W s unit + wsize unit D * early W s unit R := by
    have a := ways_le o l hR u.1 (pl.ways (a' := 0) pos l no all fun _ _ c' => (none _ _ c').elim)
    have a' := ways_le o l hR.symm u.1 (pl.symm.ways (a := 0) pos l no' (fun _ _ c' => (none _ _ c').elim) all)
    rw [never, Nat.mul_zero, Nat.mul_zero] at a a'
    omega
  have t := b.lone
  rw [wsize_shows] at t
  rcases t with t | t
  · exact lone_not t i₁ (opens_le l _) e₁ e₃
  rcases pl.meet (q := q) l no no' (fun x D₁ c₁ f₁ => level c₁ f₁ (all x D₁ c₁))
    (fun x D₁ c₁ _ => (none x D₁ c₁).elim) rd (fun _ => id) (fun _ => id) hR.rests hR.reruns with ⟨y, y', m⟩ | ⟨a, a'⟩
  · rw [same_skips o l hR b.big m] at e₃
    have := Nat.mul_lt_mul_of_pos_right few' i₁
    omega
  · have g := hs R
    have g' := hs R'
    change _ = _ * early W s unit R' at a
    rw [a, never, Nat.mul_zero, Nat.zero_add] at g
    rw [a', never, Nat.mul_zero, Nat.add_zero] at g'
    exact lone_met i₁ b.some t e₁ g g'.symm

/-- **The ends of these trees are enough**, for any two pieces that pass the tests. -/
theorem met_suffice (h : Met W s v w) (l : Late W s) (hR : Loc W s R R' R R') : Suffice W s R R' := by
  intro b D c f u
  have o := h.one
  by_cases e : u = w
  · subst e
    rw [cnt_start_sum, sum_congr (g := fun _ => 1) fun t ht => cnt_kn (o t ht ▸ kn_of_mem ht),
      sum_congr (t := D) (g := fun _ => 1) fun y hy => cnt_kn (c.knows o l y hy)]
    exact Nat.le_of_not_lt (not_few_met h l hR c f)
  · rw [cnt_start_sum, zero_sum fun t ht => cnt_other (kn_of_mem ht) fun h => e (h.symm.trans (o t ht))]
    exact Nat.zero_le _

/-! ## For programs -/

open KicsLean Uses

variable {d : Tm [] Duo} {e e' : Part}

/-- **The condition `Met`**, for a program. -/
def Met₂ (d : Tm [] Duo) : Prop := ∃ v w, Met (world₂ d) empty v w
instance : Decidable (Met₂ d) := inferInstanceAs (Decidable (∃ _ _, _))

/-- **In one environment of this kind nine tests give `y` and `2y`**, wherever the pieces toss. -/
theorem met_env (k : Met₂ d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  have ⟨_, _, k⟩ := k
  env_of (fun _ _ _ _ all => (leaves_or _ _).elim (fun l => nine_give l all) fun l =>
    nine_follow k.one l all fun hR => ⟨met_suffice k l hR, met_suffice k l hR.symm⟩) h

end Cleap.Trace.Obs.FieldsEnv.Nine
