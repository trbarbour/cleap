import Cleap.Bridge.REP199Grow

/-!
# Cleap.Bridge.REP199Inner: an environment from three trees (step REP199)

Brief REP199 of the work packages after #1570 (#1635); doc/DESIGN.md D24, D33, Q22. Step REP189 excludes a balanced tree
of one piece if the run of `x₂` that waits is the first or the last one of its part, and leaves a run inside open.

* `world T U q`: an environment with one value for each field. The runs of `x₂` are the ends of `T`, and those that wait
  leave the tree `q`. If `x₁` is read first, its ways are those of the tree `U` when all that waits is opened.
* `behind₁ t N q`: the tree of one piece `N` behind the part `t`. An end `true` of `N` stops, and an end `false` asks
  for `x₁`.
* **`InnerRun W s w q D`**: all premises of `held_unbalanced` but `Edged`, and both sides equal for all weights.
* **`inner_of`**: two equations between the weights of `T`, `t`, `N` and `q` are enough for it.
* **`inner_of_tables`**: so are three small tables with two equal polynomials each (`Suits`).
* `InnerRun.inside`: then the tree isn't `Edged`: behind each part that fits, the run that waits is inside.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

/-! ## The environment -/

/-- Nothing is read, only `x₂`, or both. -/
inductive Stage where
  | start
  | wait
  | known

/-- Each end that waits goes on as `q`. -/
def fill {β : Type} (q : Tr β) (y : β) (t : Tr Bool) : Tr β := t.bind fun b => cond b q (.leaf y)

/-- What a run of `x₂` leaves to be read. -/
def Stage.after (b : Bool) : Bool × Stage := (false, cond b .wait .known)

theorem node_of {β : Type} {t : Tr β} (h : 2 ≤ t.size) : ∃ p l r, t = .node p l r := by
  match t with
  | .leaf _ => exact absurd h (Nat.lt_irrefl 1)
  | .node p l r => exact ⟨p, l, r, rfl⟩

theorem never_leaf {β γ : Type} {t : Tr β} {f : β → γ} {z : γ} (h : 2 ≤ t.size) : ¬ t.map f = .leaf z := by
  obtain ⟨_, _, _, rfl⟩ := node_of h
  exact nofun

/-- What the two reads ask. -/
def reads (T U : Tr Bool) (q : Tr Unit) : Bool → Stage → Tr (Bool × Stage)
  | false, .start => (fill q () U).map fun _ => (false, .known)
  | true, .start => T.map Stage.after
  | false, .wait => q.map fun _ => (false, .known)
  | true, .wait => .leaf (false, .wait)
  | _, .known => .leaf (false, .known)

section Environment

variable {T U t N : Tr Bool} {q : Tr Unit}

theorem size_fill {β : Type} (q : Tr β) (y : β) (t : Tr Bool) : t.size ≤ (fill q y t).size := by
  refine Nat.le_trans ?_ (Nat.le_of_eq (sum_bind _ _ _).symm)
  exact sum_le fun b _ => size_pos _

theorem reads_ends (l : Bool) (s : Stage) {x : Bool × Stage} (h : (reads T U q l s).Mem x) :
    x = (false, .known) ∨ l = true ∧ x = (false, .wait) := by
  cases s <;> cases l
  · obtain ⟨_, _, e⟩ := mem_map.mp h; exact .inl e
  · obtain ⟨b, _, e⟩ := mem_map.mp h
    cases b
    · exact .inl e
    · exact .inr ⟨rfl, e⟩
  · obtain ⟨_, _, e⟩ := mem_map.mp h; exact .inl e
  · exact .inr ⟨rfl, h⟩
  · exact .inl h
  · exact .inl h

/-- **The environment.** Both fields only show `false`. -/
def world (T U : Tr Bool) (q : Tr Unit) (hT : 2 ≤ T.size) (hU : 2 ≤ U.size) (hq : 2 ≤ q.size)
    (same : (fill q () T).size = (fill q () U).size) : World Stage where
  ask := reads T U q
  again {l s x} h := by
    rcases reads_ends l s h with rfl | ⟨rfl, rfl⟩
    · cases l <;> rfl
    · rfl
  keep {l m s v x} e h := by
    cases s with
    | start => cases l with
      | false => exact (never_leaf (Nat.le_trans hU (size_fill ..)) e).elim
      | true => exact (never_leaf hT e).elim
    | wait => cases l with
      | false => exact (never_leaf hq e).elim
      | true =>
        cases e
        rcases reads_ends m _ h with rfl | ⟨_, rfl⟩ <;> rfl
    | known =>
      have : v = false := by cases l <;> cases e <;> rfl
      subst this
      have : x = (false, .known) := by cases m <;> exact h
      subst this
      cases l <;> rfl
  still {l s x} e := by
    cases s with
    | start => cases l with
      | false => exact (never_leaf (Nat.le_trans hU (size_fill ..)) e).elim
      | true => exact (never_leaf hT e).elim
    | wait => cases l with
      | false => exact (never_leaf hq e).elim
      | true => cases e; rfl
    | known => cases l <;> cases e <;> rfl
  swap l s F _ := by
    have main : ((reads T U q false s).sum fun x => (reads T U q true x.2).sum fun y => F y.2) =
        (reads T U q true s).sum fun x => (reads T U q false x.2).sum fun y => F y.2 := by
      have mul : ∀ {β : Type} (t : Tr β), (t.sum fun _ => F .known) = t.size * F .known := fun t => by
        induction t with
        | leaf _ => exact (Nat.one_mul _).symm
        | node _ l r hl hr => show _ + _ = (l.size + r.size) * _; rw [hl, hr, Nat.add_mul]
      cases s with
      | start =>
        refine (sum_map _ _ _).trans ((mul _).trans ?_)
        rw [← same, ← mul]
        refine (sum_bind _ _ _).trans (Eq.trans (sum_congr fun b _ => ?_) (sum_map _ _ _).symm)
        cases b
        · rfl
        · exact (sum_map (fun y : Bool × Stage => F y.2) (fun _ => (false, .known)) q).symm
      | wait => exact (sum_map _ _ _).trans (sum_map (fun y : Bool × Stage => F y.2) (fun _ => (false, .known)) q).symm
      | known => rfl
    cases l
    · exact main
    · exact main.symm

/-! ## The tree of one piece -/

/-- The piece with the choices of `N`: it ends, or asks for `x₁` and then ends. -/
def piece : Tr Bool → Pc
  | .leaf b => cond b (.done false) (.ask false (.done false) (.done false))
  | .node p l r => .toss p (piece l) (piece r)

/-- Behind a run that waits an end that stops still waits. -/
def goes (N : Tr Bool) (q : Tr Unit) (b : Bool) : Tr Bool :=
  N.bind fun stop => cond b (cond stop (.leaf true) (q.map fun _ => false)) (.leaf false)

/-- The piece `N` behind the part `t`. -/
def behind₁ (t N : Tr Bool) (q : Tr Unit) : Tr Bool := t.bind (goes N q)

/-- What the ends show. -/
def paint (q : Tr Unit) (b : Bool) : Tr (Bool × Bool) := cond b (q.map fun _ => (false, false)) (.leaf (false, false))

theorem bind_leaf {β : Type} : ∀ t : Tr β, t.bind Tr.leaf = t
  | .leaf _ => rfl
  | .node p l r => by show Tr.node p _ _ = _; rw [bind_leaf l, bind_leaf r]

section Look

variable {hT : 2 ≤ T.size} {hU : 2 ≤ U.size} {hq : 2 ≤ q.size} {same : (fill q () T).size = (fill q () U).size}

theorem look_after (b : Bool) : look (world T U q hT hU hq same) (Stage.after b).2 = paint q b := by
  cases b
  · rfl
  · show (q.map _).bind _ = q.map _
    exact bind_bind _ _ _

theorem look_start : look (world T U q hT hU hq same) .start = U.bind (paint q) := by
  show ((fill q () U).map _).bind _ = _
  refine (bind_bind _ _ _).trans ((bind_bind _ _ _).trans (bind_congr fun b _ => ?_))
  cases b <;> rfl

theorem run_piece (b : Bool) : ∀ N : Tr Bool,
    shows (world T U q hT hU hq same) (run (world T U q hT hU hq same) (piece N) (Stage.after b).2) =
      (goes N q b).map (paint q)
  | .leaf stop => by
    cases stop
    · cases b
      · rfl
      · show Tr.map _ ((q.map _).bind _) = (q.map _).map _
        unfold Tr.map
        rw [bind_bind, bind_bind, bind_bind]
        rfl
    · show Tr.leaf (look _ (Stage.after b).2) = _
      rw [look_after]
      cases b <;> rfl
  | .node p l r => by
    show Tr.node p (shows _ (run _ (piece l) _)) (shows _ (run _ (piece r) _)) = _
    rw [run_piece b l, run_piece b r]; rfl

/-- **The piece behind the part `t` of `x₂`.** -/
theorem shows_behind (t N : Tr Bool) : shows (world T U q hT hU hq same)
    ((t.map Stage.after).bind fun y => run (world T U q hT hU hq same) (piece N) y.2) =
      (behind₁ t N q).map (paint q) := by
  unfold shows behind₁ Tr.map
  rw [bind_bind, bind_bind, bind_bind]
  exact bind_congr fun b _ => run_piece b N

theorem shows_runs : shows (world T U q hT hU hq same) ((world T U q hT hU hq same).ask true .start) =
    T.map (paint q) := by
  show Tr.map _ (T.map _) = _
  unfold Tr.map
  rw [bind_bind]
  exact bind_congr fun b _ => congrArg Tr.leaf (look_after b)

end Look

theorem in_image {β γ : Type} (f : β → γ) {t : Tr β} : ∀ {u : Tr β}, In t u → In (t.map f) (u.map f)
  | .leaf _, h => by cases (show t = _ from h); rfl
  | .node _ _ _, h => by
    rcases h with rfl | h | h
    · exact .inl rfl
    · exact .inr (.inl (in_image f h))
    · exact .inr (.inr (in_image f h))

theorem mem_fill {β : Type} {b : Bool} {f : Bool → Tr β} {y : β} {t : Tr Bool} (h : t.Mem b) (h' : (f b).Mem y) :
    (t.bind f).Mem y := mem_bind.mpr ⟨b, h, h'⟩

theorem behind_true (h : (behind₁ t N q).Mem true) : t.Mem true := by
  obtain ⟨b, hb, h⟩ := mem_bind.mp h
  obtain ⟨stop, _, h⟩ := mem_bind.mp h
  cases b
  · exact nomatch h
  · exact hb

/-! ## The result, as one statement -/

variable {S : Type}

/-- **A balanced tree of one piece behind a part of `x₂`, where one run waits.** These are all premises of
`held_unbalanced` but `Edged`, for weights without a limit, and what that theorem denies. -/
structure InnerRun (W : World S) (s : S) (w : Bool) (q : Tr (Bool × Bool)) (D : Tr (Tr (Bool × Bool))) : Prop where
  late : Late W s
  fair : ∀ p, Fair W s (heavy p)
  one : One W s w
  goes : D ∈ onward W s w
  waits : Waits q
  single : Single q (shows W (W.ask true s))
  held : Held W s D
  balanced : Balanced (shows W (W.ask true s)) D

theorem gather_node (f : Bool → Tr (Bool × Bool)) : ∀ t : Tr Bool,
    gather Tr.node (fun b => Tr.leaf (f b)) t = t.map f
  | .leaf _ => rfl
  | .node p l r => by show Tr.node p _ _ = Tr.node p _ _; rw [gather_node f l, gather_node f r]; rfl

/-! ## Weights -/

/-- The weight of the ends that wait. -/
def wait (p : Nat × Nat) (t : Tr Bool) : Nat := wsum (heavy p) (fun b => cond b 1 0) t

theorem wsize_fill {β : Type} (p : Nat × Nat) (q : Tr β) (y : β) (t : Tr Bool) :
    wsize (heavy p) (fill q y t) = wsum (heavy p) (fun b => cond b (wsize (heavy p) q) 1) t :=
  (wsum_bind _ _ _).trans (wsum_congr fun b _ => by cases b <;> rfl)

/-- What waits and what does not. -/
theorem wsum_split {p : Nat × Nat} (n m : Nat) (t : Tr Bool) : wsum (heavy p) (fun b => cond b n m) t + wait p t * m =
    wsize (heavy p) t * m + wait p t * n := by
  induction t with
  | leaf b => cases b <;> (show _ + _ * m = 1 * m + _ * n) <;> simp [wait, wsum] <;> omega
  | node o l r hl hr =>
    have a := congrArg ((p.1 + 1) * ·) hl
    have b := congrArg ((p.2 + 1) * ·) hr
    show (p.1 + 1) * _ + (p.2 + 1) * _ + ((p.1 + 1) * wait p l + (p.2 + 1) * wait p r) * m =
      ((p.1 + 1) * wsize _ l + (p.2 + 1) * wsize _ r) * m + ((p.1 + 1) * wait p l + (p.2 + 1) * wait p r) * n
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at a b ⊢
    omega

theorem marked_paint (q : Tr Unit) (ω : Wt) {u : Tr (Bool × Bool)} (w : 2 ≤ u.size) (t : Tr Bool) :
    marked ω u (t.map (paint q)) = if paint q true = u then wsum ω (fun b => cond b 1 0) t else 0 := by
  refine (wsum_map _ _ t).trans ?_
  by_cases e : paint q true = u
  · rw [ite_eq_left e]
    refine wsum_congr fun b _ => ?_
    cases b
    · exact ite_eq_right fun e => by rw [← e] at w; exact absurd w (Nat.lt_irrefl 1)
    · exact ite_eq_left e
  · rw [ite_eq_right e]
    refine wsum_zero fun b _ => ite_eq_right ?_
    cases b
    · exact fun e => by rw [← e] at w; exact absurd w (Nat.lt_irrefl 1)
    · exact e

theorem wait_pos : ∀ {t : Tr Bool}, t.Mem true → 1 ≤ t.sum fun b => cond b 1 0
  | .leaf _, h => by cases h; exact Nat.le_refl 1
  | .node _ _ _, h => h.elim (fun h => Nat.le_trans (wait_pos h) (Nat.le_add_right ..))
      fun h => Nat.le_trans (wait_pos h) (Nat.le_add_left ..)

/-- One end of the tree is `true`. -/
theorem single_of (h : 2 ≤ q.size) : ∀ {t : Tr Bool}, (t.sum fun b => cond b 1 0) = 1 →
    Single (paint q true) (t.map (paint q))
  | .leaf false, e => nomatch e
  | .leaf true, _ => rfl
  | .node _ l r, e => by
    have still : ∀ {t : Tr Bool}, (t.sum fun b => cond b 1 0) = 0 → Still (t.map (paint q)) := fun {t} z u hu => by
      obtain ⟨b, hb, rfl⟩ := mem_map.mp (leafs_mem hu)
      cases b
      · exact Nat.lt_irrefl 1
      · exfalso
        have := wait_pos hb
        omega
    have e : (l.sum fun b => cond b 1 0) + (r.sum fun b => cond b 1 0) = 1 := e
    by_cases z : (l.sum fun b => cond b 1 0) = 0
    · exact .inr ⟨still z, single_of h (by omega)⟩
    · exact .inl ⟨single_of h (by omega), still (by omega)⟩

theorem sum_heavy (f : Bool → Nat) : ∀ t : Tr Bool, wsum (heavy (0, 0)) f t = t.sum f
  | .leaf _ => rfl
  | .node _ l r => by
    show (0 + 1) * _ + (0 + 1) * _ = _ + _
    rw [sum_heavy f l, sum_heavy f r, Nat.zero_add, Nat.one_mul, Nat.one_mul]

/-- **Two equations are enough.** `T` has the runs of `x₂`, `t` is a part of it, and `N` is the piece: the runs weigh the
same if all is opened, and the count of step REP177 has two equal sides. -/
theorem inner_of (i : In t T) (hT : 2 ≤ T.size) (hU : 2 ≤ (behind₁ t N q).size) (hq : 2 ≤ q.size)
    (one : (T.sum fun b => cond b 1 0) = 1)
    (same : ∀ p, wsize (heavy p) (fill q () T) = wsize (heavy p) (fill q () (behind₁ t N q)))
    (even : ∀ p, wait p T * (wsize (heavy p) (behind₁ t N q) - 1) =
      wait p (behind₁ t N q) * (wsize (heavy p) T - wsize (heavy p) (behind₁ t N q))) :
    ∃ e : (fill q () T).size = (fill q () (behind₁ t N q)).size,
      InnerRun (world T (behind₁ t N q) q hT hU hq e) .start false (paint q true) ((behind₁ t N q).map (paint q)) := by
  have count : ∀ {β : Type} (t : Tr β), wsize (heavy (0, 0)) t = t.size := fun t => by
    induction t with
    | leaf _ => rfl
    | node _ l r hl hr =>
      show (0 + 1) * wsize _ l + (0 + 1) * wsize _ r = l.size + r.size
      rw [hl, hr, Nat.zero_add, Nat.one_mul, Nat.one_mul]
  have e : (fill q () T).size = (fill q () (behind₁ t N q)).size := by rw [← count, ← count]; exact same _
  have two : Waits (paint q true) := Nat.le_trans hq (Nat.le_of_eq (size_map _ _).symm)
  have wopen : ∀ (p : Nat × Nat) (t : Tr Bool), wsize (heavy p) ((t.map (paint q)).bind id) =
      wsize (heavy p) (fill q () t) :=
    fun p t => by
      rw [wsize_fill]
      refine (wsum_bind _ _ _).trans ((wsum_map _ _ _).trans (wsum_congr fun b _ => ?_))
      cases b
      · rfl
      · exact wsize_map _ _
  refine ⟨e, ⟨?_, fun t ht => ?_⟩, fun p v => ?_, fun t ht => ?_, ?_, two, ?_, ?_, ?_⟩
  · exact fun ⟨_, h⟩ => never_leaf hT h
  · obtain ⟨_, _, rfl⟩ := mem_map.mp ht
    exact ⟨false, rfl⟩
  · -- The ways of `x₁`, read first or second.
    have ind : ∀ {β : Type} (t : Tr β), wsum (heavy p) (fun z : Bool × Stage => cond (z.1 == v) 1 0)
        (t.map fun _ => (false, Stage.known)) = cond (false == v) 1 0 * wsize (heavy p) t := fun t =>
      (wsum_map _ _ _).trans ((wsum_congr fun _ _ => (Nat.mul_one _).symm).trans (wsum_mul _ _ _))
    show wsum _ (fun t => wsum _ _ (reads T _ q false t.2)) (T.map Stage.after) = wsum _ _ ((fill q () _).map _)
    rw [ind, ← same, wsize_fill, ← wsum_mul]
    refine (wsum_map _ _ _).trans (wsum_congr fun b _ => ?_)
    cases b
    · exact (Nat.mul_one _).symm
    · exact ind q
  · obtain ⟨b, _, rfl⟩ := mem_map.mp ht
    rfl
  · refine List.mem_filter.mpr ⟨?_, decide_eq_true (Nat.le_trans hU (Nat.le_of_eq (size_map _ _).symm))⟩
    unfold covers
    rw [look_start, ← gather_node]
    refine tiles_mem fun b hb => ?_
    rw [ite_eq_left]
    · exact List.mem_singleton_self _
    · cases b
      · exact .inr (.inl rfl)
      · refine .inl ?_
        rw [← look_after (T := T) (U := behind₁ t N q) (hT := hT) (hU := hU) (hq := hq) (same := e) true]
        exact shown_mem rfl (mem_map.mpr ⟨true, i.mem (behind_true hb), rfl⟩)
  · rw [shows_runs]
    exact single_of hq one
  · rw [← shows_behind (hT := hT) (hU := hU) (hq := hq) (same := e)]
    exact held_of (v := false) (w := false) (fun y hy => by obtain ⟨_, _, rfl⟩ := mem_map.mp hy; rfl)
      (fun y _ z hz => by rcases reads_ends _ _ (leafs_mem hz) with rfl | ⟨_, rfl⟩ <;> rfl) (in_image _ i)
  · rw [shows_runs]
    refine ⟨fun p => ?_, fun u hu p => ?_⟩
    · rw [wopen, wopen]; exact same p
    · rw [marked_paint q _ hu, marked_paint q _ hu, wsize_map, wsize_map]
      split
      · exact even p
      · rw [Nat.zero_mul, Nat.zero_mul]

/-! ## From tables -/

theorem grown_by (N : Tr Bool) (t : Tr Bool) : t.size ≤ (behind₁ t N q).size :=
  Nat.le_trans (sum_le fun _ _ => size_pos _) (Nat.le_of_eq (sum_bind _ _ _).symm)

theorem size_heavy {β : Type} : ∀ t : Tr β, wsize (heavy (0, 0)) t = t.size
  | .leaf _ => rfl
  | .node _ l r => by
    show (0 + 1) * wsize _ l + (0 + 1) * wsize _ r = l.size + r.size
    rw [size_heavy l, size_heavy r, Nat.zero_add, Nat.one_mul, Nat.one_mul]

/-- What a table and a piece have to satisfy: `Q` for the tree `q`, `M` for the part, and `V` for the runs of `x₂` with
the part as one end. The run that waits is at the place `k` in the part, and the part is at the place `o`. -/
structure Suits (N : Tr Bool) (Q M V : Pol₂) (k o : Nat × Nat) : Prop where
  choices : Fits [1] Q ∧ Fits [1] M ∧ Fits [1] V
  large : 2 ≤ ev₂ (spare [1] Q) 1 1 ∧ 2 ≤ ev₂ (spare [1] M) 1 1
  room : 1 ≤ ((spare [1] M).getD k.1 []).getD k.2 0 ∧ 1 ≤ ((spare [1] V).getD o.1 []).getD o.2 0
  /-- Both ways to read `x₁` weigh the same. -/
  whole : let s := poly (fun _ => 1) N; let κ := term k.1 k.2; let π := term o.1 o.2
    let t := add₂ (spare [1] M) (mul₂ κ (spare [1] Q))
    Same₂ (add₂ (spare [1] V) (add₂ (mul₂ π t) (mul₂ s κ))) (add₂ (mul₂ s t) (add₂ π (mul₂ π κ)))
  /-- The count of step REP177 is equal on both sides. -/
  count : let s := poly (fun _ => 1) N; let a := poly (fun b => cond b 1 0) N
    let κ := term k.1 k.2; let π := term o.1 o.2
    let c := mul₂ κ a; let e := add₂ (mul₂ π κ) c; let t := spare [1] M; let q := spare [1] Q
    Same₂ (add₂ (mul₂ e (add₂ (mul₂ t s) (add₂ (mul₂ κ (mul₂ s q)) c))) (mul₂ c π))
      (add₂ (add₂ (mul₂ c (add₂ (spare [1] V) (mul₂ π t))) (mul₂ π κ)) (mul₂ e (add₂ (mul₂ κ s) (mul₂ c q))))

/-- The count for one pair of weights: `K` for the runs, `d` for the tree of the piece. -/
theorem even_of {K U t s a g d Q κ π : Nat} (x : K + π = U + π * t) (h : g + a * Q = s * Q + a * 1)
    (v : d + κ * s = t * s + κ * g) (w : (π * κ + κ * a) * (t * s + (κ * (s * Q) + κ * a)) + κ * a * π =
      κ * a * (U + π * t) + π * κ + (π * κ + κ * a) * (κ * s + κ * a * Q)) : π * κ * (d - 1) = a * κ * (K - d) := by
  have v' : d + (κ * s + κ * a * Q) = t * s + (κ * (s * Q) + κ * a) := by
    have := congrArg (κ * ·) h
    simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at this v ⊢
    omega
  rw [← v', ← x, Nat.mul_add _ d, Nat.mul_add _ K, Nat.add_mul _ _ d] at w
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_comm a κ]
  omega

/-- **Such tables give an environment and a balanced tree of the piece `N` in it.** -/
theorem inner_of_tables {N : Tr Bool} {Q M V : Pol₂} {k o : Nat × Nat} (h : Suits N Q M V k o) :
    ∃ (W : World Stage) (q : Tr (Bool × Bool)) (D : Tr (Tr (Bool × Bool))), InnerRun W .start false q D ∧
      q.size = ev₂ (spare [1] Q) 1 1 ∧
      (W.ask true .start).size + 1 = ev₂ (spare [1] V) 1 1 + ev₂ (spare [1] M) 1 1 := by
  obtain ⟨⟨fQ, fM, fV⟩, ⟨lQ, lM⟩, ⟨rM, rV⟩, whole, count⟩ := h
  obtain ⟨q, _, wq, _⟩ := of_table () fQ
  obtain ⟨t₀, one₀, w₀, e₀⟩ := of_table false fM
  obtain ⟨U, oneU, wU, eU⟩ := of_table false fV
  obtain ⟨t, _, _, wt, _⟩ := graft (.leaf true) t₀ k.1 k.2 one₀ (Nat.le_trans rM (e₀ _ _))
  obtain ⟨T, i, _, wT, _⟩ := graft t U o.1 o.2 oneU (Nat.le_trans rV (eU _ _))
  -- Every weight, in terms of the tables.
  have at_term : ∀ (p : Nat × Nat) (i j : Nat), ev₂ (term i j) (p.1 + 1) (p.2 + 1) = at_ p i j := fun p i j =>
    ev_term _ _ j i
  have none₀ : ∀ {t : Tr Bool}, (∀ y, t.Mem y → y = false) → ∀ p, wait p t = 0 := fun h p =>
    wsum_zero fun b hb => by rw [h b hb]; rfl
  have kt : ∀ p, wait p t = at_ p k.1 k.2 := fun p => by
    have := wt p fun b => cond b 1 0
    change wait p t + at_ p k.1 k.2 * 0 = wait p t₀ + at_ p k.1 k.2 * 1 at this
    rw [none₀ one₀] at this
    omega
  have kT : ∀ p, wait p T = at_ p o.1 o.2 * at_ p k.1 k.2 := fun p => by
    have := wT p fun b => cond b 1 0
    change wait p T + at_ p o.1 o.2 * 0 = wait p U + at_ p o.1 o.2 * wait p t at this
    rw [none₀ oneU, kt] at this
    omega
  have st : ∀ p, wsize (heavy p) t = ev₂ (spare [1] M) (p.1 + 1) (p.2 + 1) := fun p => by
    have := wt p fun _ => 1
    change wsize _ t + _ * 1 = wsize _ t₀ + _ * 1 at this
    rw [w₀] at this
    omega
  have sT : ∀ p, wsize (heavy p) T + at_ p o.1 o.2 =
      ev₂ (spare [1] V) (p.1 + 1) (p.2 + 1) + at_ p o.1 o.2 * wsize (heavy p) t := fun p => by
    have := wT p fun _ => 1
    change wsize _ T + _ * 1 = wsize _ U + _ * wsize _ t at this
    rw [wU, Nat.mul_one] at this
    exact this
  have ones : ∀ i j, at_ (0, 0) i j = 1 := fun i j => by
    show (0 + 1) ^ i * (0 + 1) ^ j = 1
    rw [Nat.zero_add, Nat.one_pow, Nat.one_pow]
  have szq : q.size = ev₂ (spare [1] Q) 1 1 := (size_heavy q).symm.trans (wq (0, 0))
  have szt : t.size = ev₂ (spare [1] M) 1 1 := (size_heavy t).symm.trans (st (0, 0))
  have szT : T.size + 1 = ev₂ (spare [1] V) 1 1 + ev₂ (spare [1] M) 1 1 := by
    have := sT (0, 0)
    rw [ones, size_heavy, size_heavy, szt, Nat.one_mul] at this
    exact this
  have hT : 2 ≤ T.size := by
    have a := wU (0, 0)
    rw [size_heavy] at a
    have b := U.size_pos
    change U.size = ev₂ (spare [1] V) 1 1 at a
    omega
  have ⟨_, r⟩ := inner_of (N := N) (q := q) i hT (Nat.le_trans (szt ▸ lM) (grown_by N t)) (szq ▸ lQ)
    (by rw [← sum_heavy]; show wait (0, 0) T = 1; rw [kT, ones, ones]) (fun p => ?_) fun p => ?_
  · exact ⟨_, _, _, r, (size_map _ _).trans szq, (congrArg (· + 1) (size_map _ _)).trans szT⟩
  · have w := whole.ev (p.1 + 1) (p.2 + 1)
    simp only [ev_add₂, ev_mul₂, at_term, ev_poly] at w
    rw [← wq p, ← st p] at w
    have x := wT p fun b => cond b (wsize (heavy p) q) 1
    have y := wsum_split (p := p) (wsize (heavy p) q) 1 t
    have z : wsize (heavy p) (fill q () (behind₁ t N q)) =
        wsize (heavy p) N * wsum (heavy p) (fun b => cond b (wsize (heavy p) q) 1) t := by
      rw [wsize_fill]
      refine (wsum_bind _ _ _).trans ((wsum_congr fun b _ => ?_).trans (wsum_mul _ _ _))
      refine (wsum_bind _ _ _).trans ?_
      cases b
      · exact (wsum_congr fun _ _ => rfl).trans (Nat.mul_one _).symm
      · refine Eq.trans (wsum_congr fun stop _ => ?_)
          ((wsum_mul (wsize (heavy p) q) (fun _ => 1) N).trans (Nat.mul_comm ..))
        cases stop
        · exact (wsum_map _ _ _).trans (Nat.mul_one _).symm
        · exact (Nat.mul_one _).symm
    rw [z, wsize_fill]
    change _ + at_ p o.1 o.2 * 1 = wsum _ (fun b => cond b _ 1) U + _ at x
    rw [show wsum (heavy p) (fun b => cond b (wsize (heavy p) q) 1) U = ev₂ (spare [1] V) (p.1 + 1) (p.2 + 1) from
      (wsum_congr fun b hb => by rw [oneU b hb]; rfl).trans (wU p)] at x
    rw [kt] at y
    change _ + (at_ p o.1 o.2 * _ + wsize (heavy p) N * at_ p k.1 k.2) =
      wsize (heavy p) N * _ + (at_ p o.1 o.2 + at_ p o.1 o.2 * at_ p k.1 k.2) at w
    generalize wsum (heavy p) (fun b => cond b (wsize (heavy p) q) 1) T = oT at *
    generalize wsum (heavy p) (fun b => cond b (wsize (heavy p) q) 1) t = ot at *
    rw [Nat.mul_one, Nat.mul_one] at y
    rw [Nat.mul_one] at x
    rw [← y] at w
    simp only [Nat.mul_add] at w
    omega
  · have w := count.ev (p.1 + 1) (p.2 + 1)
    simp only [ev_add₂, ev_mul₂, at_term, ev_poly] at w
    rw [← wq p, ← st p] at w
    have x := sT p
    have g := wsum_split (p := p) 1 (wsize (heavy p) q) N
    have v := wsum_split (p := p) (wsum (heavy p) (fun b => cond b 1 (wsize (heavy p) q)) N) (wsize (heavy p) N) t
    have z : wsize (heavy p) (behind₁ t N q) = wsum (heavy p)
        (fun b => cond b (wsum (heavy p) (fun b => cond b 1 (wsize (heavy p) q)) N) (wsize (heavy p) N)) t := by
      refine (wsum_bind _ _ _).trans (wsum_congr fun b _ => (wsum_bind _ _ _).trans ?_)
      cases b
      · rfl
      · refine wsum_congr fun stop _ => ?_
        cases stop
        · exact wsum_map _ _ _
        · rfl
    have u : wait p (behind₁ t N q) = wait p N * wait p t := by
      refine (wsum_bind _ _ _).trans ((wsum_congr fun b _ => ?_).trans (wsum_mul _ _ _))
      refine (wsum_bind _ _ _).trans ?_
      cases b
      · exact wsum_zero fun _ _ => rfl
      · refine Eq.trans (wsum_congr fun stop _ => ?_) (Nat.mul_one _).symm
        cases stop
        · exact (wsum_map _ _ _).trans (wsum_zero fun _ _ => rfl)
        · rfl
    rw [u, z, kT, kt]
    rw [kt] at v
    change (at_ p o.1 o.2 * at_ p k.1 k.2 + at_ p k.1 k.2 * wait p N) * (_ * wsize _ N + (at_ p k.1 k.2 *
      (wsize _ N * _) + at_ p k.1 k.2 * wait p N)) + at_ p k.1 k.2 * wait p N * at_ p o.1 o.2 =
      at_ p k.1 k.2 * wait p N * (_ + at_ p o.1 o.2 * _) + at_ p o.1 o.2 * at_ p k.1 k.2 +
        (at_ p o.1 o.2 * at_ p k.1 k.2 + at_ p k.1 k.2 * wait p N) * (at_ p k.1 k.2 * wsize _ N + at_ p k.1 k.2 * wait p N * _) at w
    generalize wsum (heavy p) (fun b => cond b (wsum _ _ N) _) t = d at *
    generalize wsum (heavy p) (fun b => cond b 1 _) N = g' at *
    exact even_of x g v w

end Environment

variable {S : Type} {W : World S} {s : S} {w : Bool} {q : Tr (Bool × Bool)} {D : Tr (Tr (Bool × Bool))}

/-- The two sides that step REP177 compares are equal, for all weights. -/
theorem InnerRun.equal (h : InnerRun W s w q D) (u : Tr (Bool × Bool)) (hu : Waits u) (p : Nat × Nat) :
    wsum (heavy p) (hits W u) (W.ask true s) * (wsize (heavy p) D - 1) =
      wmarks (heavy p) u D * (wsize (heavy p) (W.ask true s) - wsize (heavy p) D) := by
  have := h.balanced.even u hu p
  rw [hits_wmarks fun y hy => ⟨_, kn_of_mem hy⟩, ← wsize_map (ω := heavy p) (fun y : Bool × S => look W y.2)]
  exact this

/-- **Both edges are excluded**, by step REP189: the run that waits is inside each part that fits. -/
theorem InnerRun.inside (h : InnerRun W s w q D) : ¬ Edged W s D := fun e =>
  held_unbalanced h.late h.fair h.goes h.waits h.single h.held e h.equal

end Cleap.Trace.Obs.FieldsEnv.Nine
