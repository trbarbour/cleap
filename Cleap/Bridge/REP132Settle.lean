import Cleap.Bridge.REP132Low
import Cleap.Bridge.REP132Same

/-!
# Cleap.Bridge.REP132Settle: nine tests where five runs show one value (step REP132)

Brief REP132 of the work packages after #1201 (#1258); doc/DESIGN.md D24, D33, Q22. All runs of `x₂` show one value. If
two pieces pass the nine tests, and one ends at the start where the other one goes on with too few ends, then only
finitely many things can be the case: which tree goes on, which one goes on on the other side, and where a piece ends
that knows `x₂`. For each of them the counts of step REP122 are equations between four unknown numbers. Here one pair
of weights refutes each of them, and it may be another one for each.

* `cut_eq`, `Places.ways`, `stop_eq`: the equations. `opens_le`: a piece ends at the start at most as often as it runs
  without `x₁`.
* `Bars`, `Lone`, `Twin`: the conditions on the weights of the trees, one for each kind of case.
* **`Settles`**: a condition on the environment alone: each case is refuted. A program can check it.
* **`enough_settles`**: then there are always enough ends.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P : Pc} {w : Bool} {ω : Wt}

/-! ## The equations -/

/-- Each side of each choice counts once. -/
def unit : Wt := fun _ _ => 1

theorem wsize_unit {β : Type} : ∀ t : Tr β, wsize unit t = t.size
  | .leaf _ => rfl
  | .node _ l r => by
    show 1 * wsize unit l + 1 * wsize unit r = _
    rw [Nat.one_mul, Nat.one_mul, wsize_unit l, wsize_unit r]; rfl

/-- A piece ends at the start at most as often as it has own runs without `x₁`. -/
theorem opens_le (l : Late W s) : ∀ P : Pc, wsum ω (opens W) (run W P s) ≤ wskip ω w P
  | .done _ => Nat.le_of_eq (opens_not l.wait)
  | .toss _ P Q => Nat.add_le_add (Nat.mul_le_mul_left _ (opens_le l P)) (Nat.mul_le_mul_left _ (opens_le l Q))
  | .ask false A B => by
    rw [wsum_zero fun y hy => by
      obtain ⟨t, ht, hy⟩ := mem_ask.mp hy
      exact opens_kn ((l.settle t ht).run hy)]
    exact Nat.zero_le _
  | .ask true A B => by
    rw [wsum_zero fun y hy => opens_kn (asks true A B s y hy)]
    exact Nat.zero_le _

/-- The weight of the ends at the start. -/
abbrev early (W : World S) (s : S) (ω : Wt) (R : Pc) : Nat := wsum ω (opens W) (run W R s)

/-- With these weights the runs of `x₂` are lighter than those of `x₁`, which may as well be read after it. -/
def Usable (W : World S) (s : S) (ω : Wt) : Prop := Fair W s ω ∧ wsize ω (W.ask true s) < wboth W s ω
instance : Decidable (Usable W s ω) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The equation for a tree that goes on where the other piece ends at the start.** -/
theorem cut_eq (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (f : Fair W s ω) {x : Bool × S}
    {D : Tr (Bool × S)} (c : Cut W s R R' x D) :
    wskip ω w R * wsize ω (W.ask true s) + wskip ω w R' * wboth W s ω + early W s ω R =
      wskip ω w R' * wsize ω D + wskip ω w R * wboth W s ω + wsize ω (W.ask true s) * early W s ω R := by
  have a := wways_same o l f R
  have b : _ + early W s ω R = _ + _ * early W s ω R := wways_opens l R
  have e := c.wsize (ω := ω) o l hR
  omega

/-- The other piece has own runs without `x₁`. -/
theorem cut_some (pos : Counts ω) (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (u : Usable W s ω)
    {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) : 1 ≤ wskip ω w R' := by
  have e := cut_eq o l hR u.1 c
  have K := opens_pos_w pos l c.mem c.start
  have two : 2 ≤ wsize ω (W.ask true s) := Nat.le_trans (two_of_not l.wait) (sum_le_wsum pos _)
  refine Nat.pos_of_ne_zero fun z => ?_
  rw [z, Nat.zero_mul, Nat.zero_mul] at e
  have a := Nat.mul_le_mul_left (wskip ω w R) (Nat.le_of_lt u.2)
  have b : 2 * early W s ω R ≤ _ := Nat.mul_le_mul_right _ two
  change 1 ≤ early W s ω R at K
  omega

/-- **All such trees weigh the same.** -/
theorem cut_same (pos : Counts ω) (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (u : Usable W s ω)
    {x x' : Bool × S} {D D' : Tr (Bool × S)} (c : Cut W s R R' x D) (c' : Cut W s R R' x' D') :
    wsize ω D' = wsize ω D := by
  have e := cut_eq o l hR u.1 c
  have e' := cut_eq o l hR u.1 c'
  exact Nat.eq_of_mul_eq_mul_left (cut_some pos o l hR u c) (by omega)

/-- **The equation for a tree that goes on where the other piece ends and knows `x₂`.** -/
theorem stop_eq (o : One W s w) (hR : Loc W s R R' R R') (l : Late W s) (pos : Counts ω) {x : Bool × S}
    {D : Tr (Bool × S)} (c : Stop W s R R' x D) :
    wskip ω w R' * wsize ω D + wskip ω w R * wsize ω (look W x.2) =
      wskip ω w R + wskip ω w R' * wsize ω (look W x.2) ∧ wsize ω D ≤ wsize ω (look W x.2) ∧
        wskip ω w R < wskip ω w R' ∧ ¬ Knows W false x.2 := by
  obtain ⟨v, kx, k⟩ := c.knows
  obtain rfl := o.val l c.mem kx
  have a : ∀ z, (W.ask false x.2).Mem z → Knows W true z.2 := fun z hz => ⟨v, kx.keep hz⟩
  have n : wsize ω D ≤ wsize ω (W.ask false x.2) := by
    rw [show wsize ω (W.ask false x.2) = _ from rest_sum c.rests (fun _ => 1) a fun y hy => ⟨v, k y hy⟩]
    exact wsum_le fun y _ => wsize_pos pos _
  have two : 2 ≤ wsize ω D := Nat.le_trans c.two (sum_le_wsum pos D)
  have no : ¬ Knows W false x.2 := fun h => by
    rw [h.wsize] at n
    exact absurd (Nat.le_trans two n) (by decide)
  have e₁ := wsize_run (ω := ω) kx R
  have e₂ := ends_same (ω := ω) c.rests c.reruns a k
  rw [← show wtotal W x.2 ω v R = _ from wtotal_same hR (skip_known (l := false) c.mem no kx).1] at e₂
  change _ = _ + wtotal W x.2 ω v R at e₁
  have q : wsize ω (look W x.2) = wsize ω (W.ask false x.2) :=
    (wsum_bind _ _ _).trans (wsum_congr fun z hz => (wsize_map _ _).trans (kx.keep hz).wsum)
  rw [q]
  exact ⟨by omega, n, par_less pos hR c.mem kx c.two k c.rests c.reruns, no⟩

/-- **The ways after the two pieces**, if all trees that go on for `R'` weigh `a`, and those for `R` weigh `a'`. -/
theorem Places.ways (pos : Counts ω) (l : Late W s) {a a' : Nat} (no : ∀ x D, ¬ Stop W s R R' x D)
    (h : ∀ x D, Cut W s R R' x D → wsize ω D = a) (h' : ∀ x D, Cut W s R' R x D → wsize ω D = a') :
    ∀ {D D' : Tr (Bool × S)}, Places W s R R' D D' →
      wsum ω (fun y => wsize ω (W.ask true y.2)) D' + wsize ω (W.ask true s) * wsum ω (opens W) D +
          a' * wsum ω (opens W) D' ≤
        wsum ω (fun y => wsize ω (W.ask true y.2)) D + a * wsum ω (opens W) D +
          wsize ω (W.ask true s) * wsum ω (opens W) D'
  | .leaf x, .leaf x', c => by
    rw [show wsum ω (opens W) (Tr.leaf x) = 0 from opens_kn c.2.1,
      show wsum ω (opens W) (Tr.leaf x') = 0 from opens_kn c.2.2]
    exact Nat.le_of_eq (wsize_res c.1.2).symm
  | .node p _ _, .node _ _ _, ⟨e, c₁, c₂⟩ => by
    subst e
    have a := Nat.mul_le_mul_left (ω p false) (c₁.ways pos l no h h')
    have b := Nat.mul_le_mul_left (ω p true) (c₂.ways pos l no h h')
    simp only [wsum, Nat.mul_add, Nat.mul_left_comm (ω p false), Nat.mul_left_comm (ω p true)] at a b ⊢
    omega
  | .leaf x, .node p u u', c => by
    rcases c with c | c
    · exact (no _ _ c).elim
    · rw [show wsum ω (opens W) (Tr.leaf x) = 1 from opens_not (c.start ▸ l.wait),
        wsum_zero (f := opens W) fun y hy => opens_kn (c.past y hy).1,
        wsum_congr (g := fun _ => 1) fun y hy => (c.past y hy).1.wsize]
      show wsize ω _ + _ * 1 + _ * 0 ≤ wsize ω (W.ask true x.2) + _ * 1 + _ * 0
      rw [h _ _ c, c.start]
      omega
  | .node p u u', .leaf x, c => by
    rcases c with c | c
    · obtain ⟨v, kx, k⟩ := c.knows
      rw [show wsum ω (opens W) (Tr.leaf x) = 0 from opens_kn ⟨v, kx⟩,
        wsum_zero (f := opens W) fun y hy => opens_kn ⟨v, k y hy⟩,
        wsum_congr (g := fun _ => 1) fun y hy => (k y hy).wsum]
      show wsize ω (W.ask true x.2) + _ * 0 + _ * 0 ≤ wsize ω _ + _ * 0 + _ * 0
      rw [show wsize ω (W.ask true x.2) = 1 from kx.wsum]
      exact wsize_pos pos _
    · rw [show wsum ω (opens W) (Tr.leaf x) = 1 from opens_not (c.start ▸ l.wait),
        wsum_zero (f := opens W) fun y hy => opens_kn (c.past y hy).1,
        wsum_congr (t := .node p u u') (g := fun _ => 1) fun y hy => (c.past y hy).1.wsize]
      show wsize ω (W.ask true x.2) + _ * 0 + _ * 1 ≤ wsize ω _ + _ * 0 + _ * 1
      rw [h' _ _ c, c.start]
      omega

/-- If the first piece never goes on where the second one ends at the start, the second one never ends there. -/
theorem Places.never (no : ∀ x D, ¬ Cut W s R' R x D) : ∀ {D D' : Tr (Bool × S)}, Places W s R R' D D' →
    wsum ω (opens W) D' = 0
  | .leaf _, .leaf _, c => opens_kn c.2.2
  | .node _ _ _, .node _ _ _, ⟨_, c₁, c₂⟩ => by
    unfold wsum
    rw [c₁.never no, c₂.never no, Nat.mul_zero, Nat.mul_zero]
  | .leaf _, .node _ _ _, c => wsum_zero fun y hy =>
      opens_kn (c.elim (fun c => c.knows.imp fun _ h => h.2 y hy) fun c => (c.past y hy).1)
  | .node _ _ _, .leaf _, c => c.elim (fun c => opens_kn (c.knows.imp fun _ h => h.1)) fun c => (no _ _ c).elim

/-! ## Numbers -/

/-- Trees of weight `d` go on from the start, which shows weight `B`, and trees of weight `n` go on where the other
piece ends and shows weight `N`. With `n` and `d` like this the other piece can't do both. -/
def Bars (B d N n : Nat) : Prop := (B - 1) * (N - n) < (N - 1) * (B - d)
instance (B d N n : Nat) : Decidable (Bars B d N n) := inferInstanceAs (Decidable (_ < _))

theorem bars_not {K B d N n u u' e : Nat} (some : 1 ≤ u') (two : 1 ≤ K) (le : e ≤ u) (i : n ≤ N) (j : 1 ≤ N) (b : 1 ≤ B)
    (h : u * K + u' * B + e = u' * d + u * B + K * e) (h' : u' * n + u * N = u + u' * N) : ¬ Bars B d N n := by
  intro bad
  unfold Bars at bad
  obtain ⟨g, rfl⟩ : ∃ g, u = e + g := ⟨u - e, by omega⟩
  have a : u' * B + (e + g) ≤ u' * d + (e + g) * B := by
    have : 1 * g ≤ K * g := Nat.mul_le_mul_right g two
    rw [Nat.mul_comm (e + g) K, Nat.mul_add] at h
    omega
  generalize e + g = u at a h'
  obtain ⟨B, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = n + m := ⟨N - n, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, n + m = c + 1 := ⟨n + m - 1, by omega⟩
  rw [Nat.add_sub_cancel_left, hc, Nat.add_sub_cancel, Nat.add_sub_cancel] at bad
  by_cases hd : B + 1 ≤ d
  · rw [Nat.sub_eq_zero_of_le hd] at bad
    exact absurd bad (Nat.not_lt_zero _)
  obtain ⟨r, hr⟩ : ∃ r, B + 1 = d + r := ⟨B + 1 - d, by omega⟩
  rw [show B + 1 - d = r by omega] at bad
  -- `u' * r ≤ u * B` and `u' * m = u * c`
  have a : u' * r ≤ u * B := by
    have e := Nat.mul_add u' d r
    rw [← hr] at e
    rw [Nat.mul_succ u B] at a
    omega
  have h' : u' * m = u * c := by
    rw [Nat.mul_add u' n m, hc, Nat.mul_succ] at h'
    omega
  have x := Nat.mul_le_mul_right c a
  have y := Nat.mul_lt_mul_of_pos_left bad some
  rw [Nat.mul_right_comm u B c, ← h'] at x
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm u' B m, Nat.mul_right_comm u' c r] at y
  omega

/-- Three numbers to add three equations with. -/
abbrev Mix := Int × Int × Int

/-- The factor of each unknown in the sum of the three equations: of the own runs without `x₁` of either piece that
don't end at the start, and of those that do. -/
def factors (K B d d' : Int) (m : Mix) : Int × Int × Int × Int :=
  let f := m.1 * (K - B) + m.2.1 * (B - d') + m.2.2 * (B - K)
  let f' := m.1 * (B - d) + m.2.1 * (K - B) + m.2.2 * (K - B)
  (f, f', f + (m.1 * (1 - K) + m.2.2 * (K - d)), f' + (m.2.1 * (1 - K) + m.2.2 * (d' - K)))

/-- **The equations have no solution**, since their sum has no negative factor: both pieces end at the start. -/
def Refutes (K B d d' : Int) (m : Mix) : Prop :=
  let f := factors K B d d' m
  0 ≤ f.1 ∧ 0 ≤ f.2.1 ∧ 0 ≤ f.2.2.1 ∧ 0 ≤ f.2.2.2 ∧ (0 < f.2.2.1 ∨ 0 < f.2.2.2)
instance (K B d d' : Int) (m : Mix) : Decidable (Refutes K B d d' m) := inferInstanceAs (Decidable (_ ∧ _))

/-- The same if only the first piece ends at the start. Then there is no second equation, and no fourth unknown. -/
def Refutes₁ (K B d : Int) (m : Mix) : Prop :=
  let f := factors K B d K m
  m.2.1 = 0 ∧ 0 ≤ f.1 ∧ 0 ≤ f.2.1 ∧ 0 < f.2.2.1
instance (K B d : Int) (m : Mix) : Decidable (Refutes₁ K B d m) := inferInstanceAs (Decidable (_ ∧ _))

theorem sum_factors {K B d d' u u' e e' : Int} (m : Mix)
    (h₁ : m.1 * ((K - B) * u + (B - d) * u' + (1 - K) * e) = 0)
    (h₂ : m.2.1 * ((B - d') * u + (K - B) * u' + (1 - K) * e') = 0)
    (h₃ : (B - K) * u + (K - B) * u' + (K - d) * e + (d' - K) * e' = 0) :
    let f := factors K B d d' m
    f.1 * (u - e) + f.2.1 * (u' - e') + f.2.2.1 * e + f.2.2.2 * e' = 0 := by
  obtain ⟨a, b, c⟩ := m
  have h₃ := congrArg (c * ·) h₃
  simp only [factors] at h₁ h₂ h₃ ⊢
  generalize B - K = p at *
  generalize K - B = p' at *
  generalize B - d = q at *
  generalize B - d' = q' at *
  generalize 1 - K = r at *
  generalize K - d = v at *
  generalize d' - K = v' at *
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc] at h₁ h₂ h₃ ⊢
  omega

theorem refutes_not {K B d d' u u' e e' : Int} {m : Mix} (r : Refutes K B d d' m) (i : 0 < e) (i' : 0 < e') (j : e ≤ u)
    (j' : e' ≤ u') (h₁ : (K - B) * u + (B - d) * u' + (1 - K) * e = 0)
    (h₂ : (B - d') * u + (K - B) * u' + (1 - K) * e' = 0)
    (h₃ : (B - K) * u + (K - B) * u' + (K - d) * e + (d' - K) * e' = 0) : False := by
  have z := sum_factors m (by rw [h₁, Int.mul_zero]) (by rw [h₂, Int.mul_zero]) h₃
  obtain ⟨a, b, c, d, p⟩ := r
  have a := Int.mul_nonneg a (Int.sub_nonneg_of_le j)
  have b := Int.mul_nonneg b (Int.sub_nonneg_of_le j')
  have c := Int.mul_nonneg c (Int.le_of_lt i)
  have d := Int.mul_nonneg d (Int.le_of_lt i')
  have p := p.imp (Int.mul_pos · i) (Int.mul_pos · i')
  simp only [] at z
  omega

theorem refutes₁_not {K B d u u' e : Int} {m : Mix} (r : Refutes₁ K B d m) (i : 0 < e) (j : e ≤ u) (j' : 0 ≤ u')
    (h₁ : (K - B) * u + (B - d) * u' + (1 - K) * e = 0) (h₃ : (B - K) * u + (K - B) * u' + (K - d) * e = 0) :
    False := by
  have z := sum_factors (K := K) (B := B) (d := d) (d' := K) (u := u) (u' := u') (e := e) (e' := 0) m
    (by rw [h₁, Int.mul_zero]) (by rw [r.1, Int.zero_mul]) (by rw [Int.mul_zero, Int.add_zero]; exact h₃)
  obtain ⟨_, a, b, c⟩ := r
  have a := Int.mul_nonneg a (Int.sub_nonneg_of_le j)
  have b := Int.mul_nonneg b j'
  have c := Int.mul_pos c i
  simp only [Int.sub_zero, Int.mul_zero, Int.add_zero] at z
  omega

/-- What to add the equations with, if anything does: it lets two of the factors vanish. -/
def mixes (K B d d' : Int) : List Mix :=
  let c : List Mix := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  let f := c.map (factors K B d d')
  let cols : List Mix := [fun x => x.1, fun x => x.2.1, fun x => x.2.2.1, fun x => x.2.2.2].map
    fun (g : Int × Int × Int × Int → Int) => (g (f.getD 0 (0, 0, 0, 0)), g (f.getD 1 (0, 0, 0, 0)),
      g (f.getD 2 (0, 0, 0, 0)))
  cols.flatMap fun a => cols.map fun b =>
    (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The same without the second equation: it lets one of the factors vanish. -/
def mixes₁ (K B d : Int) : List Mix :=
  let x := factors K B d K (1, 0, 0)
  let y := factors K B d K (0, 0, 1)
  [(y.1, 0, -x.1), (-y.1, 0, x.1), (y.2.1, 0, -x.2.1), (-y.2.1, 0, x.2.1), (y.2.2.1, 0, -x.2.2.1),
    (-y.2.2.1, 0, x.2.2.1)]

/-- Both pieces end at the start, the trees that go on weigh `d` and `d'`, and the equations have no solution. -/
def Twin (K B d d' : Nat) : Prop := ∃ m ∈ mixes K B d d', Refutes K B d d' m
instance (K B d d' : Nat) : Decidable (Twin K B d d') := inferInstanceAs (Decidable (∃ _ ∈ _, _))
/-- Only one piece ends at the start, and the equations have no solution. -/
def Lone (K B d : Nat) : Prop := ∃ m ∈ mixes₁ K B d, Refutes₁ K B d m
instance (K B d : Nat) : Decidable (Lone K B d) := inferInstanceAs (Decidable (∃ _ ∈ _, _))

theorem twin_not {K B d d' u u' e e' : Nat} (t : Twin K B d d') (i : 1 ≤ e) (i' : 1 ≤ e') (j : e ≤ u) (j' : e' ≤ u')
    (h₁ : u * K + u' * B + e = u' * d + u * B + K * e) (h₂ : u' * K + u * B + e' = u * d' + u' * B + K * e')
    (h₃ : u' * K + u * B + K * e + d' * e' = u * K + u' * B + d * e + K * e') : False := by
  obtain ⟨m, _, r⟩ := t
  have h₁ := congrArg (Nat.cast (R := Int)) h₁
  have h₂ := congrArg (Nat.cast (R := Int)) h₂
  have h₃ := congrArg (Nat.cast (R := Int)) h₃
  simp only [Int.natCast_add, Int.natCast_mul] at h₁ h₂ h₃
  refine refutes_not (u := u) (u' := u') (e := e) (e' := e') r (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  all_goals
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_comm _ (u : Int), Int.mul_comm _ (u' : Int)]
    omega

theorem lone_not {K B d u u' e : Nat} (t : Lone K B d) (i : 1 ≤ e) (j : e ≤ u)
    (h₁ : u * K + u' * B + e = u' * d + u * B + K * e)
    (h₃ : u' * K + u * B + K * e = u * K + u' * B + d * e) : False := by
  obtain ⟨m, _, r⟩ := t
  have h₁ := congrArg (Nat.cast (R := Int)) h₁
  have h₃ := congrArg (Nat.cast (R := Int)) h₃
  simp only [Int.natCast_add, Int.natCast_mul] at h₁ h₃
  refine refutes₁_not (u := u) (u' := u') (e := e) r (by omega) (by omega) (by omega) ?_ ?_
  all_goals
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_comm _ (u : Int), Int.mul_comm _ (u' : Int)]
    omega

/-! ## The condition on the environment -/

/-- All ways to show a tree with ends that know `x₂`, whose value is `w`. -/
def covers (W : World S) (s : S) (w : Bool) : Tr (Bool × Bool) → List (Tr (Tr (Bool × Bool))) :=
  tiles (fun t => if t ∈ shown W w (W.ask true s) ∨ t = .leaf (false, w) ∨ t = .leaf (true, w) then [.leaf t] else [])
    .node

theorem gather_shows : ∀ D : Tr (Bool × S), gather Tr.node (fun y => Tr.leaf (look W y.2)) D = shows W D
  | .leaf _ => rfl
  | .node _ l r => both₂ _ (gather_shows l) (gather_shows r)

theorem covers_mem {D : Tr (Bool × S)} (p : ∀ y, D.Mem y → Past W s y.2) (k : ∀ y, D.Mem y → Kn W true w y.2) :
    shows W D ∈ covers W s w (D.bind fun y => look W y.2) := by
  rw [← gather_shows]
  refine tiles_mem fun y hy => ?_
  rw [ite_eq_left (past_look (p y hy) (k y hy))]
  exact List.mem_singleton_self _

/-- The leaves of a tree. -/
def leafs {β : Type} : Tr β → List β
  | .leaf y => [y]
  | .node _ l r => leafs l ++ leafs r

theorem leafs_mem {β : Type} {y : β} : ∀ {t : Tr β}, y ∈ leafs t → t.Mem y
  | .leaf _, h => List.mem_singleton.mp h
  | .node _ _ _, h => (List.mem_append.mp h).imp leafs_mem leafs_mem

/-- What an end shows that knows `x₂` and leaves `x₁` open, with all ways to go on there. -/
def halts (W : World S) (s : S) (w : Bool) : List (Tr (Bool × Bool) × Tr (Tr (Bool × Bool))) :=
  (shown W w (W.ask true s)).flatMap fun q => ((covers W s w q).filter fun D => decide (2 ≤ D.size)).map (q, ·)

/-- The trees with two or more ends that can go on from the start. -/
def onward (W : World S) (s : S) (w : Bool) : List (Tr (Tr (Bool × Bool))) :=
  (covers W s w (look W s)).filter fun D => decide (2 ≤ D.size)

/-- **The tree `D` can't go on where the other piece ends at the start.** For each thing that can be the case besides,
some of the weights refute it. -/
structure Barred (W : World S) (s : S) (w : Bool) (Ω : List Wt) (D : Tr (Tr (Bool × Bool))) : Prop where
  /-- The piece ends elsewhere too, and knows `x₂` there. -/
  halt : ∀ h ∈ halts W s w, ∃ ω ∈ Ω, Bars (wboth W s ω) (wsize ω D) (wsize ω h.1) (wsize ω h.2)
  /-- Only one piece ends at the start. -/
  lone : (∃ ω ∈ Ω, Lone (wsize ω (W.ask true s)) (wboth W s ω) (wsize ω D)) ∨ ∃ b, Low W s b D
  /-- Then the other piece does not end elsewhere. -/
  back : halts W s w = [] ∨ ∃ ω ∈ Ω, wsize ω D < wsize ω (W.ask true s)
  /-- Both pieces end at the start, and the tree `D'` goes on for the other one. -/
  twin : ∀ D' ∈ onward W s w, (∀ h ∈ halts W s w,
      (∃ ω ∈ Ω, Bars (wboth W s ω) (wsize ω D') (wsize ω h.1) (wsize ω h.2)) ∨
        ∃ ω ∈ Ω, wsize ω D < wsize ω (W.ask true s) ∧ wsize ω (W.ask true s) ≤ wsize ω D') ∧
    ((∃ ω ∈ Ω, Twin (wsize ω (W.ask true s)) (wboth W s ω) (wsize ω D) (wsize ω D')) ∨
      D' = D ∧ ∃ q ∈ leafs D, Waits q ∧ ¬ q.size = D.size)

/-- **The condition on the environment**: all runs of `x₂` show one value, and no tree with fewer ends can go on from
the start. -/
structure Settles (W : World S) (s : S) (w : Bool) (Ω : List Wt) : Prop where
  one : One W s w
  usable : ∀ ω ∈ unit :: Ω, Usable W s ω
  few : ∀ D ∈ onward W s w, D.size < (W.ask true s).size → Barred W s w Ω D

/-! ## Why it does -/

theorem wsize_shows (D : Tr (Bool × S)) : wsize ω (shows W D) = wsize ω D := wsize_map _ _

theorem Cut.onward (o : One W s w) (l : Late W s) {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) :
    shows W D ∈ onward W s w := by
  refine List.mem_filter.mpr ⟨?_, decide_eq_true (Nat.le_trans c.two (Nat.le_of_eq (size_map _ _).symm))⟩
  rw [show look W s = D.bind fun y => look W y.2 from c.start ▸ look_same c.rests]
  exact covers_mem c.past (c.knows o l)

theorem Stop.halts (o : One W s w) (l : Late W s) {x : Bool × S} {D : Tr (Bool × S)} (c : Stop W s R R' x D)
    (no : ¬ Knows W false x.2) : (look W x.2, shows W D) ∈ halts W s w := by
  obtain ⟨v, kx, k⟩ := c.knows
  obtain rfl := o.val l c.mem kx
  refine List.mem_flatMap.mpr ⟨look W x.2, ?_, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨?_,
    decide_eq_true (Nat.le_trans c.two (Nat.le_of_eq (size_map _ _).symm))⟩, rfl⟩⟩
  · rcases (past_of l.wait c.mem ⟨v, kx⟩).2 with h | ⟨y, hy, e⟩
    · exact (no h).elim
    · rw [← e]
      exact shown_mem (o y hy) hy
  · rw [look_same c.rests]
    exact covers_mem (fun y hy => past_of l.wait (c.mem' y hy) ⟨v, k y hy⟩) k

/-- The weight of the ways after the two pieces, as an inequality between the counts. -/
theorem ways_le (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (f : Fair W s ω) {a a' : Nat}
    (h : wways W s ω R' + wsize ω (W.ask true s) * early W s ω R + a' * early W s ω R' ≤
      wways W s ω R + a * early W s ω R + wsize ω (W.ask true s) * early W s ω R') :
    wskip ω w R' * wsize ω (W.ask true s) + wskip ω w R * wboth W s ω + wsize ω (W.ask true s) * early W s ω R +
        a' * early W s ω R' ≤
      wskip ω w R * wsize ω (W.ask true s) + wskip ω w R' * wboth W s ω + a * early W s ω R +
        wsize ω (W.ask true s) * early W s ω R' := by
  have e := wways_same o l f R
  have e' := wways_same o l f R'
  rw [← wtotal_start o l hR] at e'
  omega

/-- **The two pieces pass the nine tests, and one ends at the start: then the other one does not go on with fewer ends
than there are runs of `x₂`.** -/
theorem not_few {Ω : List Wt} (pos : ∀ ω ∈ Ω, Counts ω) (h : Settles W s w Ω) (l : Late W s)
    (hR : Loc W s R R' R R') {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) :
    ¬ D.size < (W.ask true s).size := by
  intro few
  have o := h.one
  have use := fun ω (hω : ω ∈ Ω) => h.usable ω (List.mem_cons_of_mem _ hω)
  have b := h.few _ (c.onward o l) (Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _)) few)
  have pl := places l hR c.apart
  have all := fun ω (hω : ω ∈ Ω) x D₁ (c₁ : Cut W s R R' x D₁) => cut_same (pos ω hω) o l hR (use ω hω) c c₁
  -- where the piece ends and knows `x₂`
  have bar : ∀ {R R' : Pc} {x z : Bool × S} {D T : Tr (Bool × S)}, Loc W s R R' R R' → Cut W s R R' x D →
      Stop W s R R' z T → (∃ ω ∈ Ω, Bars (wboth W s ω) (wsize ω (shows W D)) (wsize ω (look W z.2))
        (wsize ω (shows W T))) → False := fun hR c st ⟨ω, hω, h⟩ => by
    obtain ⟨e, i, _, _⟩ := stop_eq (ω := ω) o hR l (pos ω hω) st
    rw [wsize_shows, wsize_shows] at h
    exact bars_not (cut_some (pos ω hω) o l hR (use ω hω) c) (wsize_pos (pos ω hω) _) (opens_le l _) i
      (wsize_pos (pos ω hω) _) (wsize_pos (pos ω hω) _) (cut_eq o l hR (use ω hω).1 c) e h
  have no : ∀ z T, ¬ Stop W s R R' z T := fun z T st =>
    bar hR c st (b.halt _ (st.halts o l (stop_eq (ω := unit) o hR l (fun _ _ => Nat.le_refl 1) st).2.2.2))
  -- the other piece ends elsewhere, and the trees that go on for it are not lighter than `x₂`
  have less : ∀ {z : Bool × S} {T : Tr (Bool × S)} {ω : Wt} {a' : Nat}, ω ∈ Ω → Stop W s R' R z T →
      wsize ω (shows W D) < wsize ω (W.ask true s) → wsize ω (W.ask true s) ≤ a' →
      (∀ x D₁, Cut W s R' R x D₁ → wsize ω D₁ = a') → False := fun {z T ω a'} hω st i i' all' => by
    have e := ways_le o l hR (use ω hω).1 (pl.ways (pos ω hω) l no (all ω hω) all')
    have q := (stop_eq (ω := ω) o hR.symm l (pos ω hω) st).2.2.1
    rw [wsize_shows] at i
    have a := Nat.mul_le_mul_right (early W s ω R) (Nat.le_of_lt i)
    have a' := Nat.mul_le_mul_right (early W s ω R') i'
    obtain ⟨g, hg⟩ : ∃ g, wboth W s ω = wsize ω (W.ask true s) + g := ⟨_, (Nat.add_sub_cancel' (Nat.le_of_lt
      (use ω hω).2)).symm⟩
    have j : 1 ≤ g := by have := (use ω hω).2; omega
    have := Nat.mul_lt_mul_of_pos_right q j
    rw [hg, Nat.mul_add, Nat.mul_add] at e
    omega
  have cuts' : ∀ {x' : Bool × S} {D' : Tr (Bool × S)}, Cut W s R' R x' D' → False := fun {x' D'} c' => by
    have t := b.twin _ (c'.onward o l)
    have all' := fun ω (hω : ω ∈ Ω) x D₁ (c₁ : Cut W s R' R x D₁) => cut_same (pos ω hω) o l hR.symm (use ω hω) c' c₁
    have no' : ∀ z T, ¬ Stop W s R' R z T := fun z T st => by
      rcases t.1 _ (st.halts o l (stop_eq (ω := unit) o hR.symm l (fun _ _ => Nat.le_refl 1) st).2.2.2) with
        h | ⟨ω, hω, i, i'⟩
      · exact bar hR.symm c' st h
      · rw [wsize_shows (D := D')] at i'
        exact less hω st i i' (all' ω hω)
    rcases t.2 with ⟨ω, hω, t⟩ | ⟨e, q, hq, big, ne⟩
    · rw [wsize_shows, wsize_shows] at t
      have f := (use ω hω).1
      have e₁ := cut_eq o l hR f c
      have e₂ := cut_eq o l hR.symm f c'
      have a := ways_le o l hR f (pl.ways (pos ω hω) l no (all ω hω) (all' ω hω))
      have a' := ways_le o l hR.symm f (pl.symm.ways (pos ω hω) l no' (all' ω hω) (all ω hω))
      exact twin_not (e := early W s ω R) (e' := early W s ω R') t
        (opens_pos_w (pos ω hω) l c.mem c.start) (opens_pos_w (pos ω hω) l c'.mem c'.start)
        (opens_le l _) (opens_le l _) e₁ e₂ (by omega)
    · have u := h.usable unit List.mem_cons_self
      have p : Counts unit := fun _ _ => Nat.le_refl 1
      have size_ := (size_map (fun y : Bool × S => look W y.2) D').symm.trans
        ((congrArg Tr.size e).trans (size_map _ D))
      refine ne ((same_ends o l hR no no' c c' e.symm (fun x D₁ c₁ => ?_) (fun x D₁ c₁ => ?_) q (leafs_mem hq)
        big).trans
        (size_map _ _).symm)
      · rw [← wsize_unit, ← wsize_unit]; exact cut_same p o l hR u c c₁
      · rw [← size_, ← wsize_unit, ← wsize_unit]; exact cut_same p o l hR.symm u c' c₁
  have never := fun ω => pl.never (ω := ω) fun _ _ c' => cuts' c'
  have no' : ∀ z T, ¬ Stop W s R' R z T := fun z T st => by
    rcases b.back with e | ⟨ω, hω, i⟩
    · have := st.halts o l (stop_eq (ω := unit) o hR.symm l (fun _ _ => Nat.le_refl 1) st).2.2.2
      rw [e] at this
      exact nomatch this
    · exact less hω st i (Nat.le_refl _) fun _ _ c' => (cuts' c').elim
  -- so only one piece ends at the start
  have two : ∀ {ω : Wt}, Counts ω → Usable W s ω →
      wskip ω w R * wsize ω (W.ask true s) + wskip ω w R' * wboth W s ω + early W s ω R =
        wskip ω w R' * wsize ω D + wskip ω w R * wboth W s ω + wsize ω (W.ask true s) * early W s ω R ∧
      wskip ω w R' * wsize ω (W.ask true s) + wskip ω w R * wboth W s ω + wsize ω (W.ask true s) * early W s ω R =
        wskip ω w R * wsize ω (W.ask true s) + wskip ω w R' * wboth W s ω + wsize ω D * early W s ω R :=
    fun {ω} p u => by
      have all := fun x D₁ (c₁ : Cut W s R R' x D₁) => cut_same p o l hR u c c₁
      have a := ways_le o l hR u.1 (pl.ways (a' := 0) p l no all fun _ _ c' => (cuts' c').elim)
      have a' := ways_le o l hR.symm u.1 (pl.symm.ways (a := 0) p l no' (fun _ _ c' => (cuts' c').elim) all)
      have z : early W s ω R' = 0 := never ω
      rw [z, Nat.mul_zero, Nat.mul_zero] at a a'
      exact ⟨cut_eq o l hR u.1 c, by omega⟩
  rcases b.lone with ⟨ω, hω, t⟩ | ⟨b, f, κ, hκ, u, hu, δ, hδ, some, low⟩
  · rw [wsize_shows] at t
    obtain ⟨h₁, h₃⟩ := two (pos ω hω) (use ω hω)
    exact lone_not (e := early W s ω R) t (opens_pos_w (pos ω hω) l c.mem c.start) (opens_le l _) h₁ h₃
  · obtain ⟨e, g, eg⟩ := early_pol (w := w) l b R
    have z := below_zero low (e := e) (p := mul g (mul κ u)) (fun M i => ?_) 1 (Nat.le_refl 1)
    · have := opens_pos_w (R := R) (side_counts b (Nat.le_refl 1)) l c.mem c.start
      rw [(eg 1).1, z] at this
      exact absurd this (by decide)
    · have K := less_ev M hκ
      have B := less_ev M hu
      have d := less_ev M hδ
      rw [ev_psize, ev_psize] at K B
      rw [ev_psize, show ev [1] M = 1 from rfl] at d
      have n := ev_pos i some
      obtain ⟨h₁, h₃⟩ := two (side_counts b i) ⟨f.fair M,
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right n) (Nat.le_of_eq B.symm)⟩
      unfold wboth early at h₁ h₃
      rw [← wsize_shows D, B, K, d, (eg M).2, (eg M).1] at h₁ h₃
      rw [ev_mul, ev_mul, ev_mul, ev_mul, ev_add]
      exact lone_sum h₁ h₃

/-- **The ends are enough for any two pieces that pass the tests.** -/
theorem enough_settles {Ω : List Wt} (pos : ∀ ω ∈ Ω, Counts ω) (h : Settles W s w Ω) (l : Late W s)
    (hR : Loc W s R R' R R') : Enough W s R R' := by
  intro b D c v
  have o := h.one
  by_cases e : v = w
  · subst e
    rw [cnt_start_sum, sum_congr (g := fun _ => 1) fun t ht => cnt_kn (o t ht ▸ kn_of_mem ht),
      sum_congr (t := D) (g := fun _ => 1) fun y hy => cnt_kn (c.knows o l y hy)]
    exact Nat.le_of_not_lt (not_few pos h l hR c)
  · rw [cnt_start_sum, zero_sum fun t ht => cnt_other (kn_of_mem ht) fun h => e (h.symm.trans (o t ht))]
    exact Nat.zero_le _

/-! ## For programs -/

open KicsLean Uses

variable {d : Tm [] Duo} {e e' : Part}

/-- **The condition `Settles`**, with one weight for each side of a choice, wherever it is. -/
def Settles₂ (d : Tm [] Duo) (L : List (Nat × Nat)) : Prop :=
  (∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧ ∃ w, Settles (world₂ d) empty w (L.map fun p => sides p.1 p.2)

section Decide

variable {S : Type} (W : World S) (s : S) (w : Bool) (Ω : List Wt)

instance (D : Tr (Tr (Bool × Bool))) : Decidable (Barred W s w Ω D) :=
  decidable_of_iff ((∀ h ∈ halts W s w, ∃ ω ∈ Ω, Bars (wboth W s ω) (wsize ω D) (wsize ω h.1) (wsize ω h.2)) ∧
      ((∃ ω ∈ Ω, Lone (wsize ω (W.ask true s)) (wboth W s ω) (wsize ω D)) ∨ ∃ b, Low W s b D) ∧
      (halts W s w = [] ∨ ∃ ω ∈ Ω, wsize ω D < wsize ω (W.ask true s)) ∧
      ∀ D' ∈ onward W s w, (∀ h ∈ halts W s w,
          (∃ ω ∈ Ω, Bars (wboth W s ω) (wsize ω D') (wsize ω h.1) (wsize ω h.2)) ∨
            ∃ ω ∈ Ω, wsize ω D < wsize ω (W.ask true s) ∧ wsize ω (W.ask true s) ≤ wsize ω D') ∧
        ((∃ ω ∈ Ω, Twin (wsize ω (W.ask true s)) (wboth W s ω) (wsize ω D) (wsize ω D')) ∨
          D' = D ∧ ∃ q ∈ leafs D, Waits q ∧ ¬ q.size = D.size))
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

instance [Decidable (One W s w)] : Decidable (Settles W s w Ω) :=
  decidable_of_iff (One W s w ∧ (∀ ω ∈ unit :: Ω, Usable W s ω) ∧
      ∀ D ∈ onward W s w, D.size < (W.ask true s).size → Barred W s w Ω D)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

end Decide

instance (d : Tm [] Duo) (L : List (Nat × Nat)) : Decidable (Settles₂ d L) := inferInstanceAs (Decidable (_ ∧ ∃ _, _))

/-- **The environments for which nine tests are proved to do**: those of step REP122, and the kind of this step. -/
def Most (d : Tm [] Duo) : Prop := More d ∨ ∃ L, Settles₂ d L

theorem most_enough (l : Late (world₂ d) empty) (k : Most d) {R R' : Pc} (hR : Loc (world₂ d) empty R R' R R') :
    Enough (world₂ d) empty R R' := by
  rcases k with k | ⟨L, pos, w, k⟩
  · exact more_enough l k hR
  · refine enough_settles (fun ω hω => ?_) k l hR
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hω
    exact fun _ b => by cases b <;> first | exact (pos p hp).1 | exact (pos p hp).2

/-- **In one environment of these kinds nine tests give `y` and `2y`**, wherever the pieces toss. -/
theorem most_env (k : Most d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  env_of (fun _ _ _ _ all => (leaves_or _ _).elim (fun l => nine_give l all) fun l =>
    nine_ends l all fun hR => ⟨most_enough l k hR, most_enough l k hR.symm⟩) h

end Cleap.Trace.Obs.FieldsEnv.Nine
