import Cleap.Bridge.REP154Carry

/-!
# Cleap.Bridge.REP154Parts: weights that aren't whole refute the cases that are left (step REP154)

Brief REP154 of the work packages after #1314 (#1379); doc/DESIGN.md D24, D33, Q22. All runs of `x₂` show one value. As
in step REP132, two pieces pass the nine tests, one of them ends at the start, and the other one goes on there with too
few ends. Only finitely many things can be the case, and weights refute each of them. Here the weights are fractions
(step REP154's `fsum`), and their equations come from the whole weights by `carry`.

* `Straight`: `x₁` may as well be read after `x₂`, whatever the weights. `equations`: for all whole weights.
* `cut_part`, `stop_part`, `lone_part`, `twin_part`: the equations for fractions.
* `Bar`, `Back`, `Lone₃`, `Twin₃`: the conditions on the weights of the trees, one for each kind of case. The weight `1`
  of one end has become a power `O` of the denominator.
* `Excluded`: pairs of trees that something else than weights excludes. `SameTree`: those of step REP132's `same_ends`.
* **`Refuted`**: a condition on the environment alone. A program can check it. **`enough_parts`**: it is enough.
* **`Mostly`**: the kinds of environments for which nine tests are proved to do, with those of this step.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P : Pc} {w : Bool} {ω : Wt}

/-! ## The equations for whole weights -/

/-- `x₁` may as well be read after `x₂`: the same choices, in the same places, with the same values. -/
def Straight (W : World S) (s : S) : Prop :=
  ((W.ask true s).bind fun t => res (W.ask false t.2)) = res (W.ask false s)
instance : Decidable (Straight W s) := inferInstanceAs (Decidable (_ = _))

theorem Straight.fair (h : Straight W s) (ω : Wt) : Fair W s ω := fun v => by
  have e := congrArg (wsum ω fun b => cond (b == v) 1 0) h
  unfold res at e
  rw [wsum_bind, wsum_map] at e
  rw [← e]
  exact wsum_congr fun t _ => (wsum_map (fun b : Bool => cond (b == v) 1 0) Prod.fst (W.ask false t.2)).symm

/-- The own runs of a piece without `x₁` where `x₂` is `v`, as a tree. -/
def skips (v : Bool) : Pc → Tr Nat
  | .done _ => .leaf 1
  | .toss p P Q => .node p (skips v P) (skips v Q)
  | .ask false _ _ => .leaf 0
  | .ask true P Q => cond v (skips v Q) (skips v P)

theorem wskip_skips (v : Bool) : ∀ P : Pc, wskip ω v P = wsum ω id (skips v P)
  | .done _ => rfl
  | .toss p P Q => both₂ (ω p false * · + ω p true * ·) (wskip_skips v P) (wskip_skips v Q)
  | .ask false _ _ => rfl
  | .ask true P Q => by
    cases v
    · exact wskip_skips false P
    · exact wskip_skips true Q

/-- The other piece has own runs without `x₁`, whatever the weights are. -/
theorem skips_some (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (u : Usable W s unit) {x : Bool × S}
    {D : Tr (Bool × S)} (c : Cut W s R R' x D) : 1 ≤ (skips w R').sum id := by
  have h := cut_some (fun _ _ => Nat.le_refl 1) o l hR u c
  rw [wskip_skips] at h
  have e : ∀ t : Tr Nat, wsum unit id t = t.sum id := by
    intro t
    induction t with
    | leaf _ => rfl
    | node _ l r h h' =>
      show 1 * _ + 1 * _ = _
      rw [Nat.one_mul, Nat.one_mul, h, h']; rfl
  rw [← e]; exact h

theorem cut_same' (pos : Counts ω) (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (f : Fair W s ω)
    (u : Usable W s unit) {x x' : Bool × S} {D D' : Tr (Bool × S)} (c : Cut W s R R' x D) (c' : Cut W s R R' x' D') :
    wsize ω D' = wsize ω D := by
  have e := cut_eq o l hR f c
  have e' := cut_eq o l hR f c'
  have i : 1 ≤ wskip ω w R' := by
    rw [wskip_skips]; exact Nat.le_trans (skips_some o l hR u c) (sum_le_wsum pos _)
  exact Nat.eq_of_mul_eq_mul_left i (by omega)

/-! ## The equations for fractions -/

/-- `N` is at least the depth of all trees of the piece. -/
def Deep (W : World S) (s : S) (w : Bool) (N : Nat) (R : Pc) : Prop := depth (run W R s) ≤ N ∧ depth (skips w R) ≤ N

/-- The own runs without `x₁`, and the ends at the start, with fractions. -/
abbrev skipF (q : Frac) (w : Bool) (N : Nat) (R : Pc) : Nat := fsum q id N (skips w R)
@[inherit_doc skipF] abbrev earlyF (W : World S) (s : S) (q : Frac) (N : Nat) (R : Pc) : Nat :=
  fsum q (opens W) N (run W R s)

/-- A piece ends at the start at most as often as it has own runs without `x₁`. -/
theorem early_le (l : Late W s) (q : Frac) : ∀ (P : Pc) (N : Nat), earlyF W s q N P ≤ skipF q w N P := by
  have none_ : ∀ {t : Tr (Bool × S)}, (∀ y, t.Mem y → Knows W true y.2) → ∀ N, fsum q (opens W) N t = 0 := by
    intro t
    induction t with
    | leaf y => intro h N; show _ * opens W y = 0; rw [opens_kn (h y rfl), Nat.mul_zero]
    | node _ a b ha hb =>
      intro h N
      show q.x * _ + q.y * _ = 0
      rw [ha (fun y hy => h y (.inl hy)), hb (fun y hy => h y (.inr hy)), Nat.mul_zero, Nat.mul_zero]
  intro P
  induction P with
  | done b => intro N; exact Nat.le_of_eq (congrArg (q.m ^ N * ·) (opens_not l.wait))
  | toss _ P Q hP hQ => intro N; exact Nat.add_le_add (Nat.mul_le_mul_left _ (hP _)) (Nat.mul_le_mul_left _ (hQ _))
  | ask m A B _ _ =>
    intro N
    cases m
    · refine Nat.le_trans (Nat.le_of_eq (none_ (fun y hy => ?_) N)) (Nat.zero_le _)
      obtain ⟨t, ht, hy⟩ := mem_ask.mp hy
      obtain ⟨v, k⟩ := l.settle t ht
      exact ⟨v, k.run hy⟩
    · exact Nat.le_trans (Nat.le_of_eq (none_ (asks true A B s) N)) (Nat.zero_le _)

theorem early_pos {q : Frac} (h : q.Pos) (l : Late W s) {x : Bool × S} (hx : (run W R s).Mem x) (e : x.2 = s)
    (N : Nat) : 1 ≤ earlyF W s q N R := by
  refine fsum_pos h N ?_
  have := opens_pos_w (ω := unit) (R := R) (fun _ _ => Nat.le_refl 1) l hx e
  have e : ∀ t : Tr (Bool × S), wsum unit (opens W) t = t.sum (opens W) := by
    intro t
    induction t with
    | leaf _ => rfl
    | node _ l r h h' =>
      show 1 * _ + 1 * _ = _
      rw [Nat.one_mul, Nat.one_mul, h, h']; rfl
  rwa [e] at this

section Near

variable {q : Frac} {N n T : Nat} (i : 1 ≤ q.m)
include i

theorem near_skip (h : Deep W s w N R) : Near (q.base T) (q.m ^ N * wskip (q.whole T) w R) (skipF q w N R) := by
  rw [wskip_skips]; exact near_sum i T id h.2

theorem near_early (h : Deep W s w N R) : Near (q.base T) (q.m ^ N * early W s (q.whole T) R) (earlyF W s q N R) :=
  near_sum i T _ h.1

theorem near_size {β : Type} {t : Tr β} (h : depth t ≤ n) :
    Near (q.base T) (q.m ^ n * wsize (q.whole T) t) (fsize q n t) :=
  near_sum i T _ h

omit i in
theorem near_one : Near (q.base T) (q.m ^ n * 1) (q.m ^ n) := by rw [Nat.mul_one]; exact .rfl

/-- **Where one piece ends at the start**, for fractions. -/
theorem cut_part (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (st : Straight W s) (hN : Deep W s w N R)
    (hN' : Deep W s w N R') (k : depth (W.ask true s) ≤ n) (b : depth (W.ask false s) ≤ n) {x : Bool × S}
    {D : Tr (Bool × S)} (c : Cut W s R R' x D) (d : depth (shows W D) ≤ n) :
    skipF q w N R * fsize q n (W.ask true s) + skipF q w N R' * fsize q n (W.ask false s) + earlyF W s q N R * q.m ^ n =
      skipF q w N R' * fsize q n (shows W D) + skipF q w N R * fsize q n (W.ask false s) +
        earlyF W s q N R * fsize q n (W.ask true s) := by
  refine carry i (n := N + n) fun T => ?_
  have e := cut_eq o l hR (st.fair (q.whole T)) c
  rw [← wsize_shows D, Nat.mul_comm (wsize _ _) (early ..), ← Nat.mul_one (early W s (q.whole T) R)] at e
  refine ⟨_, (((near_skip i hN).both (near_size i k)).plus ((near_skip i hN').both (near_size i b))).plus
    ((near_early i hN).both near_one), ?_⟩
  unfold wboth at e
  rw [e, Nat.mul_one]
  exact (((near_skip i hN').both (near_size i d)).plus ((near_skip i hN).both (near_size i b))).plus
    ((near_early i hN).both (near_size i k))

/-- **Where one piece ends and knows `x₂`**, for fractions. -/
theorem stop_part (pos : q.Pos) (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (hN : Deep W s w N R)
    (hN' : Deep W s w N R') {x : Bool × S} {D : Tr (Bool × S)} (c : Stop W s R R' x D) (d : depth (shows W D) ≤ n)
    (a : depth (look W x.2) ≤ n) :
    skipF q w N R' * fsize q n (shows W D) + skipF q w N R * fsize q n (look W x.2) =
      skipF q w N R * q.m ^ n + skipF q w N R' * fsize q n (look W x.2) := by
  refine carry i (n := N + n) fun T => ?_
  have e := (stop_eq o hR l (Frac.whole_counts pos T) c).1
  rw [← wsize_shows D, ← Nat.mul_one (wskip _ w R + _), Nat.add_mul, Nat.mul_assoc, Nat.mul_one (wsize ..)] at e
  refine ⟨_, ((near_skip i hN').both (near_size i d)).plus ((near_skip i hN).both (near_size i a)), ?_⟩
  rw [e]
  exact ((near_skip i hN).both near_one).plus ((near_skip i hN').both (near_size i a))

/-- **Both pieces end at the start, or only the first one**, for fractions. `a'` is the weight of the trees that go on
for the first piece, if there are any. -/
theorem ways_part (pos : q.Pos) (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') (st : Straight W s)
    (hN : Deep W s w N R) (hN' : Deep W s w N R') (k : depth (W.ask true s) ≤ n) (b : depth (W.ask false s) ≤ n)
    (no : ∀ x D, ¬ Stop W s R R' x D) (no' : ∀ x D, ¬ Stop W s R' R x D) {t t' : Tr (Tr (Bool × Bool))}
    (h : ∀ ω, Counts ω → ∀ x D, Cut W s R R' x D → wsize ω D = wsize ω t)
    (h' : ∀ ω, Counts ω → ∀ x D, Cut W s R' R x D → wsize ω D = wsize ω t') (d : depth t ≤ n) (d' : depth t' ≤ n)
    (pl : Places W s R R' (run W R s) (run W R' s)) :
    skipF q w N R' * fsize q n (W.ask true s) + skipF q w N R * fsize q n (W.ask false s) +
        earlyF W s q N R * fsize q n (W.ask true s) + earlyF W s q N R' * fsize q n t' =
      skipF q w N R * fsize q n (W.ask true s) + skipF q w N R' * fsize q n (W.ask false s) +
        earlyF W s q N R * fsize q n t + earlyF W s q N R' * fsize q n (W.ask true s) := by
  refine carry i (n := N + n) fun T => ?_
  have c := Frac.whole_counts pos T
  have a := ways_le o l hR (st.fair _) (pl.ways c l no (h _ c) (h' _ c))
  have a' := ways_le o l hR.symm (st.fair _) (pl.symm.ways c l no' (h' _ c) (h _ c))
  refine ⟨_, ((((near_skip i hN').both (near_size i k)).plus ((near_skip i hN).both (near_size i b))).plus
    ((near_early i hN).both (near_size i k))).plus ((near_early i hN').both (near_size i d')), ?_⟩
  have e : ∀ {x y : Nat}, x ≤ y → y ≤ x → x = y := Nat.le_antisymm
  unfold wboth at a a'
  rw [Nat.mul_comm (wsize _ (W.ask true s)) (early ..), Nat.mul_comm (wsize _ (W.ask true s)) (early ..),
    Nat.mul_comm (wsize _ t) (early ..), Nat.mul_comm (wsize _ t') (early ..)] at a a'
  rw [e a (by omega)]
  exact (((near_skip i hN).both (near_size i k)).plus ((near_skip i hN').both (near_size i b))).plus
    ((near_early i hN).both (near_size i d)) |>.plus ((near_early i hN').both (near_size i k))

end Near

/-! ## Numbers -/

section Numbers

variable {K B O d d' N n u u' e e' : Int}

/-- Trees of weight `d` go on from the start, which shows weight `B`, and trees of weight `n` go on where the other
piece ends and shows weight `N`. The runs of `x₂` weigh `K`, and one end weighs `O`. With numbers like these the other
piece can't do both. -/
def Bar (K B O d N n : Int) : Prop := O ≤ N ∧ (if O ≤ K then B - O else B - K) * (N - n) < (N - O) * (B - d)
instance : Decidable (Bar K B O d N n) := inferInstanceAs (Decidable (_ ∧ _))

/-- The own runs of the two pieces in the equation where one of them ends at the start: this lies between two bounds. -/
theorem between (j : 0 ≤ e) (j' : e ≤ u) (h : (K - B) * u + (B - d) * u' + (O - K) * e = 0) :
    (if O ≤ K then B - K else B - O) * u ≤ (B - d) * u' ∧ (B - d) * u' ≤ (if O ≤ K then B - O else B - K) * u := by
  have a : (B - d) * u' = (B - K) * u + (K - O) * e := by
    simp only [Int.sub_mul] at h ⊢; omega
  have b : (B - O) * u = (B - K) * u + (K - O) * u := by
    simp only [Int.sub_mul]; omega
  rw [a]
  split
  · rename_i i
    have x := Int.mul_nonneg (Int.sub_nonneg_of_le i) j
    have y := Int.mul_le_mul_of_nonneg_left j' (Int.sub_nonneg_of_le i)
    rw [b]; exact ⟨by omega, by omega⟩
  · rename_i i
    have x := Int.mul_nonneg (a := O - K) (by omega) j
    have y := Int.mul_le_mul_of_nonneg_left (c := O - K) j' (by omega)
    rw [Int.sub_mul] at x
    rw [Int.sub_mul, Int.sub_mul] at y
    rw [b, Int.sub_mul K O, Int.sub_mul K O]; exact ⟨by omega, by omega⟩

theorem bar_not (b : Bar K B O d N n) (some : 0 < u') (j : 0 ≤ e) (j' : e ≤ u)
    (h : (K - B) * u + (B - d) * u' + (O - K) * e = 0) (h' : (N - n) * u' = (N - O) * u) : False := by
  obtain ⟨i, b⟩ := b
  have a := Int.mul_le_mul_of_nonneg_left (between j j' h).2 (Int.sub_nonneg_of_le i)
  generalize (if O ≤ K then B - O else B - K) = c at a b
  have b := Int.mul_lt_mul_of_pos_right b some
  rw [Int.mul_left_comm _ c, ← h', ← Int.mul_assoc, ← Int.mul_assoc] at a
  omega

/-- The same, if it is the piece `R` that ends at the start and goes on elsewhere. -/
def Back (K B O d N n : Int) : Prop := O < N ∧
  ((N - n) * (B - d) < (if O ≤ K then B - K else B - O) * (N - O) ∨
    (if O ≤ K then B - O else B - K) * (N - O) < (N - n) * (B - d))
instance : Decidable (Back K B O d N n) := inferInstanceAs (Decidable (_ ∧ _))

theorem back_not (b : Back K B O d N n) (some : 0 < u) (j : 0 ≤ e) (j' : e ≤ u)
    (h : (K - B) * u + (B - d) * u' + (O - K) * e = 0) (h' : (N - n) * u = (N - O) * u') : False := by
  obtain ⟨i, b⟩ := b
  obtain ⟨l, r⟩ := between j j' h
  have l := Int.mul_le_mul_of_nonneg_left l (Int.sub_nonneg_of_le (Int.le_of_lt i))
  have r := Int.mul_le_mul_of_nonneg_left r (Int.sub_nonneg_of_le (Int.le_of_lt i))
  rw [Int.mul_left_comm (N - O) (B - d), ← h', Int.mul_left_comm (B - d), ← Int.mul_assoc, ← Int.mul_assoc] at l r
  rcases b with b | b
  · have b := Int.mul_lt_mul_of_pos_right b some
    rw [Int.mul_comm (N - O)] at l
    omega
  · have b := Int.mul_lt_mul_of_pos_right b some
    rw [Int.mul_comm (N - O)] at r
    omega

/-- The factor of each unknown in the sum of the three equations, as `factors` of step REP132. The weight of one end is
`O`, where it was `1`. -/
def factors₃ (K B O d d' : Int) (m : Mix) : Int × Int × Int × Int :=
  let f := m.1 * (K - B) + m.2.1 * (B - d') + m.2.2 * (B - K)
  let f' := m.1 * (B - d) + m.2.1 * (K - B) + m.2.2 * (K - B)
  (f, f', f + (m.1 * (O - K) + m.2.2 * (K - d)), f' + (m.2.1 * (O - K) + m.2.2 * (d' - K)))

/-- **The equations have no solution**: both pieces end at the start. -/
def Refutes₃ (K B O d d' : Int) (m : Mix) : Prop :=
  let f := factors₃ K B O d d' m
  0 ≤ f.1 ∧ 0 ≤ f.2.1 ∧ 0 ≤ f.2.2.1 ∧ 0 ≤ f.2.2.2 ∧ (0 < f.2.2.1 ∨ 0 < f.2.2.2)
instance (m : Mix) : Decidable (Refutes₃ K B O d d' m) := inferInstanceAs (Decidable (_ ∧ _))

/-- The same if only the first piece ends at the start. -/
def Alone₃ (K B O d : Int) (m : Mix) : Prop :=
  let f := factors₃ K B O d K m
  m.2.1 = 0 ∧ 0 ≤ f.1 ∧ 0 ≤ f.2.1 ∧ 0 < f.2.2.1
instance (m : Mix) : Decidable (Alone₃ K B O d m) := inferInstanceAs (Decidable (_ ∧ _))

theorem sum_factors₃ (m : Mix) (h₁ : m.1 * ((K - B) * u + (B - d) * u' + (O - K) * e) = 0)
    (h₂ : m.2.1 * ((B - d') * u + (K - B) * u' + (O - K) * e') = 0)
    (h₃ : (B - K) * u + (K - B) * u' + (K - d) * e + (d' - K) * e' = 0) :
    let f := factors₃ K B O d d' m
    f.1 * (u - e) + f.2.1 * (u' - e') + f.2.2.1 * e + f.2.2.2 * e' = 0 := by
  obtain ⟨a, b, c⟩ := m
  have h₃ := congrArg (c * ·) h₃
  simp only [factors₃] at h₁ h₂ h₃ ⊢
  generalize B - K = p at *
  generalize K - B = p' at *
  generalize B - d = q at *
  generalize B - d' = q' at *
  generalize O - K = r at *
  generalize K - d = v at *
  generalize d' - K = v' at *
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc] at h₁ h₂ h₃ ⊢
  omega

theorem refutes₃_not {m : Mix} (r : Refutes₃ K B O d d' m) (i : 0 < e) (i' : 0 < e') (j : e ≤ u) (j' : e' ≤ u')
    (h₁ : (K - B) * u + (B - d) * u' + (O - K) * e = 0) (h₂ : (B - d') * u + (K - B) * u' + (O - K) * e' = 0)
    (h₃ : (B - K) * u + (K - B) * u' + (K - d) * e + (d' - K) * e' = 0) : False := by
  have z := sum_factors₃ m (by rw [h₁, Int.mul_zero]) (by rw [h₂, Int.mul_zero]) h₃
  obtain ⟨a, b, c, d, p⟩ := r
  have a := Int.mul_nonneg a (Int.sub_nonneg_of_le j)
  have b := Int.mul_nonneg b (Int.sub_nonneg_of_le j')
  have c := Int.mul_nonneg c (Int.le_of_lt i)
  have d := Int.mul_nonneg d (Int.le_of_lt i')
  have p := p.imp (Int.mul_pos · i) (Int.mul_pos · i')
  simp only [] at z
  omega

theorem alone₃_not {m : Mix} (r : Alone₃ K B O d m) (i : 0 < e) (j : e ≤ u) (j' : 0 ≤ u')
    (h₁ : (K - B) * u + (B - d) * u' + (O - K) * e = 0) (h₃ : (B - K) * u + (K - B) * u' + (K - d) * e = 0) :
    False := by
  have z := sum_factors₃ (K := K) (B := B) (O := O) (d := d) (d' := K) (u := u) (u' := u') (e := e) (e' := 0) m
    (by rw [h₁, Int.mul_zero]) (by rw [r.1, Int.zero_mul]) (by rw [Int.mul_zero, Int.add_zero]; exact h₃)
  obtain ⟨_, a, b, c⟩ := r
  have a := Int.mul_nonneg a (Int.sub_nonneg_of_le j)
  have b := Int.mul_nonneg b j'
  have c := Int.mul_pos c i
  simp only [Int.sub_zero, Int.mul_zero, Int.add_zero] at z
  omega

/-- What to add the equations with, if anything does: it lets two of the factors vanish. -/
def mixes₃ (K B O d d' : Int) : List Mix :=
  let x := factors₃ K B O d d' (1, 0, 0)
  let y := factors₃ K B O d d' (0, 1, 0)
  let z := factors₃ K B O d d' (0, 0, 1)
  let cols : List Mix := [(x.1, y.1, z.1), (x.2.1, y.2.1, z.2.1), (x.2.2.1, y.2.2.1, z.2.2.1),
    (x.2.2.2, y.2.2.2, z.2.2.2)]
  cols.flatMap fun a => cols.map fun b =>
    (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The same without the second equation: it lets one of the factors vanish. -/
def solos₃ (K B O d : Int) : List Mix :=
  let x := factors₃ K B O d K (1, 0, 0)
  let y := factors₃ K B O d K (0, 0, 1)
  [(y.1, 0, -x.1), (-y.1, 0, x.1), (y.2.1, 0, -x.2.1), (-y.2.1, 0, x.2.1), (y.2.2.1, 0, -x.2.2.1),
    (-y.2.2.1, 0, x.2.2.1)]

/-- Both pieces end at the start, the trees that go on weigh `d` and `d'`, and the equations have no solution. -/
def Twin₃ (K B O d d' : Int) : Prop := ∃ m ∈ mixes₃ K B O d d', Refutes₃ K B O d d' m
instance : Decidable (Twin₃ K B O d d') := inferInstanceAs (Decidable (∃ _ ∈ _, _))
/-- Only one piece ends at the start, and the equations have no solution. -/
def Lone₃ (K B O d : Int) : Prop := ∃ m ∈ solos₃ K B O d, Alone₃ K B O d m
instance : Decidable (Lone₃ K B O d) := inferInstanceAs (Decidable (∃ _ ∈ _, _))

end Numbers

/-! ## The condition on the environment -/

/-- What is known of two trees that can't go on for the two pieces, for a reason other than their weights. -/
abbrev Pairs := Tr (Tr (Bool × Bool)) → Tr (Tr (Bool × Bool)) → Prop

/-- **No two pieces go on with two trees like these**, each where the other one ends at the start, if no piece ends
where it knows `x₂` and the other one goes on. -/
def Excluded (W : World S) (s : S) (X : Pairs) : Prop :=
  ∀ {R R' : Pc} {x x' : Bool × S} {D D' : Tr (Bool × S)}, Loc W s R R' R R' → (∀ x D, ¬ Stop W s R R' x D) →
    (∀ x D, ¬ Stop W s R' R x D) → Cut W s R R' x D → Cut W s R' R x' D' → ¬ X (shows W D) (shows W D')

/-- It is the same tree, and one of its ends leaves `x₁` open with another number of ways than the tree has ends. -/
def SameTree : Pairs := fun D D' => D' = D ∧ ∃ q ∈ leafs D, Waits q ∧ ¬ q.size = D.size
instance : DecidableRel SameTree := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Step REP132's `same_ends` excludes them. -/
theorem excluded_same (o : One W s w) (l : Late W s) (u : Usable W s unit) : Excluded W s SameTree :=
  fun {R R' x x' D D'} hR no no' c c' ⟨e, q, hq, big, ne⟩ => by
    have p : Counts unit := fun _ _ => Nat.le_refl 1
    have size_ := (size_map (fun y : Bool × S => look W y.2) D').symm.trans ((congrArg Tr.size e).trans (size_map _ D))
    refine ne ((same_ends o l hR no no' c c' e.symm (fun x D₁ c₁ => ?_) (fun x D₁ c₁ => ?_) q (leafs_mem hq)
      big).trans (size_map _ _).symm)
    · rw [← wsize_unit, ← wsize_unit]; exact cut_same p o l hR u c c₁
    · rw [← size_, ← wsize_unit, ← wsize_unit]; exact cut_same p o l hR.symm u c' c₁

/-- **The tree `D` can't go on where the other piece ends at the start.** For each thing that can be the case besides,
some of the fractions refute it. All weights are multiplied by the denominator to the power `n`. Two trees may also be
excluded by `X`. -/
structure Refuted (W : World S) (s : S) (w : Bool) (n : Nat) (Ω : List Frac) (X : Pairs)
    (D : Tr (Tr (Bool × Bool))) : Prop where
  /-- The piece ends elsewhere too, and knows `x₂` there. -/
  halt : ∀ h ∈ halts W s w, ∃ q ∈ Ω, Bar (fsize q n (W.ask true s)) (fsize q n (W.ask false s)) (q.m ^ n : Nat)
    (fsize q n D) (fsize q n h.1) (fsize q n h.2)
  /-- The other piece ends elsewhere, and knows `x₂` there. -/
  back : ∀ h ∈ halts W s w, ∃ q ∈ Ω, Back (fsize q n (W.ask true s)) (fsize q n (W.ask false s)) (q.m ^ n : Nat)
    (fsize q n D) (fsize q n h.1) (fsize q n h.2)
  /-- Only one piece ends at the start. -/
  lone : ∃ q ∈ Ω, Lone₃ (fsize q n (W.ask true s)) (fsize q n (W.ask false s)) (q.m ^ n : Nat) (fsize q n D)
  /-- Both pieces end at the start, and the tree `D'` goes on for the other one. -/
  twin : ∀ D' ∈ onward W s w,
    (∃ q ∈ Ω, Twin₃ (fsize q n (W.ask true s)) (fsize q n (W.ask false s)) (q.m ^ n : Nat) (fsize q n D)
      (fsize q n D')) ∨ X D D'

/-- **The condition on the environment**, with a list of fractions: all runs of `x₂` show one value, and no tree with
fewer ends can go on from the start. `n` is at least the depth of each tree in question. -/
structure Parted (W : World S) (s : S) (w : Bool) (n : Nat) (Ω : List Frac) (X : Pairs) : Prop where
  one : One W s w
  straight : Straight W s
  usable : Usable W s unit
  pos : ∀ q ∈ Ω, q.Pos
  runs : depth (W.ask true s) ≤ n ∧ depth (W.ask false s) ≤ n
  on : ∀ D ∈ onward W s w, depth D ≤ n
  ends : ∀ h ∈ halts W s w, depth h.1 ≤ n ∧ depth h.2 ≤ n
  few : ∀ D ∈ onward W s w, D.size < (W.ask true s).size → Refuted W s w n Ω X D

/-! ## Why it does -/

theorem deep_some (P P' : Pc) : ∃ N, Deep W s w N P ∧ Deep W s w N P' :=
  ⟨depth (run W P s) + depth (skips w P) + (depth (run W P' s) + depth (skips w P')),
    ⟨by omega, by omega⟩, by omega, by omega⟩

/-- An equation between whole numbers as one that has `0` on its right side. -/
theorem first_zero {u u' e K B O d : Nat} (h : u * K + u' * B + e * O = u' * d + u * B + e * K) :
    ((K : Int) - B) * u + ((B : Int) - d) * u' + ((O : Int) - K) * e = 0 := by
  have h := congrArg (Nat.cast (R := Int)) h
  simp only [Int.natCast_add, Int.natCast_mul] at h
  simp only [Int.mul_sub, Int.mul_comm _ (u : Int), Int.mul_comm _ (u' : Int), Int.mul_comm _ (e : Int)]
  omega

/-- **The two pieces pass the nine tests, and one ends at the start: then the other one does not go on with fewer ends
than there are runs of `x₂`.** -/
theorem not_few₃ {n : Nat} {Ω : List Frac} {X : Pairs} (h : Parted W s w n Ω X) (ex : Excluded W s X) (l : Late W s)
    (hR : Loc W s R R' R R') {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) :
    ¬ D.size < (W.ask true s).size := by
  intro few
  obtain ⟨N, hN, hN'⟩ := deep_some (W := W) (s := s) (w := w) R R'
  have o := h.one
  have one₁ : Counts unit := fun _ _ => Nat.le_refl 1
  have b := h.few _ (c.onward o l) (Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _)) few)
  have pl := places l hR c.apart
  have all := fun ω (p : Counts ω) x D₁ (c₁ : Cut W s R R' x D₁) =>
    (cut_same' p o l hR (h.straight.fair ω) h.usable c c₁).trans (wsize_shows (W := W) D).symm
  have skip_ : ∀ {q : Frac}, q.Pos → 1 ≤ skipF q w N R' := fun p => fsum_pos p N (skips_some o l hR h.usable c)
  have first := fun {q : Frac} (p : q.Pos) => first_zero (cut_part (q := q) p.2.2 o l hR h.straight hN hN' h.runs.1
    h.runs.2 c (h.on _ (c.onward o l)))
  have early_ := fun {q : Frac} (p : q.Pos) => early_pos p l c.mem c.start N
  -- where the other piece goes on, and this one ends and knows `x₂`
  have no : ∀ z T, ¬ Stop W s R R' z T := fun z T st => by
    have m := st.halts o l (stop_eq (ω := unit) o hR l one₁ st).2.2.2
    obtain ⟨q, hq, bar⟩ := b.halt _ m
    have p := h.pos q hq
    have e := congrArg (Nat.cast (R := Int)) (stop_part (q := q) p.2.2 p o l hR hN hN' st (h.ends _ m).2 (h.ends _ m).1)
    simp only [Int.natCast_add, Int.natCast_mul] at e
    refine bar_not bar (Int.ofNat_lt.mpr (skip_ p)) (Int.natCast_nonneg _) (Int.ofNat_le.mpr (early_le l q R N))
      (first p) ?_
    simp only [Int.mul_sub, Int.mul_comm _ (skipF q w N _ : Int)]
    omega
  -- where this piece goes on, and the other one ends and knows `x₂`
  have no' : ∀ z T, ¬ Stop W s R' R z T := fun z T st => by
    have m := st.halts o l (stop_eq (ω := unit) o hR.symm l one₁ st).2.2.2
    obtain ⟨q, hq, back⟩ := b.back _ m
    have p := h.pos q hq
    have e := congrArg (Nat.cast (R := Int))
      (stop_part (q := q) p.2.2 p o l hR.symm hN' hN st (h.ends _ m).2 (h.ends _ m).1)
    simp only [Int.natCast_add, Int.natCast_mul] at e
    refine back_not back (Int.ofNat_lt.mpr (Nat.le_trans (early_ p) (early_le l q R N))) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr (early_le l q R N)) (first p) ?_
    simp only [Int.mul_sub, Int.mul_comm _ (skipF q w N _ : Int)]
    omega
  have cuts' : ∀ {x' : Bool × S} {D' : Tr (Bool × S)}, Cut W s R' R x' D' → False := fun {x' D'} c' => by
    have u : 1 ≤ (skips w R).sum id := skips_some o l hR.symm h.usable c'
    have all' := fun ω (p : Counts ω) x D₁ (c₁ : Cut W s R' R x D₁) =>
      (cut_same' p o l hR.symm (h.straight.fair ω) h.usable c' c₁).trans (wsize_shows (W := W) D').symm
    rcases b.twin _ (c'.onward o l) with ⟨q, hq, m, _, r⟩ | e
    · have p := h.pos q hq
      have e₂ := first_zero (cut_part (q := q) p.2.2 o l hR.symm h.straight hN' hN h.runs.1 h.runs.2 c'
        (h.on _ (c'.onward o l)))
      have e₃ := congrArg (Nat.cast (R := Int)) (ways_part (q := q) p.2.2 p o l hR h.straight hN hN' h.runs.1 h.runs.2
        no no' all all' (h.on _ (c.onward o l)) (h.on _ (c'.onward o l)) pl)
      simp only [Int.natCast_add, Int.natCast_mul] at e₃
      refine refutes₃_not r (Int.ofNat_lt.mpr (early_ p)) (Int.ofNat_lt.mpr (early_pos p l c'.mem c'.start N))
        (Int.ofNat_le.mpr (early_le l q R N)) (Int.ofNat_le.mpr (early_le l q R' N)) (first p) ?_ ?_
      · rw [Int.add_comm (_ * _) (_ * _)]; exact e₂
      · simp only [Int.mul_sub, Int.mul_comm _ (skipF q w N _ : Int), Int.mul_comm _ (earlyF W s q N _ : Int)]
        omega
    · exact ex hR no no' c c' e
  -- so only one piece ends at the start
  obtain ⟨q, hq, m, _, r⟩ := b.lone
  have p := h.pos q hq
  have z : earlyF W s q N R' = 0 := carry p.2.2 (n := N) fun T => ⟨_, near_early p.2.2 hN', by
    rw [show early W s (q.whole T) R' = 0 from pl.never fun _ _ c' => cuts' c']; exact .rfl⟩
  have e₃ := congrArg (Nat.cast (R := Int)) (ways_part (q := q) p.2.2 p o l hR h.straight hN hN' h.runs.1 h.runs.2
    no no' all (t' := shows W D) (fun _ _ _ _ c' => (cuts' c').elim) (h.on _ (c.onward o l)) (h.on _ (c.onward o l)) pl)
  rw [z, Nat.zero_mul, Nat.zero_mul] at e₃
  simp only [Int.natCast_add, Int.natCast_mul] at e₃
  refine alone₃_not r (Int.ofNat_lt.mpr (early_ p)) (Int.ofNat_le.mpr (early_le l q R N))
    (Int.natCast_nonneg (skipF q w N R')) (first p) ?_
  simp only [Int.mul_sub, Int.mul_comm _ (skipF q w N _ : Int), Int.mul_comm _ (earlyF W s q N _ : Int)]
  omega

/-- **The ends are enough for any two pieces that pass the tests.** -/
theorem enough_parts {n : Nat} {Ω : List Frac} {X : Pairs} (h : Parted W s w n Ω X) (ex : Excluded W s X)
    (l : Late W s) (hR : Loc W s R R' R R') :
    Enough W s R R' := by
  intro b D c v
  have o := h.one
  by_cases e : v = w
  · subst e
    rw [cnt_start_sum, sum_congr (g := fun _ => 1) fun t ht => cnt_kn (o t ht ▸ kn_of_mem ht),
      sum_congr (t := D) (g := fun _ => 1) fun y hy => cnt_kn (c.knows o l y hy)]
    exact Nat.le_of_not_lt (not_few₃ h ex l hR c)
  · rw [cnt_start_sum, zero_sum fun t ht => cnt_other (kn_of_mem ht) fun h => e (h.symm.trans (o t ht))]
    exact Nat.zero_le _

/-! ## For programs -/

open KicsLean Uses

variable {d : Tm [] Duo} {e e' : Part}

section Decide

variable (W : World S) (s : S) (w : Bool) (n : Nat) (Ω : List Frac) (X : Pairs)
  [DecidableRel X]

instance (D : Tr (Tr (Bool × Bool))) : Decidable (Refuted W s w n Ω X D) :=
  decidable_of_iff ((∀ h ∈ halts W s w, ∃ q ∈ Ω, Bar (fsize q n (W.ask true s)) (fsize q n (W.ask false s))
        (q.m ^ n : Nat) (fsize q n D) (fsize q n h.1) (fsize q n h.2)) ∧
      (∀ h ∈ halts W s w, ∃ q ∈ Ω, Back (fsize q n (W.ask true s)) (fsize q n (W.ask false s)) (q.m ^ n : Nat)
        (fsize q n D) (fsize q n h.1) (fsize q n h.2)) ∧
      (∃ q ∈ Ω, Lone₃ (fsize q n (W.ask true s)) (fsize q n (W.ask false s)) (q.m ^ n : Nat) (fsize q n D)) ∧
      ∀ D' ∈ onward W s w, (∃ q ∈ Ω, Twin₃ (fsize q n (W.ask true s)) (fsize q n (W.ask false s)) (q.m ^ n : Nat)
        (fsize q n D) (fsize q n D')) ∨ X D D')
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

instance [DecidableEq S] [Decidable (One W s w)] : Decidable (Parted W s w n Ω X) :=
  decidable_of_iff (One W s w ∧ Straight W s ∧ Usable W s unit ∧ (∀ q ∈ Ω, q.Pos) ∧
      (depth (W.ask true s) ≤ n ∧ depth (W.ask false s) ≤ n) ∧ (∀ D ∈ onward W s w, depth D ≤ n) ∧
      (∀ h ∈ halts W s w, depth h.1 ≤ n ∧ depth h.2 ≤ n) ∧
      ∀ D ∈ onward W s w, D.size < (W.ask true s).size → Refuted W s w n Ω X D)
    ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩, fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

end Decide

/-- **The condition `Parted`**, for a program: all trees in question show the start, so its depth is enough. -/
def Parted₂ (d : Tm [] Duo) (Ω : List Frac) : Prop :=
  ∃ w, Parted (world₂ d) empty w (depth (look (world₂ d) empty)) Ω SameTree
instance (Ω : List Frac) : Decidable (Parted₂ d Ω) := inferInstanceAs (Decidable (∃ _, _))

/-- **The environments for which nine tests are proved to do**: those of step REP132, and the kind of this step. -/
def Mostly (d : Tm [] Duo) : Prop := Most d ∨ ∃ Ω, Parted₂ d Ω

theorem mostly_enough (l : Late (world₂ d) empty) (k : Mostly d) {R R' : Pc} (hR : Loc (world₂ d) empty R R' R R') :
    Enough (world₂ d) empty R R' :=
  k.elim (most_enough l · hR) fun ⟨_, _, k⟩ => enough_parts k (excluded_same k.one l k.usable) l hR

/-- **In one environment of these kinds nine tests give `y` and `2y`**, wherever the pieces toss. -/
theorem mostly_env (k : Mostly d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  env_of (fun _ _ _ _ all => (leaves_or _ _).elim (fun l => nine_give l all) fun l =>
    nine_ends l all fun hR => ⟨mostly_enough l k hR, mostly_enough l k hR.symm⟩) h

end Cleap.Trace.Obs.FieldsEnv.Nine
