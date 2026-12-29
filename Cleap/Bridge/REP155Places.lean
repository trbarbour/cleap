import Cleap.Bridge.REP154Parts

/-!
# Cleap.Bridge.REP155Places: two different trees with equally many ends (step REP155)

Brief REP155 of the work packages after #1314 (#1379); doc/DESIGN.md D24, D33, Q22. Two pieces pass the nine tests, and
each of them ends at the start where the other one goes on. The two trees that go on weigh the same, whatever the
weights are. So the counts of the whole pieces allow this case. This module compares the trees place by place.

Both trees show the start together. So where they differ, one of them ends in some place and the other one goes on. The
two pieces have the same runs once both fields are known. Hence below this place their trees can only differ because a
piece ends at the start there. That needs more such ends than the counts allow.

* `beyond`: how far one tree goes on where another one ends.
* `Places.count`: the weights of parts of the two trees, and of the ends at the start in them.
* `beyond_leaf`: below a place where one tree ends and the other one goes on. **`beyond_le`**: for whole trees.
* `Uneven`, `uneven_not`: the condition on four numbers. `Differ`: the one on two trees. **`excluded_differ`**.
* **`Placed₂`**: the condition on an environment, with fractions for all else. **`Placed`**, `placed_env`: the kinds of
  environments for which nine tests are proved to do.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P : Pc} {w : Bool} {ω : Wt}

/-! ## Trees that differ in places -/

/-- **How far the second tree goes on where the first one ends**: the weight of what it adds there. -/
def beyond (ω : Wt) {β γ : Type} : Tr β → Tr γ → Nat
  | .leaf _, u => wsize ω u - 1
  | .node p l r, .node _ l' r' => ω p false * beyond ω l l' + ω p true * beyond ω r r'
  | .node _ _ _, .leaf _ => 0

/-- The weight of the runs, and of the ends at the start, of parts of the trees of two pieces. All trees that go on
weigh `d`. -/
theorem Places.count (l : Late W s) {d : Nat} (no : ∀ x D, ¬ Stop W s R R' x D) (no' : ∀ x D, ¬ Stop W s R' R x D)
    (h : ∀ x D, Cut W s R R' x D → wsize ω D = d) (h' : ∀ x D, Cut W s R' R x D → wsize ω D = d) :
    ∀ {G G' : Tr (Bool × S)}, Places W s R R' G G' →
      wsize ω G' + d * wsum ω (opens W) G' + wsum ω (opens W) G =
        wsize ω G + d * wsum ω (opens W) G + wsum ω (opens W) G'
  | .leaf x, .leaf x', c => by
    rw [show wsum ω (opens W) (Tr.leaf x) = 0 from opens_kn c.2.1,
      show wsum ω (opens W) (Tr.leaf x') = 0 from opens_kn c.2.2]
    rfl
  | .node p _ _, .node _ _ _, ⟨e, c₁, c₂⟩ => by
    subst e
    have a := congrArg (ω p false * ·) (c₁.count l no no' h h')
    have b := congrArg (ω p true * ·) (c₂.count l no no' h h')
    simp only [wsize, wsum, Nat.mul_add, Nat.mul_left_comm (ω p false), Nat.mul_left_comm (ω p true)] at a b ⊢
    omega
  | .leaf x, .node p u u', c => by
    rcases c with c | c
    · exact (no _ _ c).elim
    · rw [show wsum ω (opens W) (Tr.leaf x) = 1 from opens_not (c.start ▸ l.wait),
        wsum_zero (f := opens W) fun y hy => opens_kn (c.past y hy).1, h _ _ c]
      show d + _ * 0 + 1 = 1 + d * 1 + 0
      omega
  | .node p u u', .leaf x, c => by
    rcases c with c | c
    · exact (no' _ _ c).elim
    · rw [show wsum ω (opens W) (Tr.leaf x) = 1 from opens_not (c.start ▸ l.wait),
        wsum_zero (f := opens W) fun y hy => opens_kn (c.past y hy).1, h' _ _ c]
      show 1 + d * 1 + 0 = d + _ * 0 + 1
      omega

/-- What ends show together fixes the weight of each value of `x₁`. -/
theorem look_sum {t : S} (k : Kn W true w t) {D : Tr (Bool × S)} (kD : ∀ y, D.Mem y → Kn W true w y.2)
    (e : look W t = D.bind fun y => look W y.2) (F : Bool → Nat) :
    wsum ω (fun z => F z.1) (W.ask false t) = wsum ω (fun y => wsum ω (fun z => F z.1) (W.ask false y.2)) D := by
  have one : ∀ {t : S}, Kn W true w t →
      wsum ω (fun q : Bool × Bool => F q.1) (look W t) = wsum ω (fun z => F z.1) (W.ask false t) := fun k =>
    (wsum_bind _ _ _).trans (wsum_congr fun z hz => (wsum_map _ _ _).trans (k.keep hz).wsum)
  rw [← one k, e, wsum_bind]
  exact wsum_congr fun y hy => one (kD y hy)

/-- **Where one tree ends and the other one goes on**: both pieces have the same runs once both fields are known. So
the weights of the parts differ by their own runs without `x₁`. -/
theorem beyond_leaf (hR : Loc W s R R' R R') {y : Bool × S} (hy : (W.ask true s).Mem y) (k : Kn W true w y.2)
    {D : Tr (Bool × S)} (kD : ∀ y, D.Mem y → Kn W true w y.2) (e : look W y.2 = D.bind fun y => look W y.2) :
    wsize ω (D.bind fun y => res (run W R y.2)) + wskip ω w R * wsize ω (W.ask false y.2) + wskip ω w R' =
      wsize ω (run W R' y.2) + wskip ω w R' * wsize ω (W.ask false y.2) + wskip ω w R * wsize ω D := by
  have a := wsize_run (ω := ω) k R'
  have q := look_sum (ω := ω) k kD e fun _ => 1
  have f := look_sum (ω := ω) k kD e fun v => wfull ω (vals false v w) R
  have b : wsize ω (D.bind fun y => res (run W R y.2)) + wskip ω w R * wsize ω (W.ask false y.2) =
      wskip ω w R * wsize ω D + wsum ω (fun z => wfull ω (vals false z.1 w) R) (W.ask false y.2) := by
    unfold wsize at q ⊢
    rw [q, f, wsum_bind, ← wsum_mul, ← wsum_mul, ← wsum_add, ← wsum_add]
    refine wsum_congr fun y hy => ?_
    rw [Nat.mul_one]
    exact (congrArg (· + _) (wsize_map _ _)).trans (wsize_run (kD y hy) R)
  have t : wtotal W y.2 ω y.1 R = _ := wtotal_same (ω := ω) hR hy
  rw [(kn_of_mem hy).unique k] at t
  unfold wtotal at t
  omega

/-- **The first piece ends at the start as often as the trees differ in places.** `D` goes on for the second piece and
`D'` for the first one, and `G`, `G'` are the trees of the two pieces behind them. -/
theorem beyond_le (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') {d : Nat} (i : 1 ≤ d)
    (no : ∀ x D, ¬ Stop W s R R' x D) (no' : ∀ x D, ¬ Stop W s R' R x D)
    (h : ∀ x D, Cut W s R R' x D → wsize ω D = d) (h' : ∀ x D, Cut W s R' R x D → wsize ω D = d)
    (same : wskip ω w R' = wskip ω w R) : ∀ {D D' G G' : Tr (Bool × S)},
      (∀ y, D.Mem y → Past W s y.2 ∧ Kn W true w y.2) → (∀ y, D'.Mem y → Kn W true w y.2) →
      (D.bind fun y => look W y.2) = (D'.bind fun y => look W y.2) →
      (res G = D.bind fun y => res (run W R' y.2)) → (res G' = D'.bind fun y => res (run W R y.2)) →
      Places W s R R' G G' → wskip ω w R * beyond ω D D' ≤ (d - 1) * wsum ω (opens W) G
  | .leaf _, .leaf _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | .node _ _ _, .leaf _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | .leaf y, .node p u u', G, G', k, k', e, g, g', pl => by
    obtain ⟨past, ky⟩ := k y rfl
    have mem : ∃ t, (W.ask true s).Mem t ∧ t.2 = y.2 := past.2.resolve_left fun ⟨v, kv⟩ => by
      have e : look W y.2 = _ := e
      rw [look_known kv ky] at e
      exact nomatch e
    obtain ⟨t, ht, et⟩ := mem
    have a := beyond_leaf (ω := ω) hR ht (et ▸ ky) k' (et ▸ e)
    rw [et, ← g', same] at a
    have b := pl.count (ω := ω) l no no' h h'
    have c : wsize ω G = wsize ω (run W R' y.2) := wsize_res g
    rw [show wsize ω (res G') = wsize ω G' from wsize_map _ _, ← c] at a
    show _ * (wsize ω (Tr.node p u u') - 1) ≤ _
    generalize wsize ω (Tr.node p u u') = δ at a
    generalize wskip ω w R = S at a
    generalize wsum ω (opens W) G = E at b
    generalize wsum ω (opens W) G' = E' at b
    obtain ⟨d, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
    rw [Nat.mul_sub, Nat.mul_one, Nat.add_sub_cancel]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul] at b
    omega
  | .node p u v, .node p' u' v', G, G', k, k', e, g, g', pl => by
    match G, G' with
    | .leaf _, _ => exact nomatch g
    | .node _ _ _, .leaf _ => exact nomatch g'
    | .node q a b, .node q' a' b' =>
      injection e with _ e₁ e₂
      injection g with z g₁ g₂
      injection g' with _ g₁' g₂'
      obtain ⟨_, pl₁, pl₂⟩ := pl
      subst z
      have x := Nat.mul_le_mul_left (ω q false) (beyond_le o l hR i no no' h h' same (fun y hy => k y (.inl hy))
        (fun y hy => k' y (.inl hy)) e₁ g₁ g₁' pl₁)
      have x' := Nat.mul_le_mul_left (ω q true) (beyond_le o l hR i no no' h h' same (fun y hy => k y (.inr hy))
        (fun y hy => k' y (.inr hy)) e₂ g₂ g₂' pl₂)
      show _ * (ω q false * _ + ω q true * _) ≤ _ * (ω q false * _ + ω q true * _)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm _ (ω q false), Nat.mul_left_comm _ (ω q true),
        Nat.mul_left_comm _ (ω q false), Nat.mul_left_comm _ (ω q true)]
      exact Nat.add_le_add x x'

/-! ## The counts -/

/-- **Two trees that both weigh `d` can't go on for the two pieces**, where the runs of `x₂` weigh `K`, the start shows
the weight `B`, and one tree goes on by `b` where the other one ends. The first part says that the equations force the
two pieces to have equally many own runs without `x₁`. -/
def Uneven (K B d b : Int) : Prop :=
  ¬ (2 * B - d - K) * (K - d) = (K - 1) * (B - K) ∧ (d - 1) * (K - d) < b * (K - 1)
instance (K B d b : Int) : Decidable (Uneven K B d b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The equations force the own runs without `x₁` to be equally many, `u' = u`, and fix the ends at the start. -/
theorem runs_same {K B d u u' e e' : Int} (h : ¬ (2 * B - d - K) * (K - d) = (K - 1) * (B - K))
    (h₁ : (B - d) * u' = (B - K) * u + (K - 1) * e) (h₂ : (B - d) * u = (B - K) * u' + (K - 1) * e')
    (h₃ : (B - K) * (u' - u) = (K - d) * (e - e')) : u' = u := by
  have a : (2 * B - d - K) * (u' - u) = (K - 1) * (e - e') := by
    rw [show 2 * B - d - K = (B - d) + (B - K) by omega, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    omega
  have b : ((2 * B - d - K) * (K - d) - (K - 1) * (B - K)) * (u' - u) = 0 := by
    rw [Int.sub_mul, Int.mul_assoc (K - 1), h₃, Int.mul_right_comm, a, Int.mul_right_comm, Int.mul_assoc]
    exact Int.sub_self _
  rcases Int.mul_eq_zero.mp b with c | c <;> omega

theorem uneven_not {K B d b u u' e e' : Nat} (h : Uneven K B d b) (i : 1 ≤ u) (j : 1 ≤ d) (k : 1 ≤ K)
    (h₁ : u * K + u' * B + e = u' * d + u * B + K * e) (h₂ : u' * K + u * B + e' = u * d + u' * B + K * e')
    (h₃ : u' * K + u * B + K * e + d * e' = u * K + u' * B + d * e + K * e')
    (le : u' = u → u * b ≤ (d - 1) * e) : False := by
  have g₁ := congrArg (Nat.cast (R := Int)) h₁
  have g₂ := congrArg (Nat.cast (R := Int)) h₂
  have g₃ := congrArg (Nat.cast (R := Int)) h₃
  simp only [Int.natCast_add, Int.natCast_mul] at g₁ g₂ g₃
  have same : (u' : Int) = u := by
    refine runs_same (e := e) (e' := e') h.1 ?_ ?_ ?_
    all_goals
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_comm _ (u : Int), Int.mul_comm _ (u' : Int)]
      omega
  have same : u' = u := Int.ofNat_inj.mp same
  have le := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (le same)) (Int.sub_nonneg_of_le (Int.ofNat_le.mpr k))
  have one : (u : Int) * (K - d) = (K - 1) * e := by
    subst same
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul]
    omega
  have lt := Int.mul_lt_mul_of_pos_left h.2 (Int.ofNat_lt.mpr i)
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub j] at le
  rw [Int.mul_left_comm, one] at lt
  rw [Int.mul_left_comm ((K : Int) - (1 : Nat))] at le
  have x : (u : Int) * (b * (K - 1)) = u * ((K - 1) * b) := by rw [Int.mul_comm (b : Int)]
  rw [x, Int.mul_left_comm ((d : Int) - 1)] at lt
  rw [Int.mul_left_comm _ ((d : Int) - (1 : Nat))] at le
  have y : ((K : Int) - 1) * ((d - 1) * e) = (d - 1) * ((K - 1) * e) := Int.mul_left_comm ..
  rw [y] at lt
  exact absurd (Int.lt_of_lt_of_le lt le) (Int.lt_irrefl _)

/-! ## The condition on two trees -/

theorem beyond_map {β γ β' γ' : Type} (f : β → β') (g : γ → γ') : ∀ (t : Tr β) (u : Tr γ),
    beyond ω (t.map f) (u.map g) = beyond ω t u
  | .leaf _, u => congrArg (· - 1) (wsize_map g u)
  | .node p l r, .node _ l' r' => both₂ (ω p false * · + ω p true * ·) (beyond_map f g l l') (beyond_map f g r r')
  | .node _ _ _, .leaf _ => rfl

/-- **Two trees that weigh the same and differ in enough places**, whichever goes on where the other one ends. -/
def Differ (W : World S) (s : S) (ω : Wt) : Pairs := fun D D' => wsize ω D = wsize ω D' ∧
  (Uneven (wsize ω (W.ask true s)) (wboth W s ω) (wsize ω D) (beyond ω D D') ∨
    Uneven (wsize ω (W.ask true s)) (wboth W s ω) (wsize ω D) (beyond ω D' D))
instance : DecidableRel (Differ W s ω) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Two such trees can't go on for the two pieces.** -/
theorem excluded_differ (o : One W s w) (l : Late W s) (pos : Counts ω) (f : Fair W s ω) (u : Usable W s unit) :
    Excluded W s (Differ W s ω) := by
  have go : ∀ {R R' : Pc} {x x' : Bool × S} {D D' : Tr (Bool × S)}, Loc W s R R' R R' →
      (∀ x D, ¬ Stop W s R R' x D) → (∀ x D, ¬ Stop W s R' R x D) → Cut W s R R' x D → Cut W s R' R x' D' →
      wsize ω D = wsize ω D' →
      ¬ Uneven (wsize ω (W.ask true s)) (wboth W s ω) (wsize ω D) (beyond ω D D') := by
    intro R R' x x' D D' hR no no' c c' e h
    have pl := places l hR c.apart
    have all := fun x D₁ (c₁ : Cut W s R R' x D₁) => cut_same' pos o l hR f u c c₁
    have all' := fun x D₁ (c₁ : Cut W s R' R x D₁) => (cut_same' pos o l hR.symm f u c' c₁).trans e.symm
    have e₁ := cut_eq o l hR f c
    have e₂ := cut_eq o l hR.symm f c'
    rw [← e] at e₂
    have a := ways_le o l hR f (pl.ways pos l no all all')
    have a' := ways_le o l hR.symm f (pl.symm.ways pos l no' all' all)
    have some : 1 ≤ wskip ω w R := by
      rw [wskip_skips]; exact Nat.le_trans (skips_some o l hR.symm u c') (sum_le_wsum pos _)
    refine uneven_not (e := early W s ω R) (e' := early W s ω R') h some (wsize_pos pos _) (wsize_pos pos _) e₁ e₂
      (by omega) fun same => ?_
    exact beyond_le o l hR (wsize_pos pos _) no no' all all' same (fun y hy => ⟨c.past y hy, c.knows o l y hy⟩)
      (c'.knows o l) ((look_same c.rests).symm.trans ((c.start.trans c'.start.symm) ▸ look_same c'.rests))
      c.below c'.below pl
  intro R R' x x' D D' hR no no' c c' ⟨e, h⟩
  unfold shows at e h
  rw [wsize_map, wsize_map] at e
  rw [wsize_map, beyond_map, beyond_map] at h
  exact h.elim (go hR no no' c c' e) (e ▸ go hR.symm no' no c' c e.symm)

/-! ## For programs -/

open KicsLean Uses

variable {d : Tm [] Duo} {e e' : Part}

/-- **The condition on an environment**: that of step REP154, and two trees may also differ in places, where each end
counts once. -/
def Placed₂ (d : Tm [] Duo) (Ω : List Frac) : Prop :=
  ∃ w, Parted (world₂ d) empty w (depth (look (world₂ d) empty)) Ω
    fun D D' => SameTree D D' ∨ Differ (world₂ d) empty unit D D'
instance (Ω : List Frac) : Decidable (Placed₂ d Ω) := inferInstanceAs (Decidable (∃ _, _))

/-- **The environments for which nine tests are proved to do**: those of step REP154, and the kind of this step. -/
def Placed (d : Tm [] Duo) : Prop := Mostly d ∨ ∃ Ω, Placed₂ d Ω

theorem placed_enough (l : Late (world₂ d) empty) (k : Placed d) {R R' : Pc} (hR : Loc (world₂ d) empty R R' R R') :
    Enough (world₂ d) empty R R' :=
  k.elim (mostly_enough l · hR) fun ⟨_, _, k⟩ => enough_parts k (fun hR no no' c c' h =>
    h.elim (excluded_same k.one l k.usable hR no no' c c')
      (excluded_differ k.one l (fun _ _ => Nat.le_refl 1) k.usable.1 k.usable hR no no' c c')) l hR

/-- **In one environment of these kinds nine tests give `y` and `2y`**, wherever the pieces toss. -/
theorem placed_env (k : Placed d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  env_of (fun _ _ _ _ all => (leaves_or _ _).elim (fun l => nine_give l all) fun l =>
    nine_ends l all fun hR => ⟨placed_enough l k hR, placed_enough l k hR.symm⟩) h

end Cleap.Trace.Obs.FieldsEnv.Nine
