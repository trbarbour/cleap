import Cleap.Bridge.REP113Kinds

/-!
# Cleap.Bridge.REP113Three: nine tests where `x₂` has at most three runs (step REP113)

Brief REP113 of the work packages after #1033 (#1147); doc/DESIGN.md D24, D33, Q22. Here all runs of `x₂` show one
value, and a tree of ends can have fewer ends than `x₂` has runs (`Narrow`). The proof counts over the whole trees of
the two pieces.

* `size_same`: the runs of a piece after ends that look like the start. Only the number of these ends matters.
* `more`: at the places where one piece ends, the other one has fewer ends than `x₂` has runs.
* `at_start`: a piece can leave `ν` ways to read `x₁` only once for each own run without `x₁`, if `ν` is rare.
* **`Rare`**, **`enough_rare`**: if narrow trees have many ends with a rare `ν`, there is none for two pieces that
  pass the tests.
* **`enough_three`**: that is so if `x₂` has at most three runs. If it shows two values, `wide_twice` does it.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P : Pc} {w : Bool}

/-- All runs of `x₂` show the value `w`. -/
def One (W : World S) (s : S) (w : Bool) : Prop := ∀ t, (W.ask true s).Mem t → t.1 = w

/-- An end that knows `x₂` knows this value. -/
theorem One.val (o : One W s w) (l : Late W s) {v : Bool} {y : Bool × S} (hy : (run W P s).Mem y)
    (k : Kn W true v y.2) : v = w := by
  induction P with
  | done b => cases hy; exact (l.wait ⟨v, k⟩).elim
  | toss _ _ _ hA hB => exact hy.elim hA hB
  | ask f A B _ _ =>
    obtain ⟨t, ht, hz⟩ := mem_ask.mp hy
    cases f
    · obtain ⟨v', k'⟩ := l.settle t ht
      obtain ⟨t', ht', u', hu', _, a⟩ := other_order ht (Kn.mem k')
      exact (k.unique (k'.run hz)).trans ((a.unique ((kn_of_mem ht').keep hu')).trans (o t' ht'))
    · exact (k.unique ((kn_of_mem ht).run hz)).trans (o t ht)

/-! ## The number of runs -/

theorem sum_const {β : Type} (k : Nat) (D : Tr β) : (D.sum fun _ => k) = k * D.size :=
  (sum_congr fun _ _ => (Nat.one_mul k).symm).trans ((sum_mul (fun _ => 1) k D).trans (Nat.mul_comm ..))

/-- The number of ways to read both fields. -/
def both (W : World S) (s : S) : Nat := pairs W (fun _ _ => 1) s

/-- The runs of a piece that knows both fields, for all ways to read them. -/
def total (W : World S) (s : S) (R : Pc) : Nat := pairs W (fun v w => full (vals false v w) R) s

theorem both_sum : both W s = (W.ask true s).sum fun t => (W.ask false t.2).size :=
  (pairs_swap _ s).symm.trans (sum_congr fun _ ht => pairs_kn (kn_of_mem ht))

theorem total_same (hR : Loc W s R R' R R') : total W s R = total W s R' := by
  unfold total
  rw [← pairs_swap, ← pairs_swap]
  refine sum_congr fun t ht => ?_
  rw [pairs_kn (kn_of_mem ht), pairs_kn (kn_of_mem ht)]
  exact sum_congr fun z hz => full_same hR (o := false) ht hz

/-- **The runs after ends that look like the start**: only the number of these ends counts. -/
theorem size_same (o : One W s w) (R : Pc) {D : Tr (Bool × S)} (k : ∀ y, D.Mem y → Kn W true w y.2)
    (c : ∀ g, (D.sum fun y => pairs W g y.2) = pairs W g s) :
    (D.sum fun y => (run W R y.2).size) + skip false w R * both W s = skip false w R * D.size + total W s R := by
  have a := size_ends R fun y hy => ⟨w, k y hy⟩
  have last_ : (D.sum fun y => last W R y.2) = skip false w R * D.size :=
    (sum_congr (g := fun _ => skip false w R) fun y hy => (k y hy).sum).trans (sum_const _ _)
  rw [c, c, last_] at a
  have e : pairs W (fun _ w => skip false w R) s = skip false w R * both W s := by
    unfold both
    rw [← pairs_swap, ← pairs_swap (fun _ _ => 1), Nat.mul_comm, ← sum_mul]
    refine sum_congr fun t ht => ?_
    rw [pairs_kn (kn_of_mem ht), pairs_kn (kn_of_mem ht), sum_const, o t ht, Nat.mul_comm]
    rfl
  rw [e] at a
  exact a

theorem ways_same (o : One W s w) (R : Pc) :
    ways W s R + skip false w R * both W s = skip false w R * (W.ask true s).size + total W s R := by
  rw [← ways_swap]
  exact size_same o R (fun t ht => o t ht ▸ kn_of_mem ht) fun g => pairs_swap g s

theorem Cut.knows (o : One W s w) (l : Late W s) {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) :
    ∀ y, D.Mem y → Kn W true w y.2 := fun y hy => by
  obtain ⟨v, k⟩ := (c.past y hy).1
  exact o.val l (c.mem' y hy) k ▸ k

theorem Cut.size (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') {x : Bool × S} {D : Tr (Bool × S)}
    (c : Cut W s R R' x D) :
    (run W R s).size + skip false w R' * both W s = skip false w R' * D.size + total W s R := by
  have a := size_same o R' (c.knows o l) fun g => by rw [← pairs_same c.rests g, c.start]
  have e := congrArg Tr.size c.reruns
  rw [size_rerun, c.start, show (D.bind (rerun W R')).size = _ from sum_bind _ _ _] at e
  rw [total_same hR, ← a, e]
  exact congrArg (· + _) (sum_congr fun _ _ => size_rerun)

/-! ## Ends at the start, and ends that leave a number of ways -/

/-- `1` for an end that doesn't know `x₂`. -/
def opens (W : World S) (y : Bool × S) : Nat := if Knows W true y.2 then 0 else 1
/-- `1` for an end that knows `x₂` and leaves `ν` ways to read `x₁`. -/
def leaves (W : World S) (ν : Nat) (y : Bool × S) : Nat :=
  if Knows W true y.2 ∧ (W.ask false y.2).size = ν then 1 else 0

theorem opens_kn {y : Bool × S} (h : Knows W true y.2) : opens W y = 0 := ite_eq_left h
theorem opens_not {y : Bool × S} (h : ¬ Knows W true y.2) : opens W y = 1 := ite_eq_right h

theorem ways_opens (l : Late W s) (R : Pc) :
    ways W s R + (run W R s).sum (opens W) = (run W R s).size + (W.ask true s).size * (run W R s).sum (opens W) := by
  unfold ways Tr.size
  rw [← sum_add, Nat.mul_comm, ← sum_mul, ← sum_add]
  refine sum_congr fun y hy => ?_
  by_cases k : Knows W true y.2
  · rw [opens_kn k, Nat.zero_mul]
    exact congrArg (· + 0) k.size
  · rw [opens_not k, l.start hy k, Nat.one_mul, Nat.add_comm]

/-- **From a state that knows `x₂`**, a piece leaves `ν` ways at most once for each own run without `x₁`. -/
theorem at_known {ν : Nat} (big : 2 ≤ ν) {v b : Bool} {t : S} (k : Kn W true v t) :
    (run W P t).sum (leaves W ν) ≤ skip false v P * leaves W ν (b, t) := by
  induction P with
  | done b' => rw [show skip false v (.done b') = 1 from rfl, Nat.one_mul]; exact Nat.le_refl _
  | toss p A B hA hB =>
    rw [show skip false v (.toss p A B) = _ + _ from rfl, Nat.add_mul]
    exact Nat.add_le_add hA hB
  | ask f A B hA hB =>
    cases f
    · rw [zero_sum (f := leaves W ν) fun y hy => ite_eq_right fun h => ?_]
      · exact Nat.zero_le _
      · have := (asks false A B t y hy).size
        omega
    · rw [sum_ask, k.sum]
      have e : skip false v (.ask true A B) = cond v (skip false v B) (skip false v A) := rfl
      rw [e]
      cases v
      · exact hA
      · exact hB

/-- **From the start**: at most as often as a run of `x₂` does, and not where the piece ends at the start. -/
theorem at_start (o : One W s w) (l : Late W s) {ν : Nat} (big : 2 ≤ ν) :
    (run W P s).sum (leaves W ν) + (W.ask true s).sum (leaves W ν) * (run W P s).sum (opens W) ≤
      (W.ask true s).sum (leaves W ν) * skip false w P := by
  induction P with
  | done b =>
    have a : (run W (.done b) s).sum (leaves W ν) = 0 := ite_eq_right fun h => l.wait h.1
    have b : (run W (.done b) s).sum (opens W) = 1 := opens_not l.wait
    rw [a, b, Nat.zero_add]
    exact Nat.le_refl _
  | toss p A B hA hB =>
    show (_ + _) + _ * (_ + _) ≤ _ * (_ + _)
    rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm]
    exact Nat.add_le_add hA hB
  | ask f A B _ _ =>
    cases f
    · have none : ∀ y, (run W (.ask false A B) s).Mem y → leaves W ν y = 0 := fun y hy => ite_eq_right fun h => by
        have := (asks false A B s y hy).size
        omega
      have known : ∀ y, (run W (.ask false A B) s).Mem y → opens W y = 0 := fun y hy => by
        obtain ⟨t, ht, hy⟩ := mem_ask.mp hy
        exact opens_kn ((l.settle t ht).run hy)
      rw [zero_sum none, zero_sum known, Nat.mul_zero]
      exact Nat.zero_le _
    · rw [zero_sum (f := opens W) fun y hy => opens_kn (asks true A B s y hy), Nat.mul_zero, Nat.add_zero, sum_ask,
        ← sum_mul]
      refine sum_le fun t ht => ?_
      have k := kn_of_mem ht
      have e : skip false w (.ask true A B) = cond w (skip false w B) (skip false w A) := rfl
      rw [e, Nat.mul_comm]
      rw [o t ht] at k ⊢
      cases w
      · exact at_known big k
      · exact at_known big k

/-! ## Comparing the two trees -/

/-- Two ends at the start, one of each piece, would give the pieces the same tree. -/
theorem no_common (l : Late W s) {x x' : Bool × S} (hx : (run W R s).Mem x) (hx' : (run W R' s).Mem x')
    (ap : ¬ res (run W R s) = res (run W R' s)) (e : Like₂ W x x') (r : rerun W R x = rerun W R' x') :
    Knows W true x.2 := by
  by_cases k : Knows W true x.2
  · exact k
  have k' : ¬ Knows W true x'.2 := fun h => k (knows_of_size (Nat.le_of_eq ((size_res e.2).trans h.size)))
  have := (rerun_res r).2
  rw [l.start hx k, l.start hx' k'] at this
  exact (ap this).elim

/-- **The ends with `ν`** of the second piece, against the ends at the start of the first one. -/
theorem Cmp.count (l : Late W s) (ap : ¬ res (run W R s) = res (run W R' s)) {ν M j : Nat}
    (h : ∀ x D, Cut W s R R' x D → M ≤ j * D.sum (leaves W ν)) : ∀ {D D' : Tr (Bool × S)}, Cmp W s R R' D D' →
    (∀ x, D.Mem x → (run W R s).Mem x) → (∀ x, D'.Mem x → (run W R' s).Mem x) →
    M * D.sum (opens W) ≤ j * D'.sum (leaves W ν)
  | .leaf x, .leaf x', c, k, k' => by
    rw [show (Tr.leaf x).sum (opens W) = 0 from opens_kn (no_common l (k x rfl) (k' x' rfl) ap c.1 c.2)]
    exact Nat.zero_le _
  | .node _ _ _, .node _ _ _, ⟨_, c₁, c₂⟩, k, k' => by
    show _ * (_ + _) ≤ _ * (_ + _)
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (c₁.count l ap h (fun x hx => k x (.inl hx)) fun x hx => k' x (.inl hx))
      (c₂.count l ap h (fun x hx => k x (.inr hx)) fun x hx => k' x (.inr hx))
  | .leaf x, .node _ _ _, c, _, _ => by
    rcases c with ⟨w, _, k, _⟩ | c
    · rw [show (Tr.leaf x).sum (opens W) = 0 from opens_kn ⟨w, k⟩]
      exact Nat.zero_le _
    · rw [show (Tr.leaf x).sum (opens W) = 1 from opens_not (c.start ▸ l.wait), Nat.mul_one]
      exact h _ _ c
  | .node _ _ _, .leaf _, c, _, _ => by
    rw [zero_sum fun y hy => opens_kn (c.elim (fun ⟨w, _, _, k⟩ => ⟨w, k y hy⟩) fun c => (c.past y hy).1)]
    exact Nat.zero_le _

/-- **More ways after `x₂`**: the first piece has them if its ends at the start meet fewer ends than `x₂` has runs. -/
theorem Cmp.more (o : One W s w) (l : Late W s) (ap : ¬ res (run W R s) = res (run W R' s))
    (i : skip false w R' ≤ skip false w R) (h : ∀ x D, Cut W s R R' x D → D.size < (W.ask true s).size)
    (h' : ∀ x D, Cut W s R' R x D → (W.ask true s).size ≤ D.size) : ∀ {D D' : Tr (Bool × S)}, Cmp W s R R' D D' →
    (∀ x, D.Mem x → (run W R s).Mem x) → (∀ x, D'.Mem x → (run W R' s).Mem x) →
    (D'.sum fun y => (W.ask true y.2).size) + D.sum (opens W) ≤ D.sum fun y => (W.ask true y.2).size
  | .leaf x, .leaf x', c, k, k' => by
    rw [show (Tr.leaf x).sum (opens W) = 0 from opens_kn (no_common l (k x rfl) (k' x' rfl) ap c.1 c.2)]
    exact Nat.le_of_eq (size_res c.1.2).symm
  | .node _ _ _, .node _ _ _, ⟨_, c₁, c₂⟩, k, k' => by
    show (_ + _) + (_ + _) ≤ _ + _
    rw [Nat.add_add_add_comm]
    exact Nat.add_le_add (c₁.more o l ap i h h' (fun x hx => k x (.inl hx)) fun x hx => k' x (.inl hx))
      (c₂.more o l ap i h h' (fun x hx => k x (.inr hx)) fun x hx => k' x (.inr hx))
  | .leaf x, .node _ _ _, c, k, _ => by
    rcases c with ⟨v, j, kx, _⟩ | c
    · have j : skip false v R < skip false v R' := j
      rw [o.val l (k x rfl) kx] at j
      exact absurd i (Nat.not_le.mpr j)
    · rw [show (Tr.leaf x).sum (opens W) = 1 from opens_not (c.start ▸ l.wait),
        sum_congr (g := fun _ => 1) fun y hy => (c.past y hy).1.size]
      have := h _ _ c
      show Tr.size _ + 1 ≤ (W.ask true x.2).size
      rw [c.start]
      exact this
  | .node p a b, .leaf x, c, _, _ => by
    have k : ∀ y, (Tr.node p a b).Mem y → Knows W true y.2 := fun y hy =>
      c.elim (fun ⟨w, _, _, k⟩ => ⟨w, k y hy⟩) fun c => (c.past y hy).1
    rw [zero_sum fun y hy => opens_kn (k y hy),
      sum_congr (t := .node p a b) (g := fun _ => 1) fun y hy => (k y hy).size]
    show (W.ask true x.2).size + 0 ≤ Tr.size _
    rcases c with ⟨v, _, kx, _⟩ | c
    · rw [Knows.size ⟨v, kx⟩]; exact size_pos _
    · rw [c.start]; exact h' _ _ c

/-! ## A number of ways that is rare -/

/-- Ends that look like the start, fewer than the runs of `x₂`. -/
structure Narrow (W : World S) (s : S) (b : Bool) (D : Tr (Bool × S)) : Prop where
  past : ∀ y, D.Mem y → Past W s y.2
  two : 2 ≤ D.size
  rests : rest W (b, s) = D.bind (rest W)
  few : D.size < (W.ask true s).size

/-- **If there are narrow ends, then there is a number `ν` that they leave often and the runs of `x₂` rarely.** -/
def Rare (W : World S) (s : S) : Prop := ∀ b D, Narrow W s b D → ∃ ν, 2 ≤ ν ∧ 1 ≤ (W.ask true s).sum (leaves W ν) ∧
  ∀ b D, Narrow W s b D → (W.ask true s).sum (leaves W ν) * ((W.ask true s).size - 1) ≤
    ((W.ask true s).size - D.size) * D.sum (leaves W ν)

theorem Cut.narrow {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) (few : D.size < (W.ask true s).size) :
    Narrow W s x.1 D :=
  ⟨c.past, c.two, by have := c.rests; rw [show x = (x.1, s) from Prod.ext rfl c.start] at this; exact this, few⟩

/-- The counts put together. `d + j` is the number of runs of `x₂`, `d` that of the ends, `K` and `K'` are the ends of
the two pieces at the start, and `a`, `a'` their own runs without `x₁`. -/
theorem counts {S₀ a a' d j q K K' M N G w₀ : Nat} (one : 1 ≤ M) (two : 1 ≤ d + j)
    (h₁ : S₀ + a' * (d + j + q) = a' * d + G) (h₂ : w₀ + a * (d + j + q) = a * (d + j) + G)
    (h₃ : w₀ + K = S₀ + (d + j) * K) (h₄ : M * (d + j - 1) * K ≤ j * N) (h₅ : N + M * K' ≤ M * a') :
    a' * q + j * K' ≤ a * q := by
  obtain ⟨m, e⟩ : ∃ m, d + j = m + 1 := ⟨d + j - 1, by omega⟩
  have b : M * (m * K + j * K') ≤ M * (j * a') := by
    have := Nat.mul_le_mul_left j h₅
    rw [Nat.mul_add] at this ⊢
    rw [e, Nat.add_sub_cancel, Nat.mul_assoc] at h₄
    rw [Nat.mul_left_comm M j K', Nat.mul_left_comm M j a']
    omega
  have b := Nat.le_of_mul_le_mul_left b one
  rw [Nat.mul_add, Nat.mul_add] at h₁
  rw [Nat.mul_add] at h₂
  rw [e, Nat.succ_mul] at h₃
  rw [Nat.mul_comm j a'] at b
  omega

theorem both_ge {ν : Nat} (big : 2 ≤ ν) :
    (W.ask true s).sum (leaves W ν) + (W.ask true s).size ≤ both W s := by
  rw [both_sum]
  unfold Tr.size
  rw [← sum_add]
  refine sum_le fun t _ => ?_
  show leaves W ν t + 1 ≤ _
  unfold leaves
  have p : 1 ≤ (W.ask false t.2).size := size_pos _
  show _ ≤ (W.ask false t.2).size
  split
  · rename_i h; rw [h.2]; exact big
  · exact p

theorem opens_pos {x : Bool × S} (hn : ¬ Knows W true s) (hx : (run W R s).Mem x) (e : x.2 = s) :
    1 ≤ (run W R s).sum (opens W) :=
  Nat.le_trans (Nat.le_of_eq (opens_not (e ▸ hn)).symm) (mem_le hx)

/-- **Where one piece ends at the start, and the other one has too few ends**, the other one has at most as many own
runs without `x₁`. If they have equally many, the other one never ends at the start. -/
theorem half (o : One W s w) (l : Late W s) (r : Rare W s) (hR : Loc W s R R' R R') {x : Bool × S}
    {D : Tr (Bool × S)} (c : Cut W s R R' x D) (few : D.size < (W.ask true s).size) :
    skip false w R' ≤ skip false w R ∧
      (skip false w R' = skip false w R → (run W R' s).sum (opens W) = 0) ∧
      ∀ x D, Cut W s R R' x D → D.size < (W.ask true s).size := by
  obtain ⟨ν, big, one, r⟩ := r _ _ (c.narrow few)
  have n := both_ge (W := W) (s := s) big
  have K := opens_pos l.wait c.mem c.start
  have w₁ := ways_same o R
  have w₂ := ways_opens l R
  have e := c.size o l hR
  -- all such places have equally many ends
  have pos : 1 ≤ skip false w R' := by
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [z, Nat.zero_mul, Nat.zero_mul] at e
    have a : skip false w R * (W.ask true s).size ≤ skip false w R * both W s := Nat.mul_le_mul_left _ (by omega)
    have b : 2 * (run W R s).sum (opens W) ≤ (W.ask true s).size * (run W R s).sum (opens W) :=
      Nat.mul_le_mul_right _ (two_of_not l.wait)
    omega
  have same : ∀ x D', Cut W s R R' x D' → D'.size = D.size := fun x D' c' => by
    have e' := c'.size o l hR
    exact Nat.eq_of_mul_eq_mul_left pos (by omega)
  have small : ∀ x D, Cut W s R R' x D → D.size < (W.ask true s).size := fun x D' c' => same x D' c' ▸ few
  have h₄ := (cmp l hR hR id).count l c.apart (ν := ν)
    (M := (W.ask true s).sum (leaves W ν) * ((W.ask true s).size - 1)) (j := (W.ask true s).size - D.size)
    (fun x D' c' => same x D' c' ▸ r _ _ (c'.narrow (small x D' c'))) (fun _ => id) fun _ => id
  have h₅ := at_start (P := R') o l big
  obtain ⟨j, hj⟩ : ∃ j, (W.ask true s).size = D.size + j := ⟨(W.ask true s).size - D.size, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, both W s = D.size + j + q := ⟨both W s - (W.ask true s).size, by omega⟩
  rw [hj, Nat.add_sub_cancel_left] at h₄
  rw [hq] at e
  rw [hq, hj] at w₁
  rw [hj] at w₂
  have t := counts one (by omega) e w₁ w₂ h₄ h₅
  have q1 : 1 ≤ q := by omega
  have j1 : 1 ≤ j := by omega
  have i : skip false w R' ≤ skip false w R := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right ..) t) q1
  refine ⟨i, fun e => ?_, small⟩
  rw [e] at t
  have : j * (run W R' s).sum (opens W) = 0 := by omega
  exact (Nat.mul_eq_zero.mp this).elim (fun h => by omega) id

/-- **The ends are enough if narrow ones leave a rare number of ways.** -/
theorem enough_rare (o : One W s w) (l : Late W s) (r : Rare W s) (hR : Loc W s R R' R R') : Enough W s R R' := by
  intro b D c v
  have kD := c.knows o l
  by_cases e : v = w
  · subst e
    rw [cnt_start_sum, sum_congr (g := fun _ => 1) fun t ht => cnt_kn (o t ht ▸ kn_of_mem ht),
      sum_congr (t := D) (g := fun _ => 1) fun y hy => cnt_kn (kD y hy)]
    refine Nat.le_of_not_lt fun few => ?_
    have few : D.size < (W.ask true s).size := few
    obtain ⟨i, z, small⟩ := half o l r hR c few
    have wide : ∀ x D', Cut W s R' R x D' → (W.ask true s).size ≤ D'.size := fun x D' c' =>
      Nat.le_of_not_lt fun few' => by
        have a := z (Nat.le_antisymm i (half o l r hR.symm c' few').1)
        have b := opens_pos l.wait c'.mem c'.start
        omega
    have m := (cmp l hR hR id).more o l c.apart i small wide (fun _ => id) fun _ => id
    have K := opens_pos l.wait c.mem c.start
    have w₁ := ways_same o R
    have w₂ := ways_same o R'
    rw [← total_same hR] at w₂
    change ways W s R' + _ ≤ ways W s R at m
    have n : (W.ask true s).size ≤ both W s := by
      rw [both_sum]; exact sum_le fun t _ => size_pos _
    obtain ⟨q, hq⟩ : ∃ q, both W s = (W.ask true s).size + q := ⟨_, (Nat.add_sub_cancel' n).symm⟩
    rw [hq, Nat.mul_add] at w₁ w₂
    have := Nat.mul_le_mul_right q i
    omega
  · rw [cnt_start_sum, zero_sum fun t ht => cnt_other (kn_of_mem ht) fun h => e (h.symm.trans (o t ht))]
    exact Nat.zero_le _

/-! ## At most three runs -/

/-- Runs of `x₂` that leave `ν` ways, weighted with `ν`; the others count `1` at least. -/
theorem weigh (ν : Nat) : (W.ask true s).sum (leaves W ν) * ν + (W.ask true s).size ≤
    both W s + (W.ask true s).sum (leaves W ν) := by
  rw [both_sum, ← sum_mul]
  unfold Tr.size
  rw [← sum_add, ← sum_add]
  refine sum_le fun t _ => ?_
  have p : 1 ≤ (W.ask false t.2).size := size_pos _
  show _ ≤ (W.ask false t.2).size + _
  unfold leaves
  split
  · rename_i h; rw [h.2, Nat.one_mul]; exact Nat.le_refl _
  · rw [Nat.zero_mul]; omega

theorem weigh₂ {ν μ : Nat} (n : ν ≠ μ) : (W.ask true s).sum (leaves W ν) * ν + (W.ask true s).sum (leaves W μ) * μ +
    (W.ask true s).size ≤ both W s + ((W.ask true s).sum (leaves W ν) + (W.ask true s).sum (leaves W μ)) := by
  rw [both_sum, ← sum_mul, ← sum_mul]
  unfold Tr.size
  rw [← sum_add, ← sum_add, ← sum_add, ← sum_add]
  refine sum_le fun t _ => ?_
  have p : 1 ≤ (W.ask false t.2).size := size_pos _
  show _ ≤ (W.ask false t.2).size + _
  unfold leaves
  by_cases h : Knows W true t.2 ∧ (W.ask false t.2).size = ν
  · rw [ite_eq_left h, ite_eq_right fun h' => n (h.2.symm.trans h'.2), h.2, Nat.one_mul, Nat.zero_mul]
    exact Nat.le_refl _
  · rw [ite_eq_right h, Nat.zero_mul]
    split
    · rename_i h; rw [h.2, Nat.one_mul]; omega
    · rw [Nat.zero_mul]; omega

theorem mul_ge {c ν : Nat} (hc : 1 ≤ c) (hν : 1 ≤ ν) : ν + c ≤ c * ν + 1 := by
  obtain ⟨c, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  have := Nat.mul_le_mul_left c hν
  rw [Nat.succ_mul]
  omega

/-- **With three runs of `x₂`**, narrow ends are two, and leave one half of all ways each. Only one run does so. -/
theorem narrow_three (m : (W.ask true s).size = 3) {b : Bool} {D : Tr (Bool × S)} (n : Narrow W s b D) :
    ∃ ν, both W s = 2 * ν ∧ 2 ≤ ν ∧ (W.ask true s).sum (leaves W ν) = 1 ∧ D.size = 2 ∧ D.sum (leaves W ν) = 2 := by
  have two := n.two
  have few := n.few
  have all : both W s = D.sum fun y => (W.ask false y.2).size :=
    (pairs_same n.rests fun _ _ => 1).trans (sum_congr fun y hy => by
      obtain ⟨v, k⟩ := (n.past y hy).1; exact pairs_kn k)
  have ge : 3 ≤ both W s := by
    rw [both_sum, ← m]; exact sum_le fun t _ => size_pos _
  match D, n.past, two, few, all with
  | .leaf _, _, two, _, _ => exact absurd two (Nat.lt_irrefl 1)
  | .node p l r, past, two, few, all =>
    have a := l.size_pos
    have b := r.size_pos
    have e : (Tr.node p l r).size = l.size + r.size := rfl
    obtain ⟨y, rfl⟩ := leaf_of_size (t := l) (by omega)
    obtain ⟨z, rfl⟩ := leaf_of_size (t := r) (by omega)
    change both W s = (W.ask false y.2).size + (W.ask false z.2).size at all
    have look : ∀ {y : Bool × S}, Past W s y.2 → (W.ask false y.2).size = 1 ∨
        1 ≤ (W.ask true s).sum (leaves W (W.ask false y.2).size) := fun {y} h => by
      rcases h.2 with k | ⟨t, ht, e⟩
      · exact .inl k.size
      · refine .inr (Nat.le_trans (Nat.le_of_eq ?_) (mem_le ht))
        unfold leaves
        rw [e]
        exact (ite_eq_left ⟨h.1, rfl⟩).symm
    have hy := look (past y (.inl rfl))
    have hz := look (past z (.inr rfl))
    have ky := (past y (.inl rfl)).1
    have kz := (past z (.inr rfl)).1
    have py : 1 ≤ (W.ask false y.2).size := size_pos _
    have pz : 1 ≤ (W.ask false z.2).size := size_pos _
    have wy := weigh (W := W) (s := s) (W.ask false y.2).size
    have wz := weigh (W := W) (s := s) (W.ask false z.2).size
    have alone : ∀ {ν}, 1 ≤ (W.ask true s).sum (leaves W ν) → 1 ≤ ν → ν + 2 ≤ both W s := fun {ν} h p => by
      have := mul_ge h p
      have := weigh (W := W) (s := s) ν
      omega
    have hy : 1 ≤ (W.ask true s).sum (leaves W (W.ask false y.2).size) := hy.elim (fun e => by
      have : False := hz.elim (fun _ => by omega) fun h => by have := alone h pz; omega
      exact this.elim) id
    have hz : 1 ≤ (W.ask true s).sum (leaves W (W.ask false z.2).size) := hz.elim (fun e => by
      have := alone hy py
      omega) id
    by_cases same : (W.ask false y.2).size = (W.ask false z.2).size
    · refine ⟨(W.ask false y.2).size, by omega, by omega, ?_, rfl, ?_⟩
      · refine Nat.le_antisymm (Nat.le_of_not_lt fun more => ?_) hy
        obtain ⟨c, hc⟩ : ∃ c, (W.ask true s).sum (leaves W (W.ask false y.2).size) = c + 1 :=
          ⟨(W.ask true s).sum (leaves W (W.ask false y.2).size) - 1, by omega⟩
        have := mul_ge (c := c) (by omega) py
        rw [hc, Nat.succ_mul] at wy
        omega
      · show leaves W _ y + leaves W _ z = 2
        rw [show leaves W (W.ask false y.2).size y = 1 from ite_eq_left ⟨ky, rfl⟩,
          show leaves W (W.ask false y.2).size z = 1 from ite_eq_left ⟨kz, same.symm⟩]
    · have := weigh₂ (W := W) (s := s) same
      have := mul_ge hy py
      have := mul_ge hz pz
      have : False := by omega
      exact this.elim

theorem rare_three (m : (W.ask true s).size = 3) : Rare W s := by
  intro b D n
  obtain ⟨ν, h, big, one, _⟩ := narrow_three m n
  refine ⟨ν, big, Nat.le_of_eq one.symm, fun b D n => ?_⟩
  obtain ⟨ν', h', _, _, d, e⟩ := narrow_three m n
  obtain rfl : ν = ν' := by omega
  rw [one, m, d, e]
  exact Nat.le_refl _

/-- **The ends are enough if `x₂` has at most three runs.** -/
theorem enough_three (l : Late W s) (m : (W.ask true s).size ≤ 3) (hR : Loc W s R R' R R') : Enough W s R R' := by
  rcases Nat.lt_or_ge (W.ask true s).size 3 with i | i
  · exact (wide_once (by omega)).enough
  have m := Nat.le_antisymm m i
  rcases all_or (fun t => t.1 = false) (W.ask true s) with o | ⟨t, ht, n⟩
  · exact enough_rare o l (rare_three m) hR
  rcases all_or (fun t => t.1 = true) (W.ask true s) with o | ⟨t', ht', n'⟩
  · exact enough_rare o l (rare_three m) hR
  refine (wide_twice fun w => ?_).enough
  have two := cnt_two (W := W) (D := W.ask true s) (fun y hy => ⟨_, kn_of_mem hy⟩) w
  have seen_ : ∀ t v, (W.ask true s).Mem t → t.1 = v → 1 ≤ (W.ask true s).sum (cnt W v) := fun t v ht e => by
    subst e
    exact Nat.le_trans (Nat.le_of_eq (cnt_kn (kn_of_mem ht)).symm) (mem_le ht)
  have some_ : ∀ v, 1 ≤ (W.ask true s).sum (cnt W v) := fun v => by
    cases v
    · exact seen_ t' _ ht' (Bool.eq_false_of_ne_true n')
    · exact seen_ t _ ht (Bool.eq_true_of_ne_false n)
  have := some_ (!w)
  omega

end Cleap.Trace.Obs.FieldsEnv.Nine
