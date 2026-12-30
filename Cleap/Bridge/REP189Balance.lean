import Cleap.Bridge.REP177Crowd
import Cleap.Bridge.REP189Order

/-!
# Cleap.Bridge.REP189Balance: what a balanced tree says about the runs of `x₂` (step REP189)

Brief REP189 of the work packages after #1508 (#1570); doc/DESIGN.md D24, D33, Q22. Step REP177 asks for weights that
make a strict inequality true. It has no answer where both sides are equal for all weights. This module looks at that
case only.

* **`Balanced`**: both sides are equal for each tree that waits and for each pair of weights.
* **`balance_square`**: then `(B - K) * (B - 1) = (B - n) ^ 2` for the three weights of the environment and the tree.
* `Turns b t k`: each run in `t` that waits takes the side `b` of a choice `k` times or more.
* **`Balanced.turns`**: in a balanced tree each waiting run takes both sides twice or more.
* `twin_less`, `twin_same`: where both pieces end at the start, the count is the same inequality.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {κ : Type} [DecidableEq κ] {ω : Wt}

/-! ## Balanced trees -/

/-- What the ends that wait add to the weight if they are opened. -/
def waits {β : Type} (ω : Wt) (t : Tr (Tr β)) : Nat := wsum ω (fun q => wsize ω q - 1) t

theorem wsize_open {β : Type} (pos : Counts ω) (t : Tr (Tr β)) : wsize ω (t.bind id) = wsize ω t + waits ω t := by
  refine (wsum_bind _ _ _).trans (Eq.trans (wsum_congr fun q _ => ?_) (wsum_add _ _ t))
  show wsize ω q = 1 + (wsize ω q - 1)
  have := wsize_pos pos q
  omega

/-- The weight of the ends that show `q`: `wmarks` for any labels. -/
def marked (ω : Wt) (q : Tr κ) (t : Tr (Tr κ)) : Nat := wsum ω (fun u => if u = q then 1 else 0) t

/-- **The two sides of `lone_crowd` are equal**, for each tree that waits and for all weights. `X` has what the runs of
`x₂` leave, and `D` what the ends of the other tree show. Both have the same ends if what waits is opened. -/
structure Balanced (X D : Tr (Tr κ)) : Prop where
  same : ∀ p, wsize (heavy p) (X.bind id) = wsize (heavy p) (D.bind id)
  even : ∀ q : Tr κ, 2 ≤ q.size → ∀ p, marked (heavy p) q X * (wsize (heavy p) D - 1) =
    marked (heavy p) q D * (wsize (heavy p) X - wsize (heavy p) D)

/-- What holds for the ends that show one tree holds for sums over all of them. -/
theorem spread {X D : Tr (Tr κ)} {a c : Nat}
    (h : ∀ q : Tr κ, 2 ≤ q.size → marked ω q X * a = marked ω q D * c) : ∀ (L : List (Tr κ)) (f : Tr κ → Nat),
    (∀ q, f q ≠ 0 → 2 ≤ q.size) → (∀ q, X.Mem q ∨ D.Mem q → f q ≠ 0 → q ∈ L) → wsum ω f X * a = wsum ω f D * c
  | [], f, _, l => by
    have z : ∀ q, X.Mem q ∨ D.Mem q → f q = 0 := fun q hq => Decidable.byContradiction fun n => nomatch l q hq n
    rw [wsum_zero (ω := ω) fun q hq => z q (.inl hq), wsum_zero (ω := ω) fun q hq => z q (.inr hq), Nat.zero_mul,
      Nat.zero_mul]
  | q :: L, f, w, l => by
    have go := spread h L (fun u => if u = q then 0 else f u) (fun u n => w u fun z => n (by
      show (if _ then _ else _) = _
      split
      · rfl
      · exact z)) fun u hu n => by
        by_cases e : u = q
        · exact (n (ite_eq_left e)).elim
        · exact (List.mem_cons.mp (l u hu fun z => n ((ite_eq_right e).trans z))).resolve_left e
    have part : ∀ t : Tr (Tr κ), wsum ω f t = f q * marked ω q t + wsum ω (fun u => if u = q then 0 else f u) t :=
      fun t => by
        unfold marked
        rw [← wsum_mul, ← wsum_add]
        refine wsum_congr fun u _ => ?_
        by_cases e : u = q
        · rw [ite_eq_left e, ite_eq_left e, e, Nat.mul_one]; rfl
        · rw [ite_eq_right e, ite_eq_right e, Nat.mul_zero, Nat.zero_add]
    rw [part X, part D, Nat.add_mul, Nat.add_mul, go, Nat.mul_assoc, Nat.mul_assoc]
    by_cases z : f q = 0
    · rw [z, Nat.zero_mul, Nat.zero_mul]
    · rw [h q (w q z)]

section Square

variable {X D : Tr (Tr κ)} {p : Nat × Nat}

theorem Balanced.sums (h : Balanced X D) (p : Nat × Nat) : waits (heavy p) X * (wsize (heavy p) D - 1) =
    waits (heavy p) D * (wsize (heavy p) X - wsize (heavy p) D) := by
  refine spread (fun q w => h.even q w p) (leafs X ++ leafs D) _ (fun q n => ?_) fun q hq _ => ?_
  · match q with
    | .leaf _ => exact (n rfl).elim
    | .node _ _ _ => exact size_node ..
  · exact List.mem_append.mpr (hq.imp mem_leafs mem_leafs)

/-- **The square**: with `B` for the weight of the whole tree, `B - K` and `B - n` for what waits in `X` and in `D`. -/
theorem balance_square (h : Balanced X D) (p : Nat × Nat) :
    waits (heavy p) X * (wsize (heavy p) (X.bind id) - 1) = waits (heavy p) D * waits (heavy p) D := by
  have e := h.sums p
  have b := h.same p
  have c := wsize_open (heavy_counts p) X
  have d := wsize_open (heavy_counts p) D
  have k := wsize_pos (heavy_counts p) X
  have n := wsize_pos (heavy_counts p) D
  rw [d] at b
  rw [b]
  generalize waits (heavy p) X = v at *
  generalize waits (heavy p) D = u at *
  generalize wsize (heavy p) X = K at *
  generalize wsize (heavy p) D = N at *
  by_cases l : N ≤ K
  · have s : u * u = u * (K - N) + u * v := by rw [← Nat.mul_add]; exact congrArg _ (by omega)
    rw [s, ← e, Nat.mul_comm u v, ← Nat.mul_add]
    exact congrArg _ (by omega)
  · rw [show K - N = 0 by omega, Nat.mul_zero] at e
    rcases Nat.mul_eq_zero.mp e with z | z <;> omega

end Square

/-! ## Weights that tell the sides apart -/

/-- The side `b` weighs `M`, and the other one `x`. -/
def tilt (b : Bool) (x M : Nat) : Nat × Nat := cond b (x - 1, M - 1) (M - 1, x - 1)

/-- The way that never takes the side `b`. -/
def rim {β : Type} (b : Bool) : Tr β → Nat
  | .leaf _ => 0
  | .node _ l r => (cond b (rim b l) (rim b r)) + 1

theorem tilt_node {β : Type} {b : Bool} {x M : Nat} (i : 1 ≤ x) (j : 1 ≤ M) (f : β → Nat) (o : Option Nat) (l r : Tr β) :
    wsum (heavy (tilt b x M)) f (.node o l r) = x * wsum (heavy (tilt b x M)) f (cond b l r) +
      M * wsum (heavy (tilt b x M)) f (cond b r l) := by
  cases b
  · show (M - 1 + 1) * _ + (x - 1 + 1) * _ = _
    rw [Nat.sub_add_cancel i, Nat.sub_add_cancel j]
    exact Nat.add_comm ..
  · show (x - 1 + 1) * _ + (M - 1 + 1) * _ = _
    rw [Nat.sub_add_cancel i, Nat.sub_add_cancel j]
    rfl

/-- Without the side `b` one end is left. -/
theorem size_rim {β : Type} (b : Bool) {x : Nat} (i : 1 ≤ x) : ∀ t : Tr β,
    Starts 0 (x ^ rim b t) fun M => wsize (heavy (tilt b x M)) t
  | .leaf _ => Starts.const 1
  | .node o l r => by
    have a : Starts 0 (x ^ cond b (rim b l) (rim b r)) fun M => wsize (heavy (tilt b x M)) (cond b l r) := by
      cases b
      · exact size_rim false i r
      · exact size_rim true i l
    have c : ∃ c, Starts 0 c fun M => wsize (heavy (tilt b x M)) (cond b r l) := by
      cases b
      · exact ⟨_, size_rim false i l⟩
      · exact ⟨_, size_rim true i r⟩
    obtain ⟨c, hc⟩ := c
    have s := (((Starts.const x).mul a).add (((Starts.power 1).mul hc).up (m := 0) (Nat.succ_pos _)))
    rw [Nat.add_zero, ← Nat.pow_succ'] at s
    exact s.congr fun M j => by
      rw [Nat.pow_one]
      exact tilt_node i j _ o l r

theorem rim_node {β : Type} (b : Bool) {t : Tr β} (h : 2 ≤ t.size) : 1 ≤ rim b t := by
  match t with
  | .leaf _ => exact absurd h (Nat.lt_irrefl 1)
  | .node _ _ _ => exact Nat.succ_pos _

/-- What one end that waits adds. -/
theorem open_rim {β : Type} (b : Bool) {x : Nat} (i : 1 ≤ x) (q : Tr β) :
    Starts 0 (x ^ rim b q - 1) fun M => wsize (heavy (tilt b x M)) q - 1 := by
  obtain ⟨g, h⟩ := size_rim b i q
  refine ⟨g, fun M j => ?_⟩
  show wsize _ q - 1 = _
  have := Nat.pow_pos (n := rim b q) i
  rw [show wsize _ q = _ from h M j, Nat.pow_zero, Nat.one_mul, Nat.one_mul]
  omega

/-! ## Each run that waits turns both ways twice -/

/-- Each end of `t` that waits lies behind `k` or more choices of the side `b`. -/
def Turns {β : Type} (b : Bool) : Tr (Tr β) → Nat → Prop
  | .leaf q, k => 2 ≤ q.size → k = 0
  | .node _ l r, k => cond b (Turns b l k ∧ Turns b r (k - 1)) (Turns b r k ∧ Turns b l (k - 1))

instance decTurns {β : Type} : ∀ (b : Bool) (t : Tr (Tr β)) (k : Nat), Decidable (Turns b t k)
  | _, .leaf _, _ => inferInstanceAs (Decidable (_ → _))
  | true, .node _ l r, k => have := decTurns true l k; have := decTurns true r (k - 1); inferInstanceAs (Decidable (_ ∧ _))
  | false, .node _ l r, k =>
    have := decTurns false r k; have := decTurns false l (k - 1); inferInstanceAs (Decidable (_ ∧ _))

theorem two_pow {k : Nat} (h : 1 ≤ k) : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (n := 2) (Nat.succ_pos 1) h

section Turning

variable {β : Type} {b : Bool} {l r : Tr (Tr β)} {o : Option Nat} {k : Nat}

theorem turns_node : Turns b (.node o l r) k ↔ Turns b (cond b l r) k ∧ Turns b (cond b r l) (k - 1) := by
  cases b <;> exact Iff.rfl

theorem turns_zero (b : Bool) : ∀ t : Tr (Tr β), Turns b t 0
  | .leaf _ => fun _ => rfl
  | .node _ l r => by cases b <;> exact ⟨turns_zero _ _, turns_zero _ _⟩

theorem waits_node {x M : Nat} (i : 1 ≤ x) (j : 1 ≤ M) : waits (heavy (tilt b x M)) (.node o l r) =
    x * waits (heavy (tilt b x M)) (cond b l r) + M * waits (heavy (tilt b x M)) (cond b r l) := tilt_node i j _ o l r

/-- If nothing is left without the weight `M`, each end that waits has a choice of the side `b`. -/
theorem waits_none (b : Bool) : ∀ t : Tr (Tr β), ∃ c, Starts 0 c (fun M => waits (heavy (tilt b 2 M)) t) ∧
    (c = 0 → Turns b t 1)
  | .leaf q => ⟨_, open_rim b (Nat.le_succ 1) q, fun z w => by
      change 2 ^ rim b q - 1 = 0 at z
      have := two_pow (rim_node b w)
      omega⟩
  | .node o l r => by
    have go : ∀ t, t = l ∨ t = r → ∃ c, Starts 0 c (fun M => waits (heavy (tilt b 2 M)) t) ∧ (c = 0 → Turns b t 1) :=
      fun t e => by rcases e with rfl | rfl <;> exact waits_none b _
    obtain ⟨a, ha, ta⟩ := go (cond b l r) (by cases b <;> simp)
    obtain ⟨c, hc, _⟩ := go (cond b r l) (by cases b <;> simp)
    refine ⟨_, (((Starts.const 2).mul ha).add (((Starts.power 1).mul hc).up (m := 0) (Nat.succ_pos _))).congr
      fun M j => ?_, fun z => turns_node.mpr ⟨ta (by omega), turns_zero _ _⟩⟩
    rw [Nat.pow_one]
    exact waits_node (Nat.le_succ 1) j

/-- If nothing is left with the weight `M` once, each end that waits has two of them. -/
theorem waits_once (b : Bool) : ∀ t : Tr (Tr β), Turns b t 1 →
    ∃ c, Starts 1 c (fun M => waits (heavy (tilt b 2 M)) t) ∧ (c = 0 → Turns b t 2)
  | .leaf q, h => ⟨0, Starts.zero.congr fun M _ => by
      have n : q.size ≤ 1 := Nat.le_of_not_lt fun w => absurd (h w) (Nat.succ_ne_zero 0)
      obtain ⟨y, rfl⟩ := leaf_of_size n
      rfl, fun _ w => absurd (h w) (Nat.succ_ne_zero 0)⟩
  | .node o l r, h => by
    have ⟨h, _⟩ := turns_node.mp h
    have go : ∀ t, t = l ∨ t = r → Turns b t 1 →
        ∃ c, Starts 1 c (fun M => waits (heavy (tilt b 2 M)) t) ∧ (c = 0 → Turns b t 2) :=
      fun t e => by rcases e with rfl | rfl <;> exact waits_once b _
    obtain ⟨a, ha, ta⟩ := go (cond b l r) (by cases b <;> simp) h
    obtain ⟨c, hc, tc⟩ := waits_none b (cond b r l)
    have s := (Starts.const 2).mul ha
    rw [Nat.zero_add] at s
    refine ⟨_, (s.add ((Starts.power 1).mul hc)).congr fun M j => ?_, fun z => turns_node.mpr
      ⟨ta (by omega), tc (by omega)⟩⟩
    rw [Nat.pow_one]
    exact waits_node (Nat.le_succ 1) j

end Turning

/-- Three powers of two: only one square is possible. -/
theorem one_square {i j k v u : Nat} (h : 1 ≤ i) (a : 2 ^ i + v = 2 ^ k) (c : 2 ^ j + u = 2 ^ k)
    (e : v * (2 ^ k - 1) = u * u) : v = 0 := by
  refine Decidable.byContradiction fun z => ?_
  have two := two_pow h
  have one := Nat.pow_pos (a := 2) (n := j) (Nat.succ_pos 1)
  have nu : u ≠ 0 := fun y => by
    rw [y] at e
    rcases Nat.mul_eq_zero.mp e with e | e <;> omega
  have p := two_double (two_lt (m := i) (n := k) (by omega))
  have q := two_double (two_lt (m := j) (n := k) (by omega))
  have pq := Nat.lt_or_ge (2 ^ j) (2 ^ i)
  have pq := pq.imp_left fun l => two_double (two_lt l)
  generalize 2 ^ i = P at *
  generalize 2 ^ j = N at *
  generalize 2 ^ k = Q at *
  rcases pq with pq | pq
  · obtain ⟨d, rfl⟩ : ∃ d, P = N + d := ⟨P - N, by omega⟩
    rw [show u = v + d by omega, show Q - 1 = v + (N + d - 1) by omega, Nat.mul_add, Nat.add_mul, Nat.mul_add,
      Nat.mul_add, Nat.mul_comm d v] at e
    have := Nat.mul_le_mul_left v (show N + d - 1 + 1 ≤ d + d by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, N = P + d := ⟨N - P, by omega⟩
    rw [show v = u + d by omega, show Q - 1 = u + (P + d - 1) by omega, Nat.mul_add, Nat.add_mul, Nat.add_mul] at e
    have := Nat.mul_le_mul_left u (show 1 ≤ P + d - 1 by omega)
    omega

/-- **In a balanced tree each run of `x₂` that waits takes both sides of its choices twice or more.** -/
theorem Balanced.turns {X D : Tr (Tr κ)} (h : Balanced X D) (two : 2 ≤ X.size) (b : Bool) : Turns b X 2 := by
  obtain ⟨v, hv, tv⟩ := waits_none b X
  obtain ⟨u, hu, _⟩ := waits_none b D
  have i : 1 ≤ 2 := Nat.le_succ 1
  have whole : ∀ t : Tr (Tr κ), ∀ {v}, Starts 0 v (fun M => waits (heavy (tilt b 2 M)) t) →
      2 ^ rim b t + v = 2 ^ rim b (t.bind id) := fun t v hv =>
    (((size_rim b i t).add hv).congr fun M _ => wsize_open (heavy_counts _) t).uniq (size_rim b i _)
  have same : 2 ^ rim b (X.bind id) = 2 ^ rim b (D.bind id) :=
    (size_rim b i _).uniq ((size_rim b i (D.bind id)).congr fun M _ => h.same _)
  have sq : ∀ {m c : Nat}, Starts m c (fun M => waits (heavy (tilt b 2 M)) X) →
      Starts m (c * (2 ^ rim b (X.bind id) - 1))
        fun M => waits (heavy (tilt b 2 M)) D * waits (heavy (tilt b 2 M)) D := fun s =>
    (s.mul (open_rim b i (X.bind id))).congr fun M _ => (balance_square h _).symm
  have r := rim_node b two
  have eX := whole X hv
  have eD := whole D hu
  have z := one_square r eX (eD.trans same.symm) ((sq hv).uniq (hu.mul hu))
  subst z
  have z : u = 0 := by
    have := (sq hv).uniq (hu.mul hu)
    rw [Nat.zero_mul] at this
    rcases Nat.mul_eq_zero.mp this.symm with z | z <;> exact z
  subst z
  obtain ⟨c, hc, tc⟩ := waits_once b X (tv rfl)
  obtain ⟨g, hg⟩ := hu
  have hD : Starts 1 0 fun M => waits (heavy (tilt b 2 M)) D * waits (heavy (tilt b 2 M)) D :=
    ⟨fun M => g M * g M, fun M j => by
      show waits _ D * waits _ D = _
      rw [show waits _ D = _ from hg M j, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.pow_one, Nat.zero_add,
        Nat.mul_assoc, Nat.mul_left_comm (g M)]⟩
  have z := (sq hc).uniq hD
  refine tc ((Nat.mul_eq_zero.mp z).resolve_right ?_)
  have := two_pow r
  omega

/-! ## Both pieces end at the start -/

/-- **The condition of `twin_crowd` is that of `lone_crowd`**, though the two counts are different. -/
theorem twin_less {K n c k : Nat} (i : 1 ≤ n) (le : n ≤ K) :
    k * (K - 1) < (c + k) * (K - n) ↔ k * (n - 1) < c * (K - n) := by
  rw [show K - 1 = (n - 1) + (K - n) by omega, Nat.mul_add, Nat.add_mul]
  exact Nat.add_lt_add_iff_right

/-- So both have two equal sides in the same cases. -/
theorem twin_same {K n c k : Nat} (i : 1 ≤ n) (le : n ≤ K) :
    k * (K - 1) = (c + k) * (K - n) ↔ k * (n - 1) = c * (K - n) := by
  rw [show K - 1 = (n - 1) + (K - n) by omega, Nat.mul_add, Nat.add_mul]
  exact Nat.add_right_cancel_iff

end Cleap.Trace.Obs.FieldsEnv.Nine
