import Cleap.Bridge.REP122Tiles

/-!
# Cleap.Bridge.REP122Weigh: the counts of step REP113 with weights (step REP122)

Brief REP122 of the work packages after #1147 (#1203); doc/DESIGN.md D24, D33, Q22. All runs of `x₂` show one value.
Step REP113 counts the ends of the two pieces, and stops where two runs of `x₂` leave equally many ways to read `x₁`:
a count can't tell behind which of them an end lies. The tests give equal trees and not only equal numbers. So each
choice can have a weight for either side, and each count becomes a weighted one.

* `Wt`, `wsum`, `wsize`: weights for the two sides of a choice, and the sum over the ends with their products.
* `wskip`, `wfull`: own runs of a piece without `x₁`, and its runs if both fields are known.
* `Fair`: with these weights `x₁` may as well be read after `x₂`.
* **`wways_same`, `ends_same`, `Cut.wsize`**: the weighted equations.
* `hits`: ends that show a given tree. `at_start_w`, `Cmp.wcount`, `Cmp.wmore`: their weighted counts.
* `par_less`: where a piece ends that knows `x₂` and the other one goes on, it has fewer own runs without `x₁`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' P : Pc} {w : Bool}

/-! ## Sums with weights -/

/-- A weight for each side of a choice. It may depend on the place. -/
abbrev Wt := Option Nat → Bool → Nat

section Sums

variable {ω : Wt} {β γ : Type} {f g : β → Nat}

/-- The sum over the leaves, each with the product of the weights on its way. -/
def wsum (ω : Wt) (f : β → Nat) : Tr β → Nat
  | .leaf y => f y
  | .node p l r => ω p false * wsum ω f l + ω p true * wsum ω f r

/-- The sum of the weights of all leaves. -/
def wsize (ω : Wt) (t : Tr β) : Nat := wsum ω (fun _ => 1) t

theorem wsum_congr : ∀ {t : Tr β}, (∀ x, t.Mem x → f x = g x) → wsum ω f t = wsum ω g t
  | .leaf _, h => h _ rfl
  | .node _ _ _, h => by
    unfold wsum
    rw [wsum_congr fun x hx => h x (.inl hx), wsum_congr fun x hx => h x (.inr hx)]

theorem wsum_le : ∀ {t : Tr β}, (∀ x, t.Mem x → f x ≤ g x) → wsum ω f t ≤ wsum ω g t
  | .leaf _, h => h _ rfl
  | .node _ _ _, h => Nat.add_le_add (Nat.mul_le_mul_left _ (wsum_le fun x hx => h x (.inl hx)))
      (Nat.mul_le_mul_left _ (wsum_le fun x hx => h x (.inr hx)))

theorem wsum_bind (f : γ → Nat) (k : β → Tr γ) : ∀ t : Tr β, wsum ω f (t.bind k) = wsum ω (fun y => wsum ω f (k y)) t
  | .leaf _ => rfl
  | .node _ l r => by
    show _ * wsum ω f (l.bind k) + _ * wsum ω f (r.bind k) = _
    rw [wsum_bind f k l, wsum_bind f k r]; rfl

theorem wsum_map (f : γ → Nat) (k : β → γ) (t : Tr β) : wsum ω f (t.map k) = wsum ω (fun y => f (k y)) t :=
  wsum_bind _ _ _

theorem wsize_map (k : β → γ) (t : Tr β) : wsize ω (t.map k) = wsize ω t := wsum_map ..

theorem wsum_add (f g : β → Nat) : ∀ t : Tr β, wsum ω (fun x => f x + g x) t = wsum ω f t + wsum ω g t
  | .leaf _ => rfl
  | .node _ l r => by
    unfold wsum
    rw [wsum_add f g l, wsum_add f g r, Nat.mul_add, Nat.mul_add]
    exact Nat.add_add_add_comm ..

theorem wsum_mul (k : Nat) (f : β → Nat) : ∀ t : Tr β, wsum ω (fun x => k * f x) t = k * wsum ω f t
  | .leaf _ => rfl
  | .node _ l r => by
    unfold wsum
    rw [wsum_mul k f l, wsum_mul k f r, Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm (ω _ true)]

theorem wsum_const (k : Nat) (t : Tr β) : wsum ω (fun _ => k) t = k * wsize ω t :=
  (wsum_congr fun _ _ => (Nat.mul_one k).symm).trans (wsum_mul k (fun _ => 1) t)

theorem wsum_zero {t : Tr β} (h : ∀ x, t.Mem x → f x = 0) : wsum ω f t = 0 :=
  (wsum_congr (g := fun _ => 0) h).trans ((wsum_const 0 t).trans (Nat.zero_mul _))

theorem wsize_res {t u : Tr (Bool × S)} (h : res t = res u) : wsize ω t = wsize ω u :=
  (wsize_map _ _).symm.trans ((congrArg (wsize ω) h).trans (wsize_map _ _))

/-- Two weighted equations put together at a choice. -/
theorem mix_eq {a b x y z u x' y' z' u' : Nat} (h : x + y = z + u) (h' : x' + y' = z' + u') :
    (a * x + b * x') + (a * y + b * y') = (a * z + b * z') + (a * u + b * u') := by
  have e := congrArg (a * ·) h
  have e' := congrArg (b * ·) h'
  simp only [Nat.mul_add] at e e'
  omega

/-- Each side of each choice counts. -/
def Counts (ω : Wt) : Prop := ∀ p b, 1 ≤ ω p b

theorem sum_le_wsum (pos : Counts ω) : ∀ t : Tr β, t.sum f ≤ wsum ω f t
  | .leaf _ => Nat.le_refl _
  | .node p _ _ => Nat.add_le_add
      (Nat.le_trans (sum_le_wsum pos _) (Nat.le_mul_of_pos_left _ (pos p false)))
      (Nat.le_trans (sum_le_wsum pos _) (Nat.le_mul_of_pos_left _ (pos p true)))

theorem wsize_pos (pos : Counts ω) (t : Tr β) : 1 ≤ wsize ω t := Nat.le_trans t.size_pos (sum_le_wsum pos t)

end Sums

/-! ## The runs of a piece -/

variable {ω : Wt}

/-- The own runs of a piece without `x₁` where `x₂` is `v`, with weights: `skip false v` with weights. -/
def wskip (ω : Wt) (v : Bool) : Pc → Nat
  | .done _ => 1
  | .toss p P Q => ω p false * wskip ω v P + ω p true * wskip ω v Q
  | .ask false _ _ => 0
  | .ask true P Q => cond v (wskip ω v Q) (wskip ω v P)

/-- The runs of a piece that knows both fields, with weights. -/
def wfull (ω : Wt) (ρ : Bool → Bool) : Pc → Nat
  | .done _ => 1
  | .toss p P Q => ω p false * wfull ω ρ P + ω p true * wfull ω ρ Q
  | .ask m P Q => cond (ρ m) (wfull ω ρ Q) (wfull ω ρ P)

theorem skip_le (pos : Counts ω) (v : Bool) : ∀ P : Pc, skip false v P ≤ wskip ω v P
  | .done _ => Nat.le_refl _
  | .toss p P Q => Nat.add_le_add
      (Nat.le_trans (skip_le pos v P) (Nat.le_mul_of_pos_left _ (pos p false)))
      (Nat.le_trans (skip_le pos v Q) (Nat.le_mul_of_pos_left _ (pos p true)))
  | .ask false _ _ => Nat.le_refl _
  | .ask true P Q => by
    show cond v (skip false v Q) (skip false v P) ≤ _
    cases v
    · exact skip_le pos _ P
    · exact skip_le pos _ Q

theorem Kn.wsum {l v : Bool} {f : Bool × S → Nat} (h : Kn W l v s) : wsum ω f (W.ask l s) = f (v, s) := by
  rw [show W.ask l s = _ from h]; rfl

theorem Knows.wsize {l : Bool} (h : Knows W l s) : wsize ω (W.ask l s) = 1 := by obtain ⟨v, h⟩ := h; exact h.wsum

theorem wsum_ask {l : Bool} {P Q : Pc} {f : Bool × S → Nat} : wsum ω f (run W (.ask l P Q) s) =
    wsum ω (fun y => wsum ω f (run W (cond y.1 Q P) y.2)) (W.ask l s) := by
  refine (wsum_bind _ _ _).trans (wsum_congr fun ⟨b, y⟩ _ => ?_)
  cases b <;> rfl

theorem wsize_full {ρ : Bool → Bool} (h : ∀ m, Kn W m (ρ m) s) : ∀ P, wsize ω (run W P s) = wfull ω ρ P
  | .done _ => rfl
  | .toss _ P Q => by
    show _ * wsize ω (run W P s) + _ * wsize ω (run W Q s) = _
    rw [wsize_full h P, wsize_full h Q]; rfl
  | .ask m P Q => by
    show wsum ω _ _ = _
    rw [wsum_ask, (h m).wsum]
    show wsize ω (run W (cond (ρ m) Q P) s) = cond (ρ m) _ _
    cases ρ m
    · exact wsize_full h P
    · exact wsize_full h Q

/-- `size_run` with weights: **the runs from a state that knows `x₂`**. -/
theorem wsize_run {v : Bool} (h : Kn W true v s) : ∀ P, wsize ω (run W P s) + wskip ω v P * wsize ω (W.ask false s) =
    wskip ω v P + wsum ω (fun z => wfull ω (vals false z.1 v) P) (W.ask false s)
  | .done _ => congrArg (1 + ·) (Nat.one_mul _)
  | .toss p P Q => by
    have e : wsum ω (fun z => wfull ω (vals false z.1 v) (.toss p P Q)) (W.ask false s) = ω p false *
        wsum ω (fun z => wfull ω (vals false z.1 v) P) (W.ask false s) + ω p true *
          wsum ω (fun z => wfull ω (vals false z.1 v) Q) (W.ask false s) := by
      rw [← wsum_mul, ← wsum_mul, ← wsum_add]; rfl
    rw [e]
    show (ω p false * wsize ω (run W P s) + ω p true * wsize ω (run W Q s)) + (_ + _) * _ = (_ + _) + _
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    exact mix_eq (wsize_run h P) (wsize_run h Q)
  | .ask false P Q => by
    show _ + 0 * _ = 0 + _
    rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    refine Eq.trans wsum_ask (wsum_congr fun z hz => ?_)
    refine (wsize_full (vals_kn (l := false) (h.keep hz) (kn_of_mem hz)) _).trans ?_
    show _ = cond z.1 _ _
    cases z.1 <;> rfl
  | .ask true P Q => by
    have r : wsize ω (run W (.ask true P Q) s) = wsize ω (run W (cond v Q P) s) := by
      show wsum ω _ _ = _
      rw [wsum_ask, h.wsum]; rfl
    rw [r]
    cases v
    · exact wsize_run h P
    · exact wsize_run h Q

/-! ## The equations of the whole pieces -/

/-- After `x₁` the value of `x₂` is `w`. -/
theorem One.settled (o : One W s w) (l : Late W s) {z : Bool × S} (hz : (W.ask false s).Mem z) : Kn W true w z.2 := by
  obtain ⟨v, k⟩ := l.settle z hz
  have : (run W (.ask false (.done false) (.done true)) s).Mem z := mem_ask.mpr ⟨z, hz, by
    obtain ⟨b, t⟩ := z; cases b <;> rfl⟩
  exact o.val l this k ▸ k

/-- **With these weights `x₁` may as well be read after `x₂`**: each value of it weighs the same. -/
def Fair (W : World S) (s : S) (ω : Wt) : Prop := ∀ v : Bool,
  wsum ω (fun t => wsum ω (fun z => cond (z.1 == v) 1 0) (W.ask false t.2)) (W.ask true s) =
    wsum ω (fun z => cond (z.1 == v) 1 0) (W.ask false s)
instance : Decidable (Fair W s ω) := inferInstanceAs (Decidable (∀ _, _ = _))

theorem by_value (F : Bool → Nat) (t : Tr (Bool × S)) : wsum ω (fun z => F z.1) t =
    F false * wsum ω (fun z => cond (z.1 == false) 1 0) t + F true * wsum ω (fun z => cond (z.1 == true) 1 0) t := by
  rw [← wsum_mul, ← wsum_mul, ← wsum_add]
  refine wsum_congr fun z _ => ?_
  cases z.1
  · show _ = _ * 1 + _ * 0; omega
  · show _ = _ * 0 + _ * 1; omega

theorem Fair.sum (h : Fair W s ω) (F : Bool → Nat) :
    wsum ω (fun t => wsum ω (fun z => F z.1) (W.ask false t.2)) (W.ask true s) =
      wsum ω (fun z => F z.1) (W.ask false s) := by
  rw [by_value F (W.ask false s), ← h false, ← h true, ← wsum_mul, ← wsum_mul, ← wsum_add]
  exact wsum_congr fun t _ => by_value F _

/-- The ways to read `x₁`, which are all ways to read both fields, with weights. -/
def wboth (W : World S) (s : S) (ω : Wt) : Nat := wsize ω (W.ask false s)
/-- The runs of a piece that knows both fields, for all ways to read `x₁` from the state. -/
def wtotal (W : World S) (s : S) (ω : Wt) (w : Bool) (R : Pc) : Nat :=
  wsum ω (fun z => wfull ω (vals false z.1 w) R) (W.ask false s)
/-- The runs of a piece, with `x₂` read after it. -/
def wways (W : World S) (s : S) (ω : Wt) (R : Pc) : Nat := wsum ω (fun y => wsize ω (W.ask true y.2)) (run W R s)

theorem wtotal_same (hR : Loc W s R R' R R') {t : Bool × S} (ht : (W.ask true s).Mem t) :
    wtotal W t.2 ω t.1 R = wtotal W t.2 ω t.1 R' := wsum_congr fun z hz => by
  have k := vals_kn (l := false) ((kn_of_mem ht).keep hz) (kn_of_mem hz)
  exact (wsize_full k _).symm.trans ((wsize_res (hR.twoone t ht z hz)).trans (wsize_full k _))

theorem wtotal_start (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') :
    wtotal W s ω w R = wtotal W s ω w R' := wsum_congr fun z hz => by
  have k' := o.settled l hz
  have k := vals_kn (l := false) k' (kn_of_mem hz)
  exact (wsize_full k _).symm.trans ((wsize_res (hR.onetwo z hz _ k'.mem)).trans (wsize_full k _))

/-- **The runs of a piece from the start**, with weights: `ways_same`. -/
theorem wways_same (o : One W s w) (l : Late W s) (fair : Fair W s ω) : ∀ P : Pc,
    wways W s ω P + wskip ω w P * wboth W s ω = wskip ω w P * wsize ω (W.ask true s) + wtotal W s ω w P
  | .done _ => by
    show wsize ω (W.ask true s) + 1 * _ = 1 * _ + wsize ω (W.ask false s)
    rw [Nat.one_mul, Nat.one_mul]; rfl
  | .toss p P Q => by
    have e : wtotal W s ω w (.toss p P Q) = ω p false * wtotal W s ω w P + ω p true * wtotal W s ω w Q := by
      unfold wtotal
      rw [← wsum_mul, ← wsum_mul, ← wsum_add]; rfl
    rw [e]
    show (ω p false * wways W s ω P + ω p true * wways W s ω Q) + (_ + _) * _ = (_ + _) * _ + _
    rw [Nat.add_mul, Nat.add_mul]
    simp only [Nat.mul_assoc]
    exact mix_eq (wways_same o l fair P) (wways_same o l fair Q)
  | .ask false P Q => by
    show _ + 0 * _ = 0 * _ + _
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    refine Eq.trans wsum_ask (wsum_congr fun z hz => ?_)
    have k := o.settled l hz
    rw [wsum_congr (g := fun _ => 1) fun y hy => Knows.wsize ⟨w, k.run hy⟩]
    refine (wsize_full (vals_kn (l := false) k (kn_of_mem hz)) _).trans ?_
    show _ = cond z.1 _ _
    cases z.1 <;> rfl
  | .ask true P Q => by
    have e₁ : wways W s ω (.ask true P Q) = wsum ω (fun t => wsize ω (run W (cond w Q P) t.2)) (W.ask true s) :=
      Eq.trans wsum_ask (wsum_congr fun t ht => by
        rw [wsum_congr (g := fun _ => 1) fun y hy => Knows.wsize ⟨_, (kn_of_mem ht).run hy⟩, o t ht]; rfl)
    have e₂ : wskip ω w (.ask true P Q) = wskip ω w (cond w Q P) := by cases w <;> rfl
    have e₃ : wtotal W s ω w (.ask true P Q) = wtotal W s ω w (cond w Q P) :=
      wsum_congr fun z _ => by cases w <;> rfl
    have e₄ := fair.sum fun _ => 1
    have e₅ := fair.sum fun v => wfull ω (vals false v w) (cond w Q P)
    rw [e₁, e₂, e₃]
    unfold wboth wtotal wsize
    rw [← e₄, ← e₅, ← wsum_mul, ← wsum_mul, ← wsum_add, ← wsum_add]
    refine wsum_congr fun t ht => ?_
    rw [Nat.mul_one]
    exact wsize_run (o t ht ▸ kn_of_mem ht) _

/-- What a client sees after some ends fixes the weight of each value of `x₁`. -/
theorem rest_sum {x : Bool × S} {D : Tr (Bool × S)} (c : rest W x = D.bind (rest W)) (F : Bool → Nat)
    (a : ∀ z, (W.ask false x.2).Mem z → Knows W true z.2) (k : ∀ y, D.Mem y → Knows W true y.2) :
    wsum ω (fun z => F z.1) (W.ask false x.2) = wsum ω (fun y => wsum ω (fun z => F z.1) (W.ask false y.2)) D := by
  have one : ∀ {x : Bool × S}, (∀ z, (W.ask false x.2).Mem z → Knows W true z.2) →
      wsum ω (fun q : Bool × Bool => F q.1) (look W x.2) = wsum ω (fun z => F z.1) (W.ask false x.2) := fun a =>
    (wsum_bind _ _ _).trans (wsum_congr fun z hz => by
      obtain ⟨v, k⟩ := a z hz
      exact (wsum_map _ _ _).trans k.wsum)
  rw [← one a, look_same c, wsum_bind]
  exact wsum_congr fun y hy => one fun _ hz => (k y hy).keep hz

/-- **The runs after some ends that look like one state**, with weights: `Cut.size` for any place. -/
theorem ends_same {x : Bool × S} {D : Tr (Bool × S)} (c : rest W x = D.bind (rest W))
    (r : rerun W R x = D.bind (rerun W R')) (a : ∀ z, (W.ask false x.2).Mem z → Knows W true z.2)
    (k : ∀ y, D.Mem y → Kn W true w y.2) :
    wsize ω (run W R x.2) + wskip ω w R' * wsize ω (W.ask false x.2) =
      wskip ω w R' * wsize ω D + wtotal W x.2 ω w R' := by
  have sz : ∀ {R : Pc} {x : Bool × S}, wsize ω (rerun W R x) = wsize ω (run W R x.2) := by
    intro R x
    unfold rerun
    rw [wsize_map]
    exact wsize_map (fun y : Bool × S => [y.1]) _
  have e := congrArg (wsize ω) r
  rw [sz, show wsize ω (D.bind (rerun W R')) = _ from wsum_bind _ _ _] at e
  have k' := fun y hy => (⟨w, k y hy⟩ : Knows W true y.2)
  have e₁ := rest_sum (ω := ω) c (fun _ => 1) a k'
  have e₂ := rest_sum (ω := ω) c (fun v => wfull ω (vals false v w) R') a k'
  unfold wtotal wsize at *
  rw [e, e₁, e₂, ← wsum_mul, ← wsum_mul, ← wsum_add, ← wsum_add]
  refine wsum_congr fun y hy => ?_
  rw [Nat.mul_one, show wsum ω (fun _ => 1) (rerun W R' y) = _ from sz]
  exact wsize_run (k y hy) R'

theorem Cut.wsize (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R') {x : Bool × S} {D : Tr (Bool × S)}
    (c : Cut W s R R' x D) : wsize ω (run W R s) + wskip ω w R' * wboth W s ω =
      wskip ω w R' * wsize ω D + wtotal W s ω w R := by
  obtain ⟨b, t⟩ := x
  obtain rfl : t = s := c.start
  rw [wtotal_start o l hR]
  exact ends_same (x := (b, t)) c.rests c.reruns (fun z hz => l.settle z hz) (c.knows o l)

theorem wways_opens (l : Late W s) (R : Pc) : wways W s ω R + wsum ω (opens W) (run W R s) =
    wsize ω (run W R s) + wsize ω (W.ask true s) * wsum ω (opens W) (run W R s) := by
  unfold wways wsize
  rw [← wsum_mul, ← wsum_add, ← wsum_add]
  refine wsum_congr fun y hy => ?_
  by_cases k : Knows W true y.2
  · rw [opens_kn k, Nat.mul_zero]
    exact congrArg (· + 0) k.wsize
  · rw [opens_not k, l.start hy k, Nat.mul_one, Nat.add_comm]

/-! ## Ends that show a given tree -/

/-- `1` for an end that knows `x₂` and shows the tree `q`. -/
def hits (W : World S) (q : Tr (Bool × Bool)) (y : Bool × S) : Nat :=
  if Knows W true y.2 ∧ look W y.2 = q then 1 else 0

/-- A tree that waits for something. -/
def Waits (q : Tr (Bool × Bool)) : Prop := 2 ≤ q.size
instance (q : Tr (Bool × Bool)) : Decidable (Waits q) := inferInstanceAs (Decidable (_ ≤ _))

variable {q : Tr (Bool × Bool)}

/-- No end that knows `x₁` shows it. -/
theorem hits_zero (big : Waits q) {y : Bool × S} (k : Knows W false y.2) : hits W q y = 0 := ite_eq_right fun h => by
  obtain ⟨⟨v, a⟩, e⟩ := h
  obtain ⟨u, k⟩ := k
  rw [look_known k a] at e
  rw [← e] at big
  exact absurd big (Nat.lt_irrefl 1)

theorem at_known_w (big : Waits q) {v : Bool} {t : S} (k : Kn W true v t) (b : Bool) : ∀ P : Pc,
    wsum ω (hits W q) (run W P t) ≤ wskip ω v P * hits W q (b, t)
  | .done _ => Nat.le_of_eq (Nat.one_mul _).symm
  | .toss p P Q => by
    show _ ≤ (_ + _) * _
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (at_known_w big k b P)) (Nat.mul_le_mul_left _ (at_known_w big k b Q))
  | .ask false A B => by
    rw [wsum_zero fun y hy => hits_zero big (asks false A B t y hy)]
    exact Nat.zero_le _
  | .ask true A B => by
    rw [wsum_ask, k.wsum]
    cases v
    · exact at_known_w big k b A
    · exact at_known_w big k b B

/-- **From the start**, with weights: `at_start`. -/
theorem at_start_w (o : One W s w) (l : Late W s) (big : Waits q) : ∀ P : Pc, wsum ω (hits W q) (run W P s) +
    wsum ω (hits W q) (W.ask true s) * wsum ω (opens W) (run W P s) ≤ wsum ω (hits W q) (W.ask true s) * wskip ω w P
  | .done b => by
    have a : wsum ω (hits W q) (run W (.done b) s) = 0 := ite_eq_right fun h => l.wait h.1
    have b : wsum ω (opens W) (run W (.done b) s) = 1 := opens_not l.wait
    rw [a, b, Nat.zero_add]
    exact Nat.le_refl _
  | .toss p P Q => by
    have a := Nat.mul_le_mul_left (ω p false) (at_start_w o l big P)
    have b := Nat.mul_le_mul_left (ω p true) (at_start_w o l big Q)
    show (_ * _ + _ * _) + _ * (_ * _ + _ * _) ≤ _ * (_ * _ + _ * _)
    simp only [Nat.mul_add] at a b ⊢
    rw [Nat.mul_left_comm (wsum ω (hits W q) (W.ask true s)), Nat.mul_left_comm (wsum ω (hits W q) (W.ask true s)),
      Nat.mul_left_comm (wsum ω (hits W q) (W.ask true s)), Nat.mul_left_comm (wsum ω (hits W q) (W.ask true s)),
      Nat.add_add_add_comm]
    exact Nat.add_le_add a b
  | .ask false A B => by
    have a : wsum ω (hits W q) (run W (.ask false A B) s) = 0 :=
      wsum_zero fun y hy => hits_zero big (asks false A B s y hy)
    have b : wsum ω (opens W) (run W (.ask false A B) s) = 0 := wsum_zero fun y hy => by
      obtain ⟨t, ht, hy⟩ := mem_ask.mp hy
      exact opens_kn ((l.settle t ht).run hy)
    rw [a, b, Nat.mul_zero]
    exact Nat.zero_le _
  | .ask true A B => by
    have e : wskip ω w (.ask true A B) = wskip ω w (cond w B A) := by cases w <;> rfl
    rw [wsum_zero (f := opens W) fun y hy => opens_kn (asks true A B s y hy), Nat.mul_zero, Nat.add_zero, wsum_ask, e,
      Nat.mul_comm, ← wsum_mul]
    refine wsum_le fun t ht => ?_
    have k := kn_of_mem ht
    rw [o t ht] at k ⊢
    exact at_known_w big k t.1 _

/-! ## Comparing the two trees -/

/-- **The ends that show `q`** of the second piece, against the ends at the start of the first one. -/
theorem Cmp.wcount (l : Late W s) (ap : ¬ res (run W R s) = res (run W R' s)) {M j : Nat}
    (h : ∀ x D, Cut W s R R' x D → M ≤ j * wsum ω (hits W q) D) : ∀ {D D' : Tr (Bool × S)}, Cmp W s R R' D D' →
    (∀ x, D.Mem x → (run W R s).Mem x) → (∀ x, D'.Mem x → (run W R' s).Mem x) →
    M * wsum ω (opens W) D ≤ j * wsum ω (hits W q) D'
  | .leaf x, .leaf x', c, k, k' => by
    rw [show wsum ω (opens W) (Tr.leaf x) = 0 from opens_kn (no_common l (k x rfl) (k' x' rfl) ap c.1 c.2)]
    exact Nat.zero_le _
  | .node p _ _, .node _ _ _, ⟨e, c₁, c₂⟩, k, k' => by
    subst e
    show _ * (_ * _ + _ * _) ≤ _ * (_ * _ + _ * _)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm M, Nat.mul_left_comm M, Nat.mul_left_comm j, Nat.mul_left_comm j]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (c₁.wcount l ap h (fun x hx => k x (.inl hx)) fun x hx => k' x (.inl hx)))
      (Nat.mul_le_mul_left _ (c₂.wcount l ap h (fun x hx => k x (.inr hx)) fun x hx => k' x (.inr hx)))
  | .leaf x, .node _ _ _, c, _, _ => by
    rcases c with ⟨w, _, k, _⟩ | c
    · rw [show wsum ω (opens W) (Tr.leaf x) = 0 from opens_kn ⟨w, k⟩]
      exact Nat.zero_le _
    · rw [show wsum ω (opens W) (Tr.leaf x) = 1 from opens_not (c.start ▸ l.wait), Nat.mul_one]
      exact h _ _ c
  | .node _ _ _, .leaf _, c, _, _ => by
    rw [wsum_zero fun y hy => opens_kn (c.elim (fun ⟨w, _, _, k⟩ => ⟨w, k y hy⟩) fun c => (c.past y hy).1)]
    exact Nat.zero_le _

/-- **Where `R` ends and knows `x₂`, and `R'` goes on, `R` has fewer own runs without `x₁`**, with any weights. -/
theorem par_less (pos : Counts ω) (hR : Loc W s R R' R R') {x : Bool × S} (hx : (run W R s).Mem x)
    (kx : Kn W true w x.2) {D : Tr (Bool × S)} (two : 2 ≤ D.size) (k : ∀ y, D.Mem y → Kn W true w y.2)
    (c : rest W x = D.bind (rest W)) (r : rerun W R x = D.bind (rerun W R')) : wskip ω w R < wskip ω w R' := by
  have a : ∀ z, (W.ask false x.2).Mem z → Knows W true z.2 := fun z hz => ⟨w, kx.keep hz⟩
  have n : wsize ω D ≤ wsize ω (W.ask false x.2) := by
    rw [show wsize ω (W.ask false x.2) = _ from rest_sum c (fun _ => 1) a fun y hy => ⟨w, k y hy⟩]
    exact wsum_le fun y _ => wsize_pos pos _
  have two : 2 ≤ wsize ω D := Nat.le_trans two (sum_le_wsum pos D)
  have no : ¬ Knows W false x.2 := fun h => by
    rw [h.wsize] at n
    exact absurd (Nat.le_trans two n) (by decide)
  obtain ⟨hx', one⟩ := skip_known (l := false) hx no kx
  have one := Nat.le_trans one (skip_le pos w R)
  have e₁ := wsize_run (ω := ω) kx R
  have e₂ := ends_same (ω := ω) c r a k
  rw [← show wtotal W x.2 ω w R = _ from wtotal_same hR hx'] at e₂
  change _ = _ + wtotal W x.2 ω w R at e₁
  refine Nat.lt_of_not_le fun i => ?_
  revert e₁ e₂ two n
  generalize wsize ω (run W R x.2) = A
  generalize wsize ω (W.ask false x.2) = N
  generalize wtotal W x.2 ω w R = G
  generalize wsize ω D = d
  intro n two e₁ e₂
  obtain ⟨j, rfl⟩ : ∃ j, N = d + j := ⟨N - d, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  have := Nat.mul_le_mul_right j i
  have := Nat.mul_le_mul_left (wskip ω w R) (show 2 ≤ c + 2 from two)
  rw [Nat.mul_add] at e₁ e₂
  omega

/-- **More ways after `x₂`**, with weights: the first piece has them if its ends at the start meet lighter ends than
the runs of `x₂`. -/
theorem Cmp.wmore (pos : Counts ω) (o : One W s w) (l : Late W s) (hR : Loc W s R R' R R')
    (ap : ¬ res (run W R s) = res (run W R' s)) (i : wskip ω w R' ≤ wskip ω w R)
    (h : ∀ x D, Cut W s R R' x D → wsize ω D < wsize ω (W.ask true s))
    (h' : ∀ x D, Cut W s R' R x D → wsize ω (W.ask true s) ≤ wsize ω D) : ∀ {D D' : Tr (Bool × S)}, Cmp W s R R' D D' →
    (∀ x, D.Mem x → (run W R s).Mem x) → (∀ x, D'.Mem x → (run W R' s).Mem x) →
    D.bind (rest W) = D'.bind (rest W) → D.bind (rerun W R) = D'.bind (rerun W R') →
    wsum ω (fun y => wsize ω (W.ask true y.2)) D' + wsum ω (opens W) D ≤ wsum ω (fun y => wsize ω (W.ask true y.2)) D
  | .leaf x, .leaf x', c, k, k', _, _ => by
    rw [show wsum ω (opens W) (Tr.leaf x) = 0 from opens_kn (no_common l (k x rfl) (k' x' rfl) ap c.1 c.2)]
    exact Nat.le_of_eq (wsize_res c.1.2).symm
  | .node p _ _, .node _ _ _, ⟨e, c₁, c₂⟩, k, k', a, b => by
    subst e
    injection a with _ a₁ a₂
    injection b with _ b₁ b₂
    show (_ + _) + (_ + _) ≤ _ + _
    rw [Nat.add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (c₁.wmore pos o l hR ap i h h'
        (fun x hx => k x (.inl hx)) (fun x hx => k' x (.inl hx)) a₁ b₁))
      (Nat.mul_le_mul_left _ (c₂.wmore pos o l hR ap i h h'
        (fun x hx => k x (.inr hx)) (fun x hx => k' x (.inr hx)) a₂ b₂))
  | .leaf x, .node p u u', c, k, _, a, b => by
    rcases c with ⟨v, _, kx, ky⟩ | c
    · obtain rfl := o.val l (k x rfl) kx
      exact absurd i (Nat.not_le.mpr (par_less pos hR (k x rfl) kx (size_node p u u') ky a b))
    · rw [show wsum ω (opens W) (Tr.leaf x) = 1 from opens_not (c.start ▸ l.wait),
        wsum_congr (g := fun _ => 1) fun y hy => (c.past y hy).1.wsize]
      have := h _ _ c
      show wsize ω _ + 1 ≤ wsize ω (W.ask true x.2)
      rw [c.start]
      exact this
  | .node p a b, .leaf x, c, _, _, _, _ => by
    have k : ∀ y, (Tr.node p a b).Mem y → Knows W true y.2 := fun y hy =>
      c.elim (fun ⟨w, _, _, k⟩ => ⟨w, k y hy⟩) fun c => (c.past y hy).1
    rw [wsum_zero fun y hy => opens_kn (k y hy),
      wsum_congr (t := .node p a b) (g := fun _ => 1) fun y hy => (k y hy).wsize]
    show wsize ω (W.ask true x.2) + 0 ≤ wsize ω _
    rcases c with ⟨v, _, kx, _⟩ | c
    · rw [Knows.wsize ⟨v, kx⟩]; exact wsize_pos pos _
    · rw [c.start]; exact h' _ _ c

end Cleap.Trace.Obs.FieldsEnv.Nine
