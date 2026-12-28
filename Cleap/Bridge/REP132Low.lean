import Cleap.Bridge.REP122Weigh

/-!
# Cleap.Bridge.REP132Low: one side of each choice weighs almost nothing (step REP132)

Brief REP132 of the work packages after #1201 (#1258); doc/DESIGN.md D24, D33, Q22. Whole numbers are not always enough
as weights: some cases are refuted only if one side of each choice weighs much less than the other one. Fractions would
do, but there is a way without them. The weight of one side is an unknown `M`, and each weighted count is a polynomial
in it. Two polynomials with equal values have equal coefficients, and the lowest ones say what small weights say.

* `Pol`, `ev`: a polynomial with natural numbers as coefficients, the lowest one first, and its value.
* `digit`: numbers that agree modulo each `M` are equal.
* `Below U C`: the polynomial `U` is less than `C` for all small arguments. It compares the lowest coefficients first.
* **`below_zero`**: if `p + e * C = e * U` for all arguments, then `e` is zero.
* `side`, `psum`: the weights `1` and `M`, and the weight of a tree as a polynomial.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

/-- A polynomial, with its lowest coefficient first. -/
abbrev Pol := List Nat

/-- Its value. -/
def ev : Pol → Nat → Nat
  | [], _ => 0
  | a :: p, M => a + M * ev p M

def add : Pol → Pol → Pol
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def mul : Pol → Pol → Pol
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

theorem ev_add (M : Nat) : ∀ p q : Pol, ev (add p q) M = ev p M + ev q M
  | [], _ => (Nat.zero_add _).symm
  | _ :: _, [] => rfl
  | a :: p, b :: q => by
    show a + b + M * ev (add p q) M = (a + _) + (b + _)
    rw [ev_add M p q, Nat.mul_add]
    exact Nat.add_add_add_comm ..

theorem ev_scale (a M : Nat) : ∀ q : Pol, ev (q.map (a * ·)) M = a * ev q M
  | [] => rfl
  | b :: q => by
    show a * b + M * ev (q.map (a * ·)) M = a * (b + M * ev q M)
    rw [ev_scale a M q, Nat.mul_add, Nat.mul_left_comm]

theorem ev_mul (M : Nat) : ∀ p q : Pol, ev (mul p q) M = ev p M * ev q M
  | [], _ => (Nat.zero_mul _).symm
  | a :: p, q => by
    show ev (add _ (0 :: mul p q)) M = (a + M * ev p M) * ev q M
    rw [ev_add, ev_scale, Nat.add_mul, Nat.mul_assoc, ← ev_mul M p q]
    show _ + (0 + _) = _
    rw [Nat.zero_add]

theorem ev_head (p : Pol) (M : Nat) : ev p M = p.headD 0 + M * ev p.tail M := by
  cases p <;> rfl

/-- What has to be added to the first polynomial to get the second one, if there is such a polynomial. -/
def less : Pol → Pol → Option Pol
  | [], q => some q
  | a :: p, [] => if a = 0 then less p [] else none
  | a :: p, b :: q => if a ≤ b then (less p q).map ((b - a) :: ·) else none

theorem less_ev (M : Nat) : ∀ {p q r : Pol}, less p q = some r → ev q M = ev p M + ev r M
  | [], _, _, h => by injection h with h; subst h; exact (Nat.zero_add _).symm
  | a :: p, [], r, h => by
    unfold less at h
    split at h
    · rename_i z
      have t : 0 = ev p M + ev r M := less_ev M h
      have t' : ev p M = 0 := by omega
      show 0 = a + M * ev p M + _
      rw [t', Nat.mul_zero]
      omega
    · exact nomatch h
  | a :: p, b :: q, r, h => by
    unfold less at h
    split at h
    · rename_i i
      obtain ⟨r, h', rfl⟩ := Option.map_eq_some_iff.mp h
      show b + M * ev q M = a + M * ev p M + (b - a + M * ev r M)
      rw [less_ev M h', Nat.mul_add]
      omega
    · exact nomatch h

/-- The two polynomials have the same values. -/
def Even (p q : Pol) : Prop := ∃ r ∈ less p q, ∀ a ∈ r, a = 0
instance (p q : Pol) : Decidable (Even p q) :=
  match h : less p q with
  | none => .isFalse fun ⟨_, e, _⟩ => by rw [h] at e; exact nomatch e
  | some r => if z : ∀ a ∈ r, a = 0 then .isTrue ⟨r, h, z⟩ else
      .isFalse fun ⟨_, e, z'⟩ => by rw [h] at e; injection e with e; exact z (e ▸ z')

theorem ev_zero (M : Nat) : ∀ {p : Pol}, (∀ a ∈ p, a = 0) → ev p M = 0
  | [], _ => rfl
  | _ :: _, h => by
    show _ + M * _ = 0
    rw [h _ List.mem_cons_self, ev_zero M fun a ha => h a (List.mem_cons_of_mem _ ha), Nat.mul_zero]

theorem Even.ev {p q : Pol} (h : Even p q) (M : Nat) : Nine.ev p M = Nine.ev q M := by
  obtain ⟨r, e, z⟩ := h
  rw [less_ev M e, ev_zero M z, Nat.add_zero]

theorem ev_pos {M : Nat} (i : 1 ≤ M) : ∀ {p : Pol}, (∃ a ∈ p, 1 ≤ a) → 1 ≤ ev p M
  | [], ⟨_, h, _⟩ => nomatch h
  | b :: p, ⟨a, h, j⟩ => by
    show 1 ≤ b + M * ev p M
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact Nat.le_trans (Nat.mul_le_mul i (ev_pos i ⟨a, h, j⟩)) (Nat.le_add_left ..)

/-! ## The lowest coefficients -/

/-- **Numbers that agree modulo each `M` are equal.** -/
theorem digit {x y : Nat} {f g : Nat → Nat} (h : ∀ M, 1 ≤ M → x + M * f M = y + M * g M) : x = y := by
  have go : ∀ {x y : Nat} {f g : Nat → Nat}, (∀ M, 1 ≤ M → x + M * f M = y + M * g M) → ¬ x < y := by
    intro x y f g h i
    have h := h (y + 1) (by omega)
    revert h
    generalize f (y + 1) = a
    generalize g (y + 1) = b
    intro h
    by_cases j : a ≤ b
    · have := Nat.mul_le_mul_left (y + 1) j
      omega
    · have := Nat.mul_le_mul_left (y + 1) (Nat.lt_of_not_le j)
      rw [Nat.mul_succ] at this
      omega
  exact Nat.le_antisymm (Nat.not_lt.mp (go fun M i => (h M i).symm)) (Nat.not_lt.mp (go h))

/-- **`U` is less than `C` for all small arguments**: the first coefficient that differs is less. -/
def Below (U : Pol) : Pol → Prop
  | [] => False
  | c :: C => U.headD 0 < c ∨ U.headD 0 = c ∧ Below U.tail C

instance decBelow : ∀ U C : Pol, Decidable (Below U C)
  | _, [] => .isFalse id
  | U, _ :: C => have := decBelow U.tail C; inferInstanceAs (Decidable (_ ∨ _ ∧ _))

/-- **If `e` times `C` is at most `e` times `U`, coefficient by coefficient, then `e` is zero.** -/
theorem below_zero : ∀ {C U : Pol}, Below U C → ∀ {e p : Pol},
    (∀ M, 1 ≤ M → ev p M + ev e M * ev C M = ev e M * ev U M) → ∀ M, 1 ≤ M → ev e M = 0 := by
  intro C
  induction C with
  | nil => exact fun h => h.elim
  | cons c C ih =>
    intro U h e
    induction e with
    | nil => exact fun _ _ _ => rfl
    | cons a e ihe =>
      intro p q M i
      have q' : ∀ M, 1 ≤ M → (p.headD 0 + a * c) + M * (ev p.tail M + (a * ev C M + ev e M * (c + M * ev C M))) =
          a * U.headD 0 + M * (a * ev U.tail M + ev e M * (U.headD 0 + M * ev U.tail M)) := fun M i => by
        have q := q M i
        rw [ev_head p, ev_head U] at q
        change _ + (a + M * ev e M) * (c + M * ev C M) = (a + M * ev e M) * _ at q
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm a M,
          Nat.mul_left_comm (ev e M) M] at q ⊢
        omega
      have low := digit q'
      have high : ∀ M, 1 ≤ M → ev p.tail M + (a * ev C M + ev e M * (c + M * ev C M)) =
          a * ev U.tail M + ev e M * (U.headD 0 + M * ev U.tail M) := fun M i => by
        have := q' M i
        rw [low] at this
        exact Nat.eq_of_mul_eq_mul_left i (Nat.add_left_cancel this)
      rcases h with h | ⟨h, b⟩
      · have z : a = 0 := Nat.eq_zero_of_not_pos fun i => by
          have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
          rw [Nat.mul_succ] at this
          omega
        subst z
        have r := ihe (p := p.tail) (fun M i => by
          have := high M i
          rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add, ← ev_head U] at this
          exact this) M i
        show 0 + M * ev e M = 0
        rw [r, Nat.mul_zero]
      · refine ih b (e := a :: e) (p := p.tail) (fun M i => ?_) M i
        have := high M i
        rw [h] at this
        show _ + (a + M * ev e M) * _ = (a + M * ev e M) * _
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm (ev e M) M] at this ⊢
        omega

/-- **The two equations of the counts**, if only one piece ends at the start. `f` is the weight of its other own runs
without `x₁`. The runs of `x₂` weigh `d + κ`, those of `x₁` weigh `d + κ + u`, and `d = 1 + δ`. -/
theorem lone_sum {u' e f δ κ u : Nat}
    (h₁ : (e + f) * (1 + δ + κ) + u' * (1 + δ + κ + u) + e =
      u' * (1 + δ) + (e + f) * (1 + δ + κ + u) + (1 + δ + κ) * e)
    (h₃ : u' * (1 + δ + κ) + (e + f) * (1 + δ + κ + u) + (1 + δ + κ) * e =
      (e + f) * (1 + δ + κ) + u' * (1 + δ + κ + u) + (1 + δ) * e) :
    f * (κ * u) + e * (κ * (κ + u)) = e * (δ * u) := by
  have a : u' * κ = e * δ := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm δ e, Nat.mul_comm κ e] at h₁ h₃
    omega
  have b : e * u + f * u + e * κ = u' * u := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm δ e, Nat.mul_comm κ e] at h₁ h₃
    omega
  have b := congrArg (κ * ·) b
  simp only [Nat.mul_add] at b
  rw [Nat.mul_left_comm κ u' u, ← Nat.mul_assoc u' κ u, a, Nat.mul_assoc, Nat.mul_left_comm κ f u,
    Nat.mul_left_comm κ e u, Nat.mul_left_comm κ e κ] at b
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-! ## Weights as polynomials -/

/-- The side `b` of each choice weighs `M`, and the other one `1`. -/
def side (b : Bool) (M : Nat) : Wt := fun _ c => if c = b then M else 1

theorem side_counts (b : Bool) {M : Nat} (i : 1 ≤ M) : Counts (side b M) := fun _ c => by
  unfold side; split <;> omega

/-- The two sides of a choice together. -/
def forkP (b : Bool) (p q : Pol) : Pol := cond b (add p (0 :: q)) (add (0 :: p) q)

theorem ev_fork (b : Bool) (M : Nat) (o : Option Nat) (p q : Pol) :
    ev (forkP b p q) M = side b M o false * ev p M + side b M o true * ev q M := by
  cases b
  · show ev (add (0 :: p) q) M = M * _ + 1 * _
    rw [ev_add, Nat.one_mul]
    show 0 + M * ev p M + _ = _
    rw [Nat.zero_add]
  · show ev (add p (0 :: q)) M = 1 * _ + M * _
    rw [ev_add, Nat.one_mul]
    show _ + (0 + M * ev q M) = _
    rw [Nat.zero_add]

/-- A weighted sum as a polynomial. -/
def psum {β : Type} (b : Bool) (f : β → Pol) : Tr β → Pol
  | .leaf y => f y
  | .node _ l r => forkP b (psum b f l) (psum b f r)

theorem ev_psum {β : Type} (b : Bool) (M : Nat) (f : β → Pol) : ∀ t : Tr β,
    ev (psum b f t) M = wsum (side b M) (fun y => ev (f y) M) t
  | .leaf _ => rfl
  | .node p l r => (ev_fork b M p _ _).trans (by rw [ev_psum b M f l, ev_psum b M f r]; rfl)

/-- The weight of a tree. -/
def psize {β : Type} (b : Bool) (t : Tr β) : Pol := psum b (fun _ => [1]) t

theorem ev_psize {β : Type} (b : Bool) (M : Nat) (t : Tr β) : ev (psize b t) M = wsize (side b M) t :=
  ev_psum b M _ t

variable {S : Type} {W : World S} {s : S} {w : Bool}

/-- `Fair` for all weights of this kind. -/
def FairP (W : World S) (s : S) (b : Bool) : Prop := ∀ v : Bool,
  Even (psum b (fun t => psum b (fun z => cond (z.1 == v) [1] [0]) (W.ask false t.2)) (W.ask true s))
    (psum b (fun z => cond (z.1 == v) [1] [0]) (W.ask false s))
instance {b : Bool} : Decidable (FairP W s b) := inferInstanceAs (Decidable (∀ _, _))

theorem FairP.fair {b : Bool} (h : FairP W s b) (M : Nat) : Fair W s (side b M) := fun v => by
  have e := (h v).ev M
  have one : ∀ t : Tr (Bool × S), ev (psum b (fun z => cond (z.1 == v) [1] [0]) t) M =
      wsum (side b M) (fun z => cond (z.1 == v) 1 0) t := fun t =>
    (ev_psum b M _ t).trans (wsum_congr fun z _ => by cases z.1 == v <;> rfl)
  rw [one, ev_psum] at e
  rw [← e]
  exact wsum_congr fun t _ => (one _).symm

/-- **The trees of weight `d` can't go on where only the other piece ends**, with small weights for the side `b`. -/
def Low (W : World S) (s : S) (b : Bool) {β : Type} (D : Tr β) : Prop := FairP W s b ∧
  ∃ κ ∈ less (psize b D) (psize b (W.ask true s)), ∃ u ∈ less (psize b (W.ask true s)) (psize b (W.ask false s)),
    ∃ δ ∈ less [1] (psize b D), (∃ a ∈ u, 1 ≤ a) ∧ Below (mul δ u) (mul κ (add κ u))

/-- A bounded choice from an `Option`. -/
def someDec {α : Type} {P : α → Prop} [DecidablePred P] : ∀ o : Option α, Decidable (∃ a ∈ o, P a)
  | none => .isFalse fun ⟨_, h, _⟩ => nomatch h
  | some a => if h : P a then .isTrue ⟨a, rfl, h⟩ else .isFalse fun ⟨_, e, h'⟩ => by
      injection e with e; exact h (e ▸ h')

instance {b : Bool} {β : Type} (D : Tr β) : Decidable (Low W s b D) :=
  have : ∀ κ u : Pol, Decidable (∃ δ ∈ less [1] (psize b D), (∃ a ∈ u, 1 ≤ a) ∧
    Below (mul δ u) (mul κ (add κ u))) := fun _ _ => someDec _
  have : ∀ κ : Pol, Decidable (∃ u ∈ less (psize b (W.ask true s)) (psize b (W.ask false s)),
    ∃ δ ∈ less [1] (psize b D), (∃ a ∈ u, 1 ≤ a) ∧ Below (mul δ u) (mul κ (add κ u))) := fun _ => someDec _
  have : Decidable (∃ κ ∈ less (psize b D) (psize b (W.ask true s)),
    ∃ u ∈ less (psize b (W.ask true s)) (psize b (W.ask false s)), ∃ δ ∈ less [1] (psize b D),
      (∃ a ∈ u, 1 ≤ a) ∧ Below (mul δ u) (mul κ (add κ u))) := someDec _
  inferInstanceAs (Decidable (_ ∧ _))

/-- The ends of a piece at the start, and its other own runs without `x₁`, as polynomials. -/
theorem early_pol (l : Late W s) (b : Bool) : ∀ P : Pc, ∃ e f : Pol, ∀ M,
    wsum (side b M) (opens W) (run W P s) = ev e M ∧ wskip (side b M) w P = ev e M + ev f M := by
  have skips : ∀ P : Pc, ∃ f : Pol, ∀ M, wskip (side b M) w P = ev f M := by
    intro P
    induction P with
    | done _ => exact ⟨[1], fun _ => rfl⟩
    | toss p P Q hP hQ =>
      obtain ⟨f, hf⟩ := hP
      obtain ⟨g, hg⟩ := hQ
      exact ⟨forkP b f g, fun M => by rw [ev_fork b M p, ← hf, ← hg]; rfl⟩
    | ask m P Q hP hQ =>
      cases m
      · exact ⟨[], fun _ => rfl⟩
      · cases w
        · exact hP
        · exact hQ
  intro P
  induction P with
  | done _ => exact ⟨[1], [], fun _ => ⟨opens_not l.wait, rfl⟩⟩
  | toss p P Q hP hQ =>
    obtain ⟨e, f, h⟩ := hP
    obtain ⟨e', f', h'⟩ := hQ
    refine ⟨forkP b e e', forkP b f f', fun M => ?_⟩
    rw [ev_fork b M p, ev_fork b M p, ← (h M).1, ← (h' M).1]
    refine ⟨rfl, ?_⟩
    show _ * wskip _ w P + _ * wskip _ w Q = _
    rw [(h M).2, (h' M).2, (h M).1, (h' M).1, Nat.mul_add, Nat.mul_add]
    exact Nat.add_add_add_comm ..
  | ask m P Q _ _ =>
    obtain ⟨f, hf⟩ := skips (.ask m P Q)
    refine ⟨[], f, fun M => ⟨wsum_zero fun y hy => ?_, (hf M).trans (Nat.zero_add _).symm⟩⟩
    cases m
    · obtain ⟨t, ht, hy⟩ := mem_ask.mp hy
      exact opens_kn ((l.settle t ht).run hy)
    · exact opens_kn (asks true P Q s y hy)

end Cleap.Trace.Obs.FieldsEnv.Nine
