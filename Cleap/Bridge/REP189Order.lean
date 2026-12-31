import Cleap.Bridge.REP132Low

/-!
# Cleap.Bridge.REP189Order: the lowest power of a weight (step REP189)

Brief REP189 of the work packages after #1508 (#1570); doc/DESIGN.md D24, D33, Q22. An equation between sums of weights
holds for each weight `x`. So its two sides have the same lowest power of `x`, with the same factor.

* **`Starts m c F`**: for each `x ≥ 1` the number `F x` is `x ^ m` times `c` and a multiple of `x`.
* `Starts.add`, `Starts.mul`, `Starts.up`: sums, products, and a higher power. **`Starts.uniq`**: the factor is determined.
* `lowest`: a polynomial that isn't zero has a lowest power.
* **`square_powers`**: `(x ^ θ - 1) * P² = x ^ i * (x ^ β - 1)` only holds for all `x` if `θ = β`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

/-- **The lowest power of `x` in `F x` is `m`, with the factor `c`**, or `c = 0` and the lowest power is higher. -/
def Starts (m c : Nat) (F : Nat → Nat) : Prop := ∃ g : Nat → Nat, ∀ x, 1 ≤ x → F x = x ^ m * (c + x * g x)

section

variable {m n a b : Nat} {F G : Nat → Nat}

theorem Starts.congr (h : Starts m a F) (e : ∀ x, 1 ≤ x → G x = F x) : Starts m a G :=
  have ⟨g, h⟩ := h
  ⟨g, fun x i => (e x i).trans (h x i)⟩

/-- **The factor is determined.** -/
theorem Starts.uniq (h : Starts m a F) (h' : Starts m b F) : a = b := by
  obtain ⟨g, h⟩ := h
  obtain ⟨g', h'⟩ := h'
  exact digit fun x i => Nat.eq_of_mul_eq_mul_left (Nat.pow_pos i) ((h x i).symm.trans (h' x i))

theorem Starts.add (h : Starts m a F) (h' : Starts m b G) : Starts m (a + b) fun x => F x + G x := by
  obtain ⟨g, h⟩ := h
  obtain ⟨g', h'⟩ := h'
  refine ⟨fun x => g x + g' x, fun x i => ?_⟩
  show F x + G x = _
  rw [h x i, h' x i, ← Nat.mul_add, Nat.mul_add x]
  exact congrArg _ (Nat.add_add_add_comm ..)

theorem Starts.mul (h : Starts m a F) (h' : Starts n b G) : Starts (m + n) (a * b) fun x => F x * G x := by
  obtain ⟨g, h⟩ := h
  obtain ⟨g', h'⟩ := h'
  refine ⟨fun x => a * g' x + g x * (b + x * g' x), fun x i => ?_⟩
  show F x * G x = _
  rw [h x i, h' x i, Nat.pow_add, Nat.mul_mul_mul_comm]
  refine congrArg _ ?_
  rw [Nat.add_mul a, Nat.mul_add a, Nat.mul_add x, Nat.mul_left_comm a x, Nat.mul_assoc x, Nat.add_assoc]

theorem Starts.up (h : Starts n a F) (i : m < n) : Starts m 0 F := by
  obtain ⟨g, h⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - (m + 1), by omega⟩
  refine ⟨fun x => x ^ k * (a + x * g x), fun x j => ?_⟩
  rw [h x j, Nat.zero_add, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]

theorem Starts.zero : Starts m 0 fun _ => 0 := ⟨fun _ => 0, fun _ _ => by rw [Nat.mul_zero, Nat.zero_add, Nat.mul_zero]⟩

theorem Starts.power (m : Nat) : Starts m 1 fun x => x ^ m := ⟨fun _ => 0, fun _ _ => by
  show _ = _ * 1
  rw [Nat.mul_one]⟩

theorem Starts.const (a : Nat) : Starts 0 a fun _ => a := ⟨fun _ => 0, fun _ _ => by
  rw [Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero]⟩

/-- **Both the power and the factor are determined**, if the factors aren't zero. -/
theorem Starts.same (h : Starts m a F) (h' : Starts n b F) (i : 1 ≤ a) (j : 1 ≤ b) : m = n ∧ a = b := by
  rcases Nat.lt_trichotomy m n with l | rfl | l
  · have := h.uniq (h'.up l); omega
  · exact ⟨rfl, h.uniq h'⟩
  · have := h'.uniq (h.up l); omega

end

/-- A polynomial is zero, or it has a lowest power. -/
theorem lowest : ∀ p : Pol, (∀ x, ev p x = 0) ∨ ∃ m a q, 1 ≤ a ∧ ∀ x, ev p x = x ^ m * (a + x * ev q x)
  | [] => .inl fun _ => rfl
  | 0 :: p => (lowest p).imp (fun h x => by show 0 + x * ev p x = 0; rw [h x, Nat.mul_zero])
      fun ⟨m, a, q, i, h⟩ => ⟨m + 1, a, q, i, fun x => by
        show 0 + x * ev p x = _
        rw [h x, Nat.zero_add, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm x]⟩
  | (a + 1) :: p => .inr ⟨0, a + 1, p, Nat.succ_pos a, fun x => by rw [Nat.pow_zero, Nat.one_mul]; rfl⟩

theorem two_lt {m n : Nat} (h : 2 ^ m < 2 ^ n) : m < n := Nat.lt_of_not_le fun l =>
  absurd h (Nat.not_lt.mpr (Nat.pow_le_pow_right (Nat.succ_pos 1) l))

theorem two_double {m n : Nat} (h : m < n) : 2 * 2 ^ m ≤ 2 ^ n := by
  rw [← Nat.pow_succ']
  exact Nat.pow_le_pow_right (Nat.succ_pos 1) h

theorem two_inj {m n : Nat} (h : 2 ^ m = 2 ^ n) : m = n := by
  have a := Nat.pow_pos (a := 2) (n := m) (Nat.succ_pos 1)
  rcases Nat.lt_trichotomy m n with l | l | l
  · have := two_double l; omega
  · exact l
  · have := two_double l; omega

/-- **Such an equation holds for all `x` only if the two powers are equal.** The square of `1 + k * x ^ e + …` has the
even factor `2 * k` at `x ^ e`, and a single power has the factor 1. -/
theorem square_powers {P : Pol} {i θ β : Nat} (hθ : 1 ≤ θ) (hβ : 1 ≤ β) (nz : 1 ≤ ev P 1)
    (h : ∀ x, 1 ≤ x → ev P x * ev P x * x ^ θ + x ^ i = x ^ i * x ^ β + ev P x * ev P x) : θ = β := by
  obtain ⟨m, a, q, ha, hP⟩ := (lowest P).resolve_left fun z => by have := z 1; omega
  have p : Starts m a (ev P) := ⟨ev q, fun x _ => hP x⟩
  have pp := p.mul p
  have aa := Nat.mul_le_mul ha ha
  -- The lowest power on both sides: `i = m + m` and `a = 1`.
  obtain ⟨rfl, one⟩ : i = m + m ∧ 1 = a * a := by
    have l : ∀ {k}, k < m + m + θ → Starts k 0 fun x => ev P x * ev P x * x ^ θ := (pp.mul (Starts.power θ)).up
    have r : ∀ {k}, k < i + β → Starts k 0 fun x => x ^ i * x ^ β := ((Starts.power i).mul (Starts.power β)).up
    rcases Nat.lt_trichotomy i (m + m) with j | j | j
    · have := ((l (by omega)).add (Starts.power i)).uniq (((r (by omega)).add (pp.up j)).congr h); omega
    · subst j
      have := ((l (by omega)).add (Starts.power _)).uniq (((r (by omega)).add pp).congr h)
      exact ⟨rfl, by omega⟩
    · have := ((l (by omega)).add ((Starts.power i).up j)).uniq (((r (by omega)).add pp).congr h); omega
  obtain rfl : a = 1 := Nat.eq_one_of_mul_eq_one_left one.symm
  have h : ∀ x, 1 ≤ x → (1 + x * ev q x) * (1 + x * ev q x) * x ^ θ + 1 =
      x ^ β + (1 + x * ev q x) * (1 + x * ev q x) := fun x j => by
    have e := h x j
    rw [hP x, Nat.mul_mul_mul_comm, ← Nat.pow_add, Nat.mul_assoc] at e
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := m + m) j) ((Nat.mul_add ..).trans
      ((congrArg (_ + ·) (Nat.mul_one _)).trans (e.trans (Nat.mul_add ..).symm)))
  rcases lowest q with z | ⟨e, k, r, hk, hq⟩
  · have := h 2 (by omega)
    rw [z 2] at this
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.one_mul] at this
    exact two_inj (by omega)
  -- The square is `1 + A`, and `A` has the even factor `2 * k` at the power `e + 1`.
  have t : Starts (e + 1) k fun x => x * ev q x := ⟨ev r, fun x _ => by
    show x * ev q x = _
    rw [hq x, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm x]⟩
  have A := (t.add t).add ((t.mul t).up (m := e + 1) (by omega))
  have h : ∀ x, 1 ≤ x → (x * ev q x + x * ev q x + x * ev q x * (x * ev q x)) * x ^ θ + x ^ θ =
      x ^ β + (x * ev q x + x * ev q x + x * ev q x * (x * ev q x)) := fun x j => by
    have e := h x j
    generalize x * ev q x = y at e ⊢
    generalize x ^ θ = u at e ⊢
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at e ⊢
    omega
  have l : ∀ {n}, n < e + 1 + θ → Starts n 0 _ := (A.mul (Starts.power θ)).up
  rcases Nat.lt_trichotomy θ β with j | j | j
  · rcases Nat.lt_trichotomy (e + 1) θ with j' | j' | j'
    · have := ((l (by omega)).add ((Starts.power θ).up j')).uniq ((((Starts.power β).up (by omega)).add A).congr h); omega
    · subst j'
      have := ((l (by omega)).add (Starts.power _)).uniq ((((Starts.power β).up j).add A).congr h); omega
    · have := ((l (by omega)).add (Starts.power θ)).uniq ((((Starts.power β).up j).add (A.up j')).congr h); omega
  · exact j
  · rcases Nat.lt_trichotomy (e + 1) β with j' | j' | j'
    · have := ((l (by omega)).add ((Starts.power θ).up (by omega))).uniq ((((Starts.power β).up j').add A).congr h); omega
    · subst j'
      have := ((l (by omega)).add ((Starts.power θ).up j)).uniq (((Starts.power _).add A).congr h); omega
    · have := ((l (by omega)).add ((Starts.power θ).up j)).uniq (((Starts.power β).add (A.up j')).congr h); omega

end Cleap.Trace.Obs.FieldsEnv.Nine
