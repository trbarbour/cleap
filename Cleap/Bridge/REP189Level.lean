import Cleap.Bridge.REP189Held

/-!
# Cleap.Bridge.REP189Level: equal for all weights, decided by lists (step REP189)

Brief REP189 of the work packages after #1508 (#1570); doc/DESIGN.md D24, D33, Q22. `Balanced` and `Fair` speak about
all weights. A sum of weights is a polynomial in the two of them, and two polynomials with the same terms are equal. So
a finite check is enough.

* `terms f t`: how often each end of `t` takes either side, `f` times. `amount p`: the value of such a list.
* **`balanced_of`**, `fair_of`: `Balanced` and `Fair` for all weights, from lists with the same members.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

/-- The powers of the two weights in one term. -/
abbrev Term := Nat × Nat

/-- The value of a list of terms. -/
def amount (p : Nat × Nat) : List Term → Nat
  | [] => 0
  | e :: es => (p.1 + 1) ^ e.1 * (p.2 + 1) ^ e.2 + amount p es

/-- The terms of the ends of `t`, where an end has the terms `f`. -/
def terms {β : Type} (f : β → List Term) : Tr β → List Term
  | .leaf y => f y
  | .node _ l r => (terms f l).map (fun e => (e.1 + 1, e.2)) ++ (terms f r).map fun e => (e.1, e.2 + 1)

def times (a b : List Term) : List Term := a.flatMap fun e => b.map fun e' => (e.1 + e'.1, e.2 + e'.2)

section

variable {p : Nat × Nat} {a b : List Term}

theorem amount_append (p : Nat × Nat) (b : List Term) : ∀ a, amount p (a ++ b) = amount p a + amount p b
  | [] => (Nat.zero_add _).symm
  | _ :: a => (congrArg (_ + ·) (amount_append p b a)).trans (Nat.add_assoc ..).symm

theorem amount_shift (p : Nat × Nat) (e : Term) : ∀ b, amount p (b.map fun e' => (e.1 + e'.1, e.2 + e'.2)) =
    (p.1 + 1) ^ e.1 * (p.2 + 1) ^ e.2 * amount p b
  | [] => rfl
  | e' :: b => by
    show _ ^ (_ + _) * _ ^ (_ + _) + amount p (b.map _) = _ * (_ + amount p b)
    rw [amount_shift p e b, Nat.mul_add, Nat.pow_add, Nat.pow_add, Nat.mul_mul_mul_comm]

theorem amount_times (p : Nat × Nat) (b : List Term) : ∀ a, amount p (times a b) = amount p a * amount p b
  | [] => (Nat.zero_mul _).symm
  | e :: a => by
    show amount p (_ ++ times a b) = (_ + amount p a) * _
    rw [amount_append, amount_shift, amount_times p b a, Nat.add_mul]

/-- The list without its first `e`, if it has one. -/
def out (e : Term) : List Term → Option (List Term)
  | [] => none
  | x :: b => if x = e then some b else (out e b).map (x :: ·)

/-- The two lists have the same members, equally often. -/
def Members : List Term → List Term → Prop
  | [], b => b = []
  | e :: a, b => ∃ c ∈ out e b, Members a c

instance decMembers : ∀ a b, Decidable (Members a b)
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse nofun
  | e :: a, b => match h : out e b with
    | none => .isFalse fun ⟨_, m, _⟩ => by rw [h] at m; exact nomatch m
    | some c => match decMembers a c with
      | .isTrue t => .isTrue ⟨c, h, t⟩
      | .isFalse n => .isFalse fun ⟨c', m, t⟩ => by rw [h] at m; cases m; exact n t

theorem amount_out (p : Nat × Nat) {e : Term} : ∀ {b c : List Term}, out e b = some c →
    amount p b = (p.1 + 1) ^ e.1 * (p.2 + 1) ^ e.2 + amount p c
  | x :: b, c, h => by
    unfold out at h
    split at h
    · rename_i i
      cases h; cases i; rfl
    · obtain ⟨d, h', rfl⟩ := Option.map_eq_some_iff.mp h
      exact (congrArg (_ + ·) (amount_out p h')).trans (Nat.add_left_comm ..)

theorem amount_same (p : Nat × Nat) : ∀ {a b : List Term}, Members a b → amount p a = amount p b
  | [], _, h => by cases (show _ = [] from h); rfl
  | _ :: _, _, ⟨_, m, h⟩ => (congrArg (_ + ·) (amount_same p h)).trans (amount_out p m).symm

theorem amount_terms {β : Type} (p : Nat × Nat) (f : β → List Term) : ∀ t : Tr β,
    amount p (terms f t) = wsum (heavy p) (fun y => amount p (f y)) t
  | .leaf _ => rfl
  | .node _ l r => by
    show amount p (_ ++ _) = (p.1 + 1) * wsum _ _ l + (p.2 + 1) * wsum _ _ r
    rw [amount_append, ← amount_terms p f l, ← amount_terms p f r]
    have x := amount_shift p (1, 0) (terms f l)
    have y := amount_shift p (0, 1) (terms f r)
    simp only [Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.one_mul, Nat.zero_add, Nat.add_comm 1] at x y
    rw [x, y]

/-- An end that counts, or not. -/
def tick (c : Bool) : List Term := cond c [(0, 0)] []
theorem amount_tick (p : Nat × Nat) (c : Bool) : amount p (tick c) = cond c 1 0 := by cases c <;> rfl

theorem amount_size {β : Type} (p : Nat × Nat) (t : Tr β) : amount p (terms (fun _ => tick true) t) = wsize (heavy p) t :=
  amount_terms p _ t

variable {κ : Type} [DecidableEq κ]

theorem amount_marked (p : Nat × Nat) (q : Tr κ) (t : Tr (Tr κ)) :
    amount p (terms (fun u => tick (decide (u = q))) t) = marked (heavy p) q t :=
  (amount_terms p _ t).trans (wsum_congr fun u _ => by
    rw [amount_tick]
    by_cases e : u = q
    · rw [decide_eq_true e, ite_eq_left e]; rfl
    · rw [decide_eq_false e, ite_eq_right e]; rfl)

/-- The two sides, without a difference, have the same terms. -/
def Evened (X D : Tr (Tr κ)) (q : Tr κ) : Prop :=
  let size := fun t : Tr (Tr κ) => terms (fun _ => tick true) t
  let mark := fun t : Tr (Tr κ) => terms (fun u => tick (decide (u = q))) t
  Members (times (mark X) (size D) ++ times (mark D) (size D)) (times (mark D) (size X) ++ mark X)
instance {X D : Tr (Tr κ)} {q : Tr κ} : Decidable (Evened X D q) := inferInstanceAs (Decidable (Members _ _))

/-- **A finite check for all weights.** -/
theorem balanced_of {X D : Tr (Tr κ)}
    (h : Members (terms (fun _ => tick true) (X.bind id)) (terms (fun _ => tick true) (D.bind id)))
    (h' : ∀ q ∈ leafs X ++ leafs D, 2 ≤ q.size → Evened X D q) : Balanced X D where
  same p := by rw [← amount_size, ← amount_size]; exact amount_same p h
  even q w p := by
    by_cases m : q ∈ leafs X ++ leafs D
    · have e := amount_same p (h' q m w)
      simp only [amount_append, amount_times, amount_size, amount_marked] at e
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
      omega
    · have z : ∀ t, (∀ u, t.Mem u → u ∈ leafs X ++ leafs D) → marked (heavy p) q t = 0 := fun t k =>
        wsum_zero fun u hu => ite_eq_right fun (e : u = q) => m (e ▸ k u hu)
      rw [z X fun u hu => List.mem_append_left _ (mem_leafs hu), z D fun u hu => List.mem_append_right _ (mem_leafs hu),
        Nat.zero_mul, Nat.zero_mul]

variable {S : Type} {W : World S} {s : S}

/-- The ends with each value of `x₁` have the same terms whether it is read first or second. -/
def FairAll (W : World S) (s : S) : Prop := ∀ v : Bool,
  Members (terms (fun t => terms (fun z => tick (z.1 == v)) (W.ask false t.2)) (W.ask true s))
    (terms (fun z => tick (z.1 == v)) (W.ask false s))
instance : Decidable (FairAll W s) := inferInstanceAs (Decidable (∀ _, Members _ _))

/-- **`Fair` for all weights.** -/
theorem fair_of (h : FairAll W s) (p : Nat × Nat) : Fair W s (heavy p) := fun v => by
  have e := amount_same p (h v)
  rw [amount_terms, amount_terms] at e
  have one : ∀ t : Tr (Bool × S), wsum (heavy p) (fun z => amount p (tick (z.1 == v))) t =
      wsum (heavy p) (fun z => cond (z.1 == v) 1 0) t := fun t => wsum_congr fun z _ => amount_tick p _
  rw [one] at e
  refine Eq.trans (wsum_congr fun t _ => ?_) e
  rw [amount_terms, one]

/-- `Late`, decided. -/
theorem late_of (h : ¬ Knows W true s) (h' : ∀ t ∈ leafs (W.ask false s), Knows W true t.2) : Late W s :=
  ⟨h, fun t m => h' t (mem_leafs m)⟩

end

end Cleap.Trace.Obs.FieldsEnv.Nine
