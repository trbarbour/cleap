import KicsLean.RigidProofs
import KicsLean.Equality
theorem CleapLibraryModule.KicsLean.SemLemmas.runtime : True := trivial

/-!
# KicsLean.SemLemmas: valuation-level adequacy of `add`, `ensure` and `=:=` (step 3i, I0, J3)

`add_adequate` (Proofs.lean) relates `add.L` to `Nat.add` under decision maps (`eval D`).
The end-to-end theorem of step 3i (doc/TASK-3i.md, T1) is stated with valuations
(`sem σ`), so it needs the same facts in that form. Each lemma has a **sound** half (a value
of the lifted call comes from values of its arguments) and a **complete** half (with enough
fuel, values of the arguments give the value of the call). Fuel is bounded by `need`, the
fuel along the branches `σ` takes (T2's A5).

* `add.L_sound`, `add.L_complete`: `add.L n x y` means `a + b`.
* `ensure.L_sound`, `ensure.L_complete`: `ensure.L n b x` means `x` when `b` means `true`.
* `N.L.narrow_complete`, `Bool.L.narrow_complete`: the complete half of J2's `narrow` law
  for `sem` (the sound half is `narrow_sound`, RigidProofs.lean).
* `unify_sound`, `unify_complete` (Peano): the guard of `x =:= y` holds exactly when the two
  operands mean equal numbers, from `N.L.unify_sem` (Equality.lean).
-/

namespace KicsLean

open NonDet (cut)

namespace N.L

variable {σ : Valuation}

/-! ## `narrow` (J2's shape law for `sem`, complete half)

The sound half is `narrow_sound` (RigidProofs.lean). -/

section Narrow

variable {R β : Type} [NonDet R] [Semantics R β] [SemTarget R β]

/-- **`narrow` law, complete half.** When the hole means `a`, narrowing it means what the
continuation means on a branch `t` that also means `a` and needs one unit of fuel less. -/
theorem narrow_complete (hσ : Coherent σ) {i : ID} {a : Nat} (hd : decode (σ i) = some a)
    (k : N.L → R) :
    ∃ t, sem σ t = .value a ∧ need σ t + 1 = need σ (.hole i) ∧
      Semantics.sem σ (narrow i k) = Semantics.sem σ (k t) := by
  show ∃ t, _ ∧ _ ∧ Semantics.sem σ (NonDet.choice i _ _ : R) = _
  rw [SemTarget.sem_choice]
  cases a with
  | zero =>
    have hg := decode_zero hd
    rw [choose_of (k := 0) (by rw [hg]; rfl) (by rw [hg]; rfl)]
    exact ⟨.zero, rfl, by simp [need, hd], rfl⟩
  | succ a =>
    obtain ⟨g, hg, hg'⟩ := decode_succ hd
    rw [choose_of (k := 1) (by rw [hg]; rfl) (by rw [hg]; rfl)]
    have hga : g = σ (.arg 0 i) := by
      have := hσ i 0 (by rw [hg]; simp)
      simpa [hg] using this
    subst hga
    refine ⟨.succ (.hole (i.child 0)), ?_, ?_, rfl⟩
    · simp [sem, ID.child, hg', Sem.ofOption, Sem.map]
    · simp [need, ID.child, hg', hd]

end Narrow

/-! ## `add` -/

theorem addG_sound (hσ : Coherent σ) {y : N.L} {k : N.L → N.L}
    (hk : ∀ t v, sem σ (k t) = .value v →
      ∃ a b, sem σ t = .value a ∧ sem σ y = .value b ∧ v = a + b) :
    ∀ (x : N.L) {v : Nat}, sem σ (add.G y k x) = .value v →
      ∃ a b, sem σ x = .value a ∧ sem σ y = .value b ∧ v = a + b
  | .zero, _, h => ⟨0, _, rfl, h, by omega⟩
  | .succ x, v, h => by
    simp only [add.G, sem] at h
    cases hx : sem σ (add.G y k x) with
    | value w =>
      rw [hx] at h; cases h
      obtain ⟨a, b, ha, hb, rfl⟩ := addG_sound hσ hk x hx
      exact ⟨a + 1, b, by simp [sem, ha, Sem.map], hb, by simp only; omega⟩
    | fail => rw [hx] at h; cases h
    | cut => rw [hx] at h; cases h
  | .choice i ars alts, _, h => by
    simp only [add.G, sem] at h
    split at h
    · rename_i q hq
      obtain ⟨a, b, ha, hb, hv⟩ := addG_sound hσ hk (alts q) h
      exact ⟨a, b, by simp [sem, hq, ha], hb, hv⟩
    · cases h
  | .fail, _, h => by cases h
  | .hole i, _, h => by
    obtain ⟨t, ht, h⟩ := narrow_sound (R := N.L) hσ h
    obtain ⟨a, b, ha, hb, hv⟩ := hk t _ h
    exact ⟨a, b, ht a ha, hb, hv⟩
  | .guard g c x, _, h => by
    simp only [add.G, sem] at h
    replace h := Constraint.gate_value_if h
    split at h
    · rename_i hc
      obtain ⟨a, b, ha, hb, hv⟩ := addG_sound hσ hk x h
      exact ⟨a, b, by simp [sem, Constraint.gate_eq_of_holds hc, ha], hb, hv⟩
    · cases h
  | .cut, _, h => by cases h

/-- **J3, sound half, for `add`.** A value of `add.L n x y` is the sum of values of `x` and
`y`. -/
theorem add.L_sound (hσ : Coherent σ) :
    ∀ {n : Nat} {x y : N.L} {v : Nat}, sem σ (add.L n x y) = .value v →
      ∃ a b, sem σ x = .value a ∧ sem σ y = .value b ∧ v = a + b
  | 0, x, _, _, h => addG_sound hσ (fun _ _ h => by cases h) x h
  | n + 1, x, _, _, h => addG_sound hσ (fun _ _ h => add.L_sound hσ (n := n) h) x h

theorem addG_complete (hσ : Coherent σ) {M : Nat} {y : N.L} {b : Nat}
    (hy : sem σ y = .value b) {k : N.L → N.L}
    (hk : ∀ t a, sem σ t = .value a → need σ t + 1 ≤ M → sem σ (k t) = .value (a + b)) :
    ∀ (x : N.L) {a : Nat}, sem σ x = .value a → need σ x ≤ M →
      sem σ (add.G y k x) = .value (a + b)
  | .zero, _, h, _ => by cases h; simpa [add.G] using hy
  | .succ x, a, h, hn => by
    simp only [sem] at h
    cases hx : sem σ x with
    | value a' =>
      rw [hx] at h; cases h
      simp only [add.G, sem, addG_complete hσ hy hk x hx hn, Sem.map]
      congr 1; omega
    | fail => rw [hx] at h; cases h
    | cut => rw [hx] at h; cases h
  | .choice i ars alts, a, h, hn => by
    simp only [sem] at h
    split at h
    · rename_i q hq
      simp only [need, hq] at hn
      simp only [add.G, sem, hq]
      exact addG_complete hσ hy hk (alts q) h hn
    · cases h
  | .fail, _, h, _ => by cases h
  | .hole i, a, h, hn => by
    simp only [sem] at h
    have hd : decode (σ i) = some a := by
      revert h; cases decode (σ i) <;> simp [Sem.ofOption]
    obtain ⟨t, ht, htn, hk'⟩ := narrow_complete (R := N.L) hσ hd k
    show Semantics.sem σ (narrow i k) = _
    rw [hk']
    exact hk t a ht (by omega)
  | .guard g c x, a, h, hn => by
    simp only [sem] at h
    replace h := Constraint.gate_value_if h
    split at h
    · rename_i hc
      simp only [add.G, sem, Constraint.gate_eq_of_holds hc]
      exact addG_complete hσ hy hk x h hn
    · cases h
  | .cut, _, h, _ => by cases h

/-- **J3, complete half, for `add`.** With fuel at least `need σ x`, values `a` of `x` and
`b` of `y` give the value `a + b` of `add.L n x y`. -/
theorem add.L_complete (hσ : Coherent σ) :
    ∀ {n : Nat} {x y : N.L} {a b : Nat}, sem σ x = .value a → sem σ y = .value b →
      need σ x ≤ n → sem σ (add.L n x y) = .value (a + b)
  | 0, x, _, _, _, hx, hy, hn =>
    addG_complete hσ (M := 0) hy (fun _ _ _ h => absurd h (by omega)) x hx hn
  | n + 1, x, _, _, _, hx, hy, hn =>
    addG_complete hσ (M := n + 1) hy
      (fun _ _ ht hn' => add.L_complete hσ (n := n) ht hy (by omega)) x hx hn

/-! ## `=:=` on Peano numbers -/

/-- The guard of `x =:= y` means `true` exactly when the operands mean equal numbers, and
fails otherwise; from `unify_sem`. -/
theorem unify_complete (hσ : Coherent σ) (s : Supply) {a b : N.L} {x y : Nat}
    (ha : sem σ a = .value x) (hb : sem σ b = .value y) :
    Bool.L.sem σ (unify s a b) = if x = y then .value Bool.true else .fail :=
  unify_sem hσ s a b ha hb

/-- A `true` value of `a =:= b` comes from operands with one common ground meaning. -/
theorem unify_sound (hσ : Coherent σ) (s : Supply) {a b : N.L}
    (h : Bool.L.sem σ (unify s a b) = .value Bool.true) :
    ∃ g, gsem σ a = .value g ∧ gsem σ b = .value g :=
  (unify_true_iff hσ s a b).mp h

end N.L

/-! ## `ensure` -/

namespace Bool.L

variable {σ : Valuation} {R β : Type} [NonDet R] [Semantics R β] [SemTarget R β]

/-- **`narrow` law, complete half.** When the hole means `c`, narrowing it means what the
continuation means on the branch for `c`, which needs no fuel. -/
theorem narrow_complete {i : ID} {c : Bool} (hd : decode (σ i) = some c) (k : Bool.L → R) :
    ∃ t, sem σ t = .value c ∧ need σ t + 1 = need σ (.hole i) ∧
      Semantics.sem σ (narrow i k) = Semantics.sem σ (k t) := by
  show ∃ t, _ ∧ _ ∧ Semantics.sem σ (NonDet.choice i _ _ : R) = _
  rw [SemTarget.sem_choice]
  have hg : σ i = .app (if c then 1 else 0) [] := by
    revert hd
    cases σ i with
    | app j as =>
      match j, as with
      | 0, [] => cases c <;> simp [decode]
      | 1, [] => cases c <;> simp [decode]
      | 0, _ :: _ => simp [decode]
      | 1, _ :: _ => simp [decode]
      | _ + 2, _ => simp [decode]
  cases c with
  | false =>
    rw [choose_of (k := 0) (by rw [hg]; rfl) (by rw [hg]; rfl)]
    exact ⟨.false, rfl, rfl, rfl⟩
  | true =>
    rw [choose_of (k := 1) (by rw [hg]; rfl) (by rw [hg]; rfl)]
    exact ⟨.true, rfl, rfl, rfl⟩

theorem ensureG_sound {x : R} {k : Bool.L → R}
    (hk : ∀ t v, Semantics.sem σ (k t) = .value v →
      sem σ t = .value Bool.true ∧ Semantics.sem σ x = .value v) :
    ∀ (b : Bool.L) {v : β}, Semantics.sem σ (ensure.G x k b) = .value v →
      sem σ b = .value Bool.true ∧ Semantics.sem σ x = .value v
  | .false, _, h => absurd h sem_fail_ne
  | .true, _, h => ⟨rfl, h⟩
  | .choice i ars alts, _, h => by
    obtain ⟨q, hq, h⟩ := sem_choice_value h
    obtain ⟨hb, hx⟩ := ensureG_sound hk (alts q) h
    exact ⟨by simp [sem, hq, hb], hx⟩
  | .fail, _, h => absurd h sem_fail_ne
  | .hole i, _, h => by
    obtain ⟨t, ht, h⟩ := narrow_sound h
    obtain ⟨hb, hx⟩ := hk t _ h
    exact ⟨ht _ hb, hx⟩
  | .guard g c b, _, h => by
    obtain ⟨hc, h⟩ := sem_guard_value h
    obtain ⟨hb, hx⟩ := ensureG_sound hk b h
    exact ⟨by simp [sem, Constraint.gate_eq_of_holds hc, hb], hx⟩
  | .cut, _, h => absurd h sem_cut_ne

/-- **J3, sound half, for `ensure`.** A value of `ensure.L n b x` is a value of `x`, with
`b` meaning `true`. -/
theorem ensure.L_sound :
    ∀ {n : Nat} {b : Bool.L} {x : R} {v : β}, Semantics.sem σ (ensure.L n b x) = .value v →
      sem σ b = .value Bool.true ∧ Semantics.sem σ x = .value v
  | 0, b, _, _, h => ensureG_sound (fun _ _ h => absurd h sem_cut_ne) b h
  | n + 1, b, _, _, h => ensureG_sound (fun _ _ h => ensure.L_sound (n := n) h) b h

theorem ensureG_complete {M : Nat} {x : R} {k : Bool.L → R}
    (hk : ∀ t, sem σ t = .value Bool.true → need σ t + 1 ≤ M →
      Semantics.sem σ (k t) = Semantics.sem σ x) :
    ∀ (b : Bool.L), sem σ b = .value Bool.true → need σ b ≤ M →
      Semantics.sem σ (ensure.G x k b) = Semantics.sem σ x
  | .false, h, _ => by cases h
  | .true, _, _ => rfl
  | .choice i ars alts, h, hn => by
    simp only [sem] at h
    split at h
    · rename_i q hq
      simp only [need, hq] at hn
      show Semantics.sem σ (NonDet.choice i ars _) = _
      rw [SemTarget.sem_choice, hq]
      exact ensureG_complete hk (alts q) h hn
    · cases h
  | .fail, h, _ => by cases h
  | .hole i, h, hn => by
    simp only [sem] at h
    have hd : decode (σ i) = some Bool.true := by
      revert h; cases decode (σ i) <;> simp [Sem.ofOption]
    obtain ⟨t, ht, htn, hk'⟩ := narrow_complete hd k
    show Semantics.sem σ (narrow i k) = _
    rw [hk']
    exact hk t ht (by omega)
  | .guard g c b, h, hn => by
    simp only [sem] at h
    replace h := Constraint.gate_value_if h
    split at h
    · rename_i hc
      show Semantics.sem σ (NonDet.guard g c _) = _
      rw [SemTarget.sem_guard, Constraint.gate_eq_of_holds hc]
      exact ensureG_complete hk b h hn
    · cases h
  | .cut, h, _ => by cases h

/-- **J3, complete half, for `ensure`.** With fuel at least `need σ b`, `b` meaning `true`
makes `ensure.L n b x` mean what `x` means. -/
theorem ensure.L_complete :
    ∀ {n : Nat} {b : Bool.L} {x : R}, sem σ b = .value Bool.true → need σ b ≤ n →
      Semantics.sem σ (ensure.L n b x) = Semantics.sem σ x
  | 0, b, _, h, hn => ensureG_complete (M := 0) (fun _ _ h => absurd h (by omega)) b h hn
  | n + 1, b, _, h, hn =>
    ensureG_complete (M := n + 1) (fun _ ht hn' => ensure.L_complete (n := n) ht (by omega)) b h hn

end Bool.L

end KicsLean
