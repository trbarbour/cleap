import KicsLean.SemLemmas
theorem CleapLibraryModule.KicsLean.Cost.runtime : True := trivial

/-!
# KicsLean.Cost: what addition costs, in inspections, fuel and nodes (step F1, F1.4)

doc/TASK-F1.md, K9, T8; doc/ADOPTION.md F1 ("a bound on abstract inspections for forward
addition, related to actual recursion fuel").

Lean cannot count the steps of a definition, so the logical work of forward addition is
measured on a **ticked twin**, `addT`, that returns the sum together with the number of times
it inspected its first argument (K9). Fuel is never reported as cost: it is narrowing depth.

* **C1** `addT_fst`: the twin computes addition.
* **C2** `addT_snd`: forward addition inspects its first argument `a + 1` times.
* **C3** `add.L_ofNat` (ground mode): with a ground first argument, `add.L` needs **no** fuel:
  at every fuel, including 0, it is the numeral of the sum. The `a + 1` inspections are
  structural recursion, not narrowing.
* **C4** `add.L_hole_iff` (narrowing mode): with a hole meaning `a` as first argument, the
  lifted addition has a value **exactly** when the fuel is at least `a + 1`, one narrowing per
  inspection. The necessity half is `add.L_need`: any value needs fuel `≥ need σ x`.
* **C5** `need_le_inspections`: `need σ x ≤` the inspections of the value of `x`, with equality
  when `x` is a hole (every inspection a narrowing) and `0` when it is ground.
* The node counts of the search (C6) and the replay bound of the fair schedule
  (`fairStages_nodes_le`, `KicsLean.FairSound`... see `Cleap/Tests/Cost.lean`).
-/

namespace KicsLean

/-! ## The ticked twin -/

/-- Forward addition on Peano numbers (as `Nat`), with the number of inspections of the first
argument. -/
def addT : Nat → Nat → Nat × Nat
  | 0, b => (b, 1)
  | a + 1, b => ((addT a b).1 + 1, (addT a b).2 + 1)

/-- **C1.** The twin computes addition. -/
theorem addT_fst : ∀ a b, (addT a b).1 = a + b
  | 0, b => by simp [addT]
  | a + 1, b => by simp only [addT, addT_fst a b]; omega

/-- **C2.** Forward addition inspects its first argument `a + 1` times. -/
theorem addT_snd : ∀ a b, (addT a b).2 = a + 1
  | 0, _ => rfl
  | a + 1, b => by simp only [addT, addT_snd a b]

namespace N.L

open NonDet (cut)

variable {σ : Valuation}

/-! ## Ground mode -/

theorem addG_ofNat (y : N.L) (k : N.L → N.L) :
    ∀ a, add.G y k (N.L.ofNat a) = (fun t => (List.replicate a ()).foldr (fun _ s => .succ s) t) y
  | 0 => rfl
  | a + 1 => by simp [N.L.ofNat, add.G, addG_ofNat y k a, List.replicate_succ]

theorem foldr_succ_ofNat (b : Nat) : ∀ a,
    (List.replicate a ()).foldr (fun _ s => N.L.succ s) (N.L.ofNat b) = N.L.ofNat (a + b)
  | 0 => by simp
  | a + 1 => by
    simp only [List.replicate_succ, List.foldr_cons, foldr_succ_ofNat b a]
    rw [show a + 1 + b = (a + b) + 1 by omega]; rfl

/-- **C3, ground mode.** With ground arguments, `add.L` is the numeral of the sum at every
fuel, 0 included: no narrowing, so no fuel. -/
theorem add.L_ofNat (a b : Nat) : ∀ n, add.L n (N.L.ofNat a) (N.L.ofNat b) = N.L.ofNat (a + b)
  | 0 => by simp [add.L, addG_ofNat, foldr_succ_ofNat]
  | _ + 1 => by simp [add.L, addG_ofNat, foldr_succ_ofNat]

/-! ## Narrowing mode: fuel is necessary -/

theorem addG_need {M : Nat} (hσ : Coherent σ) {y : N.L} {k : N.L → N.L}
    (hk : ∀ t v, sem σ (k t) = .value v → need σ t + 1 ≤ M) :
    ∀ (x : N.L) {v : Nat}, sem σ (add.G y k x) = .value v → need σ x ≤ M
  | .zero, _, _ => by simp [need]
  | .succ x, v, h => by
    simp only [add.G, sem] at h
    cases hx : sem σ (add.G y k x) with
    | value w => exact addG_need hσ hk x hx
    | fail => rw [hx] at h; cases h
    | cut => rw [hx] at h; cases h
  | .choice i ars alts, _, h => by
    simp only [add.G, sem] at h
    split at h
    · rename_i q hq
      simp only [need, hq]
      exact addG_need hσ hk (alts q) h
    · cases h
  | .fail, _, h => by cases h
  | .hole i, v, h => by
    cases hd : decode (σ i) with
    | none => simp [need, hd]
    | some a =>
      obtain ⟨t, _, htn, hk'⟩ := narrow_complete (R := N.L) hσ hd k
      have h' : sem σ (k t) = .value v := by
        show Semantics.sem σ (k t) = _
        rw [← hk']; exact h
      have := hk t v h'
      omega
  | .guard g c x, _, h => by
    simp only [add.G, sem] at h
    replace h := Constraint.gate_value_if h
    split at h
    · simp only [need]; exact addG_need hσ hk x h
    · cases h
  | .cut, _, h => by cases h

/-- **C4, necessity.** A value of `add.L n x y` needs fuel at least `need σ x`: one unit per
narrowing of `x` along the branches `σ` takes. -/
theorem add.L_need (hσ : Coherent σ) :
    ∀ {n : Nat} {x y : N.L} {v : Nat}, sem σ (add.L n x y) = .value v → need σ x ≤ n
  | 0, x, _, _, h => addG_need (M := 0) hσ (fun _ _ h => by cases h) x h
  | n + 1, x, _, _, h =>
    addG_need (M := n + 1) hσ (fun _ _ h => Nat.succ_le_succ (add.L_need hσ (n := n) h)) x h

/-- **C4, narrowing mode.** With a hole meaning `a` as first argument and `y` meaning `b`, the
lifted addition means `a + b` exactly when the fuel is at least `a + 1`, and has no value
otherwise. -/
theorem add.L_hole_iff (hσ : Coherent σ) {i : ID} {a b : Nat} (hd : decode (σ i) = some a)
    {y : N.L} (hy : sem σ y = .value b) (n : Nat) :
    (sem σ (add.L n (.hole i) y) = .value (a + b) ↔ a + 1 ≤ n) ∧
      (n < a + 1 → ∀ v, sem σ (add.L n (.hole i) y) ≠ .value v) := by
  have hneed : need σ (.hole i) = a + 1 := by simp [need, hd]
  have hx : sem σ (.hole i) = .value a := by simp [sem, hd, Sem.ofOption]
  refine ⟨⟨fun h => hneed ▸ add.L_need hσ h, fun h => add.L_complete hσ hx hy (hneed ▸ h)⟩, ?_⟩
  intro hn v h
  have := add.L_need hσ h
  omega

/-! ## C5: fuel is at most the inspections -/

/-- **C5.** The fuel `add.L` needs on `x` is at most the inspections forward addition makes of
the value of `x`: equal for a hole, where every inspection narrows, and zero for a numeral. -/
theorem need_le_inspections {x : N.L} {a b : Nat} (hx : sem σ x = .value a) :
    need σ x ≤ (addT a b).2 := by
  rw [addT_snd]
  have : ∀ (x : N.L) {a : Nat}, sem σ x = .value a → need σ x ≤ a + 1 := by
    intro x
    induction x with
    | zero => intro _ _; simp [need]
    | succ x ih =>
      intro a h
      simp only [sem] at h
      cases hx : sem σ x with
      | value w =>
        rw [hx] at h; cases h
        simp only [need]; have := ih hx; omega
      | fail => rw [hx] at h; cases h
      | cut => rw [hx] at h; cases h
    | choice i ars alts ih =>
      intro a h
      simp only [sem] at h
      split at h
      · rename_i q hq; simp only [need, hq]; exact ih q h
      · cases h
    | fail => intro _ h; cases h
    | hole i =>
      intro a h
      simp only [sem] at h
      cases hd : decode (σ i) with
      | none => simp [need, hd]
      | some c =>
        rw [hd] at h; simp [Sem.ofOption] at h
        simp [need, hd, h]
    | guard g c x ih =>
      intro a h
      simp only [sem] at h
      replace h := Constraint.gate_value_if h
      split at h
      · simp only [need]; exact ih h
      · cases h
    | cut => intro _ h; cases h
  exact this x hx

theorem need_ofNat (σ : Valuation) : ∀ a, need σ (N.L.ofNat a) = 0
  | 0 => rfl
  | a + 1 => by simp [N.L.ofNat, need, need_ofNat σ a]

theorem need_hole {i : ID} {a : Nat} (hd : decode (σ i) = some a) :
    need σ (.hole i) = (addT a 0).2 := by
  simp [need, hd, addT_snd]

end N.L

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.N.L.add.L_hole_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms N.L.add.L_hole_iff

/-- info: 'KicsLean.N.L.add.L_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms N.L.add.L_ofNat

end KicsLean
