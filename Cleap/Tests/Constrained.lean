import Cleap.Tests.OpenAnswer
import KicsLean.Constrained
open Cleap.Std (N)

/-!
# Cleap.Tests.Constrained: atoms on a query's answers (step C1, C1.4)

doc/TASK-C1.md, T9–T12; `KicsLean/Constrained.lean`.

* **T9** is `KicsLean.Linear.coversC_bridge_iff` (coverage with atoms is the search's, for every
  solver) and `Refining.bridge_complete`; here it is instantiated.
* **T10** a free `x` with the atom `x = y + 1`: coverage is the positive numbers, as R1's
  `positive` reaches by binding.
* **T11** `q` (`add x y =:= 2 &> x`) with the atom `x ≥ 1`: the answer `0` is dropped by a checked
  closure; `1` and `2` are witnessed; coverage is `{1, 2}`.
* **Witness regressions** (doc/REVIEW-39-53.md §2): `positive` with `x = 0` and an alias with
  `x = 0, y = 1` have store models but no solution: store models only, `undecided`. A positive control is
  witnessed, and `witnessed_sound` gives it an instance.
* **T12** solver fuel 0: all three answers kept and unresolved, `undecided` set, not exhaustive.

The solver is an untrusted test solver (`boxSolver`): it looks for a model in a small box, then
for a closure from two atoms. Nothing it says is trusted.
-/

namespace Cleap.Tests.Constrained

open Cleap.Tests
open KicsLean (Valuation Coherent Instance)
open KicsLean.Tests.Milestone (num)
open KicsLean.Linear

/-! ## An untrusted test solver -/

/-- The number of variables a store mentions. -/
def width (Γ : List Atom) : Nat := Γ.foldr (fun a w => max a.lin.coeffs.length w) 0

/-- All vectors of length `n` with entries `0..b`. -/
def box (b : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => (List.range (b + 1)).flatMap fun (v : Nat) => (box b n).map fun t => (v : Int) :: t

/-- Candidate closures from two atoms. -/
def pairs (Γ : List Atom) : List Comb :=
  (List.range Γ.length).flatMap fun i => (List.range Γ.length).flatMap fun j =>
    [[(i, 1), (j, 1)], [(i, 1), (j, -1)], [(i, -1), (j, 1)]]

def boxSolver (Γ : List Atom) : Verdict :=
  match (box 3 (width Γ)).find? (checkModel Γ ·) with
  | some m => .model m
  | none => match (pairs Γ).find? (checkClose Γ ·) with
    | some c => .close c
    | none => .unknown

def xId : KicsLean.ID := .prog [0]
def yId : KicsLean.ID := .prog [1]

/-- `x ≥ 1`. -/
def xGe1 : Atom := .le ⟨[-1], 1⟩
/-- `x = y + 1`. -/
def xEq : Atom := .eq ⟨[1, -1], -1⟩

/-- A label without its refined map. -/
inductive Tag where
  | witnessed (m : List Int)
  | storeModel (m : List Int)
  | unresolved
  deriving DecidableEq, Repr

def labelTag : Label → Tag
  | .witnessed m _ => .witnessed m
  | .storeModel m => .storeModel m
  | .unresolved => .unresolved

/-- Ground values and labels of a constrained result. -/
def shown (r : CResult N.L) : List (Option Nat × Tag) :=
  r.answers.map fun c => (KicsLean.N.L.toNat? (N.L.toRef c.answer.value), labelTag c.label)

theorem ofVal_eq_n : ∀ k : Nat, N.L.ofVal k = n k
  | 0 => rfl
  | k + 1 => by
    show N.succ (N.L.ofVal k) = N.succ (n k)
    rw [ofVal_eq_n k]

/-- A reported value that is a ground numeral fixes every instance. -/
theorem instance_of_toNat {σ : Valuation} {t : N.L} {k : Nat} {v : N}
    (ht : KicsLean.N.L.toNat? t.toRef = some k) (hv : Instance σ t v) : v = n k := by
  have h1 := OpenAnswer.sem_value hv
  rw [KicsLean.Tests.Milestone.sem_of_toNat σ ht] at h1
  have h2 : k = N.L.toVal v := by injection h1
  rw [← N.L.ofVal_toVal v, ← h2, ofVal_eq_n]

theorem instance_of_toNat' (σ : Valuation) {t : N.L} {k : Nat}
    (ht : KicsLean.N.L.toNat? t.toRef = some k) : Instance σ t (n k) := by
  show (KicsLean.N.L.sem σ t.toRef).map N.L.ofVal = _
  rw [KicsLean.Tests.Milestone.sem_of_toNat σ ht]
  show KicsLean.Sem.value (N.L.ofVal k) = _
  rw [ofVal_eq_n]

/-! ## T11: `q` with `x ≥ 1` -/

/-- The constrained result of `q`. -/
def r11 (fuel : Nat) : CResult N.L :=
  bridge boxSolver fuel [xId, yId] [xGe1] (Constraints.q.R.run 8 KicsLean.Supply.root)
    (Constraints.q.R.search 8)

/-- `0` is dropped (closed); `1` and `2` are witnessed; exhaustive. -/
theorem t11_shown :
    shown (r11 1) = [(some 1, .witnessed [1, 1]), (some 2, .witnessed [2, 0])] ∧
    (r11 1).flags.exhaustive = true := by
  decide +kernel

/-- The search under it reports `0`, `1`, `2`. -/
theorem t11_base :
    ((Constraints.q.R.search 8).answers.map fun a => KicsLean.N.L.toNat? (N.L.toRef a.value)) =
      [some 0, some 1, some 2] := by
  decide +kernel

/-- Witness valuations: `x := a`, `y := b`. -/
def σab (a b : Nat) : Valuation :=
  KicsLean.Valuation.ofRoots fun p => if p = [0] then num a else if p = [1] then num b else .app 0 []

/-- Every kept answer is the numeral `1` or `2`. -/
theorem t11_kept : (r11 1).plain.all (fun a =>
    KicsLean.N.L.toNat? (N.L.toRef a.value) == some 1 ||
    KicsLean.N.L.toNat? (N.L.toRef a.value) == some 2) = true := by
  decide +kernel

/-- The kept answers, with witnesses: `x := 1, y := 1` and `x := 2, y := 0`. -/
theorem t11_witness :
    (r11 1).plain[0]?.map (fun a =>
        (KicsLean.satB (σab 1 1) a.map, KicsLean.N.L.toNat? (N.L.toRef a.value))) =
      some (true, some 1) ∧
    (r11 1).plain[1]?.map (fun a =>
        (KicsLean.satB (σab 2 0) a.map, KicsLean.N.L.toNat? (N.L.toRef a.value))) =
      some (true, some 2) := by
  decide +kernel

theorem σab_coherent (a b : Nat) : Coherent (σab a b) := KicsLean.Valuation.ofRoots_coherent _

theorem σab_natAt (a b : Nat) : NatAt (σab a b) [xId, yId] := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · show (KicsLean.N.L.decode (num a)).isSome = true
    rw [KicsLean.N.L.decode_num]; rfl
  rcases List.mem_cons.mp hi with rfl | hi
  · show (KicsLean.N.L.decode (num b)).isSome = true
    rw [KicsLean.N.L.decode_num]; rfl
  cases hi

theorem envAt_σab_x (a b : Nat) : envAt (σab a b) [xId, yId] 0 = (a : Int) := by
  show (((KicsLean.N.L.decode (num a)).getD 0 : Nat) : Int) = _
  rw [KicsLean.N.L.decode_num]; rfl

theorem envAt_σab_y (a b : Nat) : envAt (σab a b) [xId, yId] 1 = (b : Int) := by
  show (((KicsLean.N.L.decode (num b)).getD 0 : Nat) : Int) = _
  rw [KicsLean.N.L.decode_num]; rfl

/-- A kept answer at position `j` with a witness covers its numeral. -/
theorem covers_at {vars : List KicsLean.ID} {Γ : List Atom} {L : List (KicsLean.Answer N.L)}
    {j k : Nat} {σ : Valuation}
    (h : L[j]?.map (fun a => (KicsLean.satB σ a.map, KicsLean.N.L.toNat? (N.L.toRef a.value))) =
      some (true, some k))
    (hσ : Coherent σ) (hN : NatAt σ vars) (hΓ : Models (envAt σ vars) Γ) :
    CoversC vars Γ L (n k) := by
  cases hj : L[j]? with
  | none => rw [hj] at h; cases h
  | some a =>
    rw [hj] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨a, List.mem_of_getElem? hj, σ, hσ, (KicsLean.satB_iff σ a.map).mp h.1,
      instance_of_toNat' σ h.2, hN, hΓ⟩

theorem xGe1_holds (a b : Nat) (ha : 1 ≤ a) : Models (envAt (σab a b) [xId, yId]) [xGe1] := by
  refine Models.singleton.mpr ?_
  show -1 * envAt (σab a b) [xId, yId] 0 + 0 + 1 ≤ 0
  rw [envAt_σab_x]; omega

/-- **T11.** Coverage with `x ≥ 1` is `{1, 2}`. -/
theorem t11_covers (v : N) :
    CoversC [xId, yId] [xGe1] (r11 1).plain v ↔ v = n 1 ∨ v = n 2 := by
  constructor
  · rintro ⟨a, ha, σ, _, _, hI, _, _⟩
    have := List.all_eq_true.mp t11_kept a ha
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact Or.inl (instance_of_toNat h hI)
    · exact Or.inr (instance_of_toNat h hI)
  · rintro (rfl | rfl)
    · exact covers_at t11_witness.1 (σab_coherent 1 1) (σab_natAt 1 1) (xGe1_holds 1 1 (by decide))
    · exact covers_at t11_witness.2 (σab_coherent 2 0) (σab_natAt 2 0) (xGe1_holds 2 0 (by decide))

/-! ## T12: no solver fuel -/

/-- With solver fuel 0 nothing is dropped, every answer is unresolved, `undecided` is set and the
result is not exhaustive (no absence claim). With fuel 1 the same query is exhaustive (T11). -/
theorem t12 :
    shown (r11 0) = [(some 0, .unresolved), (some 1, .unresolved), (some 2, .unresolved)] ∧
    (r11 0).flags.undecided = true ∧ (r11 0).flags.exhaustive = false := by
  decide +kernel

/-! ## T10: a free `x` with `x = y + 1` -/

/-- A free variable, unconstrained by the program. -/
@[logic] def freeX : N := let x : N := free; x

def r10 : CResult N.L :=
  bridge boxSolver 1 [xId, yId] [xEq] (freeX.R.run 4 KicsLean.Supply.root) (freeX.R.search 4)

/-- Is a reference term the hole `x`? -/
def isHoleX : KicsLean.N.L → Bool
  | .hole i => i == xId
  | _ => false

theorem isHoleX_eq : ∀ {t : KicsLean.N.L}, isHoleX t = true → t = .hole xId
  | .hole i, h => by
    simp only [isHoleX, beq_iff_eq] at h
    rw [h]
  | .zero, h | .succ _, h | .choice .., h | .fail, h | .guard .., h | .cut, h => by cases h

/-- One answer, the open hole `x` with an empty map, witnessed with the model `x = 1, y = 0`. -/
theorem t10_shape :
    (r10.plain.all fun a => a.map.isEmpty && isHoleX (N.L.toRef a.value)) = true ∧
    r10.plain.length = 1 ∧ (r10.answers.map (fun c => labelTag c.label)) = [.witnessed [1, 0]] ∧
    r10.flags.exhaustive = true := by
  decide +kernel

/-- **T10.** The atoms give what binding gives in R1's `positive`: the positive numbers. -/
theorem t10_covers (v : N) :
    CoversC [xId, yId] [xEq] r10.plain v ↔ ∃ m, v = N.succ m := by
  constructor
  · rintro ⟨a, ha, σ, _, _, hI, hN, hΓ⟩
    have hs := List.all_eq_true.mp t10_shape.1 a ha
    simp only [Bool.and_eq_true] at hs
    have hv := OpenAnswer.sem_value hI
    rw [isHoleX_eq hs.2] at hv
    have hx : KicsLean.N.L.decode (σ xId) = some (N.L.toVal v) := by
      change KicsLean.Sem.ofOption (KicsLean.N.L.decode (σ xId)) = _ at hv
      cases hd : KicsLean.N.L.decode (σ xId) with
      | none => rw [hd] at hv; cases hv
      | some w => rw [hd] at hv; injection hv with hv; rw [hv]
    cases hy : KicsLean.N.L.decode (σ yId) with
    | none =>
      have := hN yId (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hy] at this; cases this
    | some w =>
      have h := Models.singleton.mp hΓ
      change 1 * envAt σ [xId, yId] 0 + (-1 * envAt σ [xId, yId] 1 + 0) + -1 = 0 at h
      have e0 : envAt σ [xId, yId] 0 = ((N.L.toVal v : Nat) : Int) := by
        show (((KicsLean.N.L.decode (σ xId)).getD 0 : Nat) : Int) = _
        rw [hx]; rfl
      have e1 : envAt σ [xId, yId] 1 = (w : Int) := by
        show (((KicsLean.N.L.decode (σ yId)).getD 0 : Nat) : Int) = _
        rw [hy]; rfl
      rw [e0, e1] at h
      have hw : N.L.toVal v = w + 1 := by omega
      refine ⟨N.L.ofVal w, ?_⟩
      rw [← N.L.ofVal_toVal v, hw]
      rfl
  · rintro ⟨m, rfl⟩
    have hlen := t10_shape.2.1
    cases h0 : r10.plain[0]? with
    | none =>
      rw [List.getElem?_eq_none_iff, hlen] at h0
      exact absurd h0 (by decide)
    | some a =>
      have ha := List.mem_of_getElem? h0
      have hs := List.all_eq_true.mp t10_shape.1 a ha
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
      refine ⟨a, ha, OpenAnswer.σP m, OpenAnswer.σP_coherent m, ?_, ?_, ?_, ?_⟩
      · rw [hs.1]; intro e he; cases he
      · show (KicsLean.N.L.sem _ (N.L.toRef a.value)).map N.L.ofVal = _
        rw [isHoleX_eq hs.2]
        show (KicsLean.Sem.ofOption (KicsLean.N.L.decode (num (N.L.toVal m + 1)))).map N.L.ofVal = _
        rw [KicsLean.N.L.decode_num]
        show KicsLean.Sem.value (N.succ (N.L.ofVal (N.L.toVal m))) = _
        rw [N.L.ofVal_toVal]
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · show (KicsLean.N.L.decode (num (N.L.toVal m + 1))).isSome = true
          rw [KicsLean.N.L.decode_num]; rfl
        rcases List.mem_cons.mp hi with rfl | hi
        · show (KicsLean.N.L.decode (num (N.L.toVal m))).isSome = true
          rw [KicsLean.N.L.decode_num]; rfl
        cases hi
      · refine Models.singleton.mpr ?_
        show 1 * envAt (OpenAnswer.σP m) [xId, yId] 0 +
          (-1 * envAt (OpenAnswer.σP m) [xId, yId] 1 + 0) + -1 = 0
        have e0 : envAt (OpenAnswer.σP m) [xId, yId] 0 = ((N.L.toVal m + 1 : Nat) : Int) := by
          show (((KicsLean.N.L.decode (num (N.L.toVal m + 1))).getD 0 : Nat) : Int) = _
          rw [KicsLean.N.L.decode_num]; rfl
        have e1 : envAt (OpenAnswer.σP m) [xId, yId] 1 = ((N.L.toVal m : Nat) : Int) := by
          show (((KicsLean.N.L.decode (num (N.L.toVal m))).getD 0 : Nat) : Int) = _
          rw [KicsLean.N.L.decode_num]; rfl
        rw [e0, e1]; omega

/-! ## Witness regressions (doc/REVIEW-39-53.md §2) -/

/-- `x = 0`. -/
def xZero : Atom := .eq ⟨[1], 0⟩

/-- `positive` (`x =:= succ y &> x`) with `x = 0`: the relaxed store `{x = 0, x ≥ 0, y ≥ 0}` has
the model `[0, 0]`, but no valuation satisfies the map and `x = 0`. A store model, not witnessed, and
the result is undecided. (Before the fix it was labelled confirmed with `undecided` clear.) -/
theorem positive_x0 :
    shown (bridge boxSolver 1 [xId, yId] [xZero] (OpenAnswer.positive.R.run 1 KicsLean.Supply.root)
        (OpenAnswer.positive.R.search 1)) = [(none, .storeModel [0, 0])] ∧
    (bridge boxSolver 1 [xId, yId] [xZero] (OpenAnswer.positive.R.run 1 KicsLean.Supply.root)
        (OpenAnswer.positive.R.search 1)).flags.undecided = true := by
  decide +kernel

/-- A natural whose term has constructor `succ` is not zero. -/
theorem decode_succ_ne {g : KicsLean.GTerm} (h : g.ctorIs 1 1 = true)
    (hs : (KicsLean.N.L.decode g).isSome = true) : (KicsLean.N.L.decode g).getD 0 ≠ 0 := by
  match g, h with
  | .app 1 [g'], _ =>
    simp only [KicsLean.N.L.decode] at hs ⊢
    cases hd : KicsLean.N.L.decode g' with
    | none => rw [hd] at hs; cases hs
    | some n => simp only [Option.map_some, Option.getD_some]; exact Nat.succ_ne_zero n

/-- **R0 (TASK-C1b), for every solver and solver fuel.** `positive` with `x = 0` is never labelled
witnessed: a witness would give, by `witnessed_sound`, one valuation with `x = succ y` and
`x = 0`. -/
theorem positive_x0_never (solver : List Atom → Verdict) (fuel : Nat) :
    ∀ c ∈ (bridge solver fuel [xId, yId] [xZero] (OpenAnswer.positive.R.run 1 KicsLean.Supply.root)
        (OpenAnswer.positive.R.search 1)).answers, c.label.isWitnessed = false := by
  intro c hc
  cases hl : c.label with
  | storeModel m => rfl
  | unresolved => rfl
  | witnessed m D' =>
    exfalso
    obtain ⟨_, a, ha, σ, _, hD, _, hN, hΓ⟩ := KicsLean.Linear.Refining.witnessed_sound (β := N)
      OpenAnswer.positive.R OpenAnswer.positive_good 1 KicsLean.defaultBudget solver fuel
      [xId, yId] [xZero] hc hl
    rw [List.mem_singleton] at ha
    subst ha
    have hmem := mem_bridge solver fuel [xId, yId] [xZero] _ hc
    have hmaps : (OpenAnswer.positive.R.search 1).answers.map (·.map) =
        [[(.arg 0 xId, .alias yId), (xId, .ctor 1 1)]] := by decide +kernel
    have hmap : c.answer.map = [(.arg 0 xId, .alias yId), (xId, .ctor 1 1)] := by
      have := List.mem_map_of_mem (f := (·.map)) hmem
      rw [hmaps, List.mem_singleton] at this
      exact this
    have hx : (σ xId).ctorIs 1 1 = true := hD (xId, .ctor 1 1) (by rw [hmap]; simp)
    have h0 := Models.singleton.mp hΓ
    simp only [xZero, Atom.holds, Lin.eval, dot, envAt] at h0
    have e : ([xId, yId][0]?.bind fun i => KicsLean.N.L.decode (σ i)) =
        KicsLean.N.L.decode (σ xId) := rfl
    rw [e] at h0
    exact decode_succ_ne hx (hN xId (by simp)) (by omega)

/-- An alias: `x =:= y &> x`. -/
@[logic] def same : N := let x : N := free; let y : N := free; (x =:= y) &> x

/-- `x = 0`, `y = 1`. -/
def x0y1 : List Atom := [.eq ⟨[1], 0⟩, .eq ⟨[0, 1], -1⟩]

/-- The alias with `x = 0, y = 1`: the store has the model `[0, 1]`; the map's alias rejects it. -/
theorem alias_x0y1 :
    shown (bridge boxSolver 1 [xId, yId] x0y1 (same.R.run 1 KicsLean.Supply.root)
        (same.R.search 1)) = [(none, .storeModel [0, 1])] ∧
    (bridge boxSolver 1 [xId, yId] x0y1 (same.R.run 1 KicsLean.Supply.root)
        (same.R.search 1)).flags.undecided = true := by
  decide +kernel

/-- `x = 2`, `y = 1`. -/
def x2y1 : List Atom := [.eq ⟨[1], -2⟩, .eq ⟨[0, 1], -1⟩]

def rPos : CResult N.L :=
  bridge boxSolver 1 [xId, yId] x2y1 (OpenAnswer.positive.R.run 1 KicsLean.Supply.root)
    (OpenAnswer.positive.R.search 1)

/-- The control: `positive` with `x = 2, y = 1` is witnessed, and the result is exhaustive. -/
theorem positive_x2y1 :
    shown rPos = [(none, .witnessed [2, 1])] ∧ rPos.flags.exhaustive = true := by
  decide +kernel

/-- The control's witnessed answer has a constrained instance, by `witnessed_sound`. -/
theorem positive_x2y1_covers : ∃ v : N, CoversC [xId, yId] x2y1 rPos.plain v := by
  cases h : rPos.answers with
  | nil => have := positive_x2y1.1; rw [shown, h] at this; cases this
  | cons c cs =>
    have hc : c ∈ rPos.answers := by rw [h]; exact List.mem_cons_self
    cases hl : c.label with
    | witnessed m D' =>
      obtain ⟨v, a, ha, hrest⟩ := KicsLean.Linear.Refining.witnessed_sound OpenAnswer.positive.R
        OpenAnswer.positive_good 1 KicsLean.defaultBudget boxSolver 1 [xId, yId] x2y1 hc hl
      rw [List.mem_singleton] at ha
      subst ha
      exact ⟨v, c.answer, List.mem_map.mpr ⟨c, hc, rfl⟩, hrest⟩
    | storeModel m =>
      have := positive_x2y1.1; rw [shown, h] at this
      simp only [List.map_cons, hl, labelTag, List.cons.injEq, Prod.mk.injEq] at this
      exact absurd this.1.2 (by intro h; cases h)
    | unresolved =>
      have := positive_x2y1.1; rw [shown, h] at this
      simp only [List.map_cons, hl, labelTag, List.cons.injEq, Prod.mk.injEq] at this
      exact absurd this.1.2 (by intro h; cases h)

/-! ## Relaxed-store halves of TASK-C1b T4 and T5 -/

/-- `x = 2`. -/
def xTwo : Atom := .eq ⟨[1], -2⟩

/-- **T4, relaxed store.** `positive` with `x = 2` alone: the box solver's first model `[2, 0]`
doesn't lift (the map says `x = y + 1`), so the answer stays a store model (W3), not dropped, and
the result is undecided. -/
theorem positive_x2_relaxed :
    shown (bridge boxSolver 1 [xId, yId] [xTwo] (OpenAnswer.positive.R.run 1 KicsLean.Supply.root)
        (OpenAnswer.positive.R.search 1)) = [(none, .storeModel [2, 0])] ∧
    (bridge boxSolver 1 [xId, yId] [xTwo] (OpenAnswer.positive.R.run 1 KicsLean.Supply.root)
        (OpenAnswer.positive.R.search 1)).flags.undecided = true := by
  decide +kernel

def rGe1 : CResult N.L :=
  bridge boxSolver 1 [xId, yId] [xGe1] (OpenAnswer.positive.R.run 1 KicsLean.Supply.root)
    (OpenAnswer.positive.R.search 1)

/-- **T5, relaxed store.** `positive` with `x ≥ 1`: the model `[1, 0]` lifts, so the answer is
witnessed. The kept answer is the search's answer with its own map, not the pinned one, and the
result keeps its atoms: one witness is not a description of every solution. -/
theorem positive_ge1 :
    shown rGe1 = [(none, .witnessed [1, 0])] ∧ rGe1.flags.exhaustive = true ∧
    rGe1.atoms = [xGe1] ∧ rGe1.vars = [xId, yId] ∧
    rGe1.plain.map (·.map) = (OpenAnswer.positive.R.search 1).answers.map (·.map) := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.Constrained.positive_x0_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms positive_x0_never

/-- info: 'Cleap.Tests.Constrained.t11_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t11_covers
/-- info: 'Cleap.Tests.Constrained.t10_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t10_covers
/-- info: 'Cleap.Tests.Constrained.t12' does not depend on any axioms -/
#guard_msgs in #print axioms t12
/-- info: 'Cleap.Tests.Constrained.positive_x2y1_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms positive_x2y1_covers

end Cleap.Tests.Constrained
