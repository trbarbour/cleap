import Cleap.Tests.OpenAnswer
import Cleap.Meta.Audit
open Cleap.Std (N)

/-!
# Cleap.Tests.SumTo: `x + y = k` for every target `k` (step R1, R1.3)

doc/TASK-R1.md, G1–G3; doc/REVIEW-24-36.md §1; doc/DESIGN.md L17, L19.

`sumTo k` has a parameter. Since step E1 (E1.4, T4) the generator emits its refining program
`sumTo.R : N → Refining N.L` (from `sumTo.L.mono`) and the goodness `sumTo.R.good`; G2 is
stated over them. Step R1 built both by hand; the hand goodness `R_good` stays as a regression
that the generated bundle has the meaning R1 proved.

* **G1** `sem_sumTo`: search-free success. For every `k` and every `a`, `b` with
  `add a b = k`, the valuation `x := a`, `y := b` gives the value `a` at every fuel
  `m ≥ a + 1`. The bound is the addition's demand on `x` (`need σ x = a + 1`, J3); the guard's
  demand is `0` (`KicsLean.N.L.need_unify`). `y` is never narrowed, so the bound doesn't depend
  on `b` or on `k`.
* **G2** `covers_iff`: for every `k` and every exhaustive run of `sumTo.R k`, coverage is exactly
  `{v | ∃ b, add v b = k}` (K4: G1 plus soundness, no enumeration of answers).
* **G3** `Milestone.answers_iff` (T1 of step 3i) re-derived for `k = two` from G1 and the
  soundness direction, with no run (`t1_searchFree`). The old proof stays as a regression.
* **O4**: `sumTo k` for `k = 0, 1, 3` by `decide +kernel`.
-/

namespace Cleap.Tests.SumTo

open Cleap.Tests
open KicsLean (Covers Valuation Coherent Instance)
open KicsLean.Tests.Milestone (num)
open Cleap.Tests.OpenAnswer (xId yId sem_eq sem_value approx_refl)

@[logic] def sumTo (k : N) : N :=
  let x : N := free
  let y : N := free
  (Constraints.add x y =:= k) &> x

/-- The reference reading of the generated query. -/
theorem toRef_sumTo (n : Nat) (s : KicsLean.Supply) (k : N.L) :
    (sumTo.L n s k).toRef = KicsLean.ensure.L n
      (KicsLean.unify (Cleap.Supply.site 2 s)
        (KicsLean.add.L n (.hole (Cleap.Supply.idAt 0 s)) (.hole (Cleap.Supply.idAt 1 s)))
        k.toRef)
      (.hole (Cleap.Supply.idAt 0 s)) := by
  simp only [sumTo.L, _root_.Bool.L.toRef_ofRef]
  rw [Milestone.toRef_hom.ensure_L, Milestone.unify_eq, Correspondence.toRef_add]
  rfl

/-- **T4.** The generated bundle is R1's hand-made one: `sumTo.L` at the embedded target. -/
theorem R_eq (k : N) :
    sumTo.R k = ⟨fun n s => sumTo.L n s (N.L.embed k),
      fun s h => sumTo.L.mono _ _ h s _ _ (approx_refl _)⟩ := rfl

/-- R1's goodness by hand, now over the generated bundle (regression for `sumTo.R.good`). -/
theorem R_good (k : N) (n : Nat) :
    KicsLean.Completes.Good ((sumTo.R k).run n KicsLean.Supply.root) := by
  show KicsLean.Completes.Good (sumTo.L n _ (N.L.embed k)).toRef
  rw [toRef_sumTo, N.L.embed_toRef]
  exact KicsLean.ensure.L_goodN n (KicsLean.N.L.unify_good _
    (KicsLean.add.L_good n (KicsLean.free_goodN _ _) (KicsLean.free_goodN _ _))
    (KicsLean.ofNat_good _ _)) (KicsLean.free_goodN _ _)

/-! ## Arithmetic -/

theorem sem_ofNat (σ : Valuation) : ∀ k : Nat, KicsLean.N.L.sem σ (KicsLean.N.L.ofNat k) = .value k
  | 0 => rfl
  | k + 1 => by
    show KicsLean.Sem.map (· + 1) (KicsLean.N.L.sem σ (KicsLean.N.L.ofNat k)) = _
    rw [sem_ofNat σ k]; rfl

/-- Source arithmetic in reference numbers. -/
theorem toVal_add {a b k : N} (h : Correspondence.addS a b = k) :
    N.L.toVal a + N.L.toVal b = N.L.toVal k := by
  have h' : Correspondence.addS (N.L.ofVal (N.L.toVal a)) (N.L.ofVal (N.L.toVal b)) =
      N.L.ofVal (N.L.toVal k) := by
    rw [N.L.ofVal_toVal, N.L.ofVal_toVal, N.L.ofVal_toVal, h]
  rw [Correspondence.addS_ofVal] at h'
  have := congrArg N.L.toVal h'
  rwa [N.L.toVal_ofVal, N.L.toVal_ofVal] at this

/-! ## G1: search-free success -/

/-- The valuation `x := a`, `y := b`, coherent by construction (K5). -/
def σS (a b : N) : Valuation :=
  Valuation.ofRoots fun p =>
    if p = [0] then num (N.L.toVal a)
    else if p = [1] then num (N.L.toVal b) else .app 0 []

theorem σS_coherent (a b : N) : Coherent (σS a b) := Valuation.ofRoots_coherent _

/-- The fuel bound of G1: the addition's demand on `x`. -/
def m₀ (a : N) : Nat := N.L.toVal a + 1

/-- **G1.** For every target `k` and every solution `add a b = k`, the valuation `x := a`,
`y := b` gives `sumTo k` the value `a` at every fuel `m ≥ a + 1`. -/
theorem sem_sumTo {k a b : N} (h : Correspondence.addS a b = k) {m : Nat} (hm : m₀ a ≤ m) :
    KicsLean.Semantics.sem (σS a b) (sumTo.L m KicsLean.Supply.root (N.L.embed k)) =
      .value a := by
  have hab := toVal_add h
  have hx : KicsLean.N.L.sem (σS a b) (.hole xId) = .value (N.L.toVal a) := by
    show KicsLean.Sem.ofOption (KicsLean.N.L.decode (num (N.L.toVal a))) = _
    rw [KicsLean.N.L.decode_num]; rfl
  have hy : KicsLean.N.L.sem (σS a b) (.hole yId) = .value (N.L.toVal b) := by
    show KicsLean.Sem.ofOption (KicsLean.N.L.decode (num (N.L.toVal b))) = _
    rw [KicsLean.N.L.decode_num]; rfl
  have hneed : KicsLean.N.L.need (σS a b) (.hole xId) ≤ m := by
    show (match KicsLean.N.L.decode (num (N.L.toVal a)) with
      | some a => a + 1 | none => 0) ≤ m
    rw [KicsLean.N.L.decode_num]; exact hm
  have hadd := KicsLean.N.L.add.L_complete (σS_coherent a b) hx hy hneed
  have hu := KicsLean.N.L.unify_complete (σS_coherent a b)
    (Cleap.Supply.site 2 KicsLean.Supply.root) hadd (sem_ofNat _ (N.L.toVal k))
  rw [if_pos hab] at hu
  have he : KicsLean.N.L.sem (σS a b) (KicsLean.ensure.L m
      (KicsLean.unify (Cleap.Supply.site 2 KicsLean.Supply.root)
        (KicsLean.add.L m (.hole xId) (.hole yId)) (KicsLean.N.L.ofNat (N.L.toVal k)))
      (KicsLean.N.L.hole xId)) = KicsLean.N.L.sem (σS a b) (.hole xId) :=
    KicsLean.Bool.L.ensure.L_complete (R := KicsLean.N.L) (β := Nat) hu
      (by rw [KicsLean.N.L.need_unify]; exact Nat.zero_le _)
  rw [sem_eq, toRef_sumTo, N.L.embed_toRef]
  change KicsLean.Sem.map N.L.ofVal (KicsLean.N.L.sem (σS a b) (KicsLean.ensure.L m
      (KicsLean.unify (Cleap.Supply.site 2 KicsLean.Supply.root)
        (KicsLean.add.L m (.hole xId) (.hole yId)) (KicsLean.N.L.ofNat (N.L.toVal k)))
      (KicsLean.N.L.hole xId))) = _
  rw [he, hx]
  show KicsLean.Sem.value (N.L.ofVal (N.L.toVal a)) = _
  rw [N.L.ofVal_toVal]

/-! ## Soundness and G2 -/

/-- Every answer of `sumTo k` is the `x` of a solution of `add x y = k`. -/
theorem answers_sound {k v : N} (h : KicsLean.answersRaw (sumTo.R k).run v) :
    ∃ w, Correspondence.addS v w = k := by
  obtain ⟨n, σ, hσ, hv⟩ := h
  have hv' := sem_value hv
  change KicsLean.N.L.sem σ (sumTo.L n KicsLean.Supply.root (N.L.embed k)).toRef = _ at hv'
  rw [toRef_sumTo, N.L.embed_toRef] at hv'
  obtain ⟨hb, hx⟩ := KicsLean.Bool.L.ensure.L_sound (R := KicsLean.N.L) (β := Nat) hv'
  obtain ⟨g, hg₁, hg₂⟩ := KicsLean.N.L.unify_sound hσ _ hb
  have hsum : KicsLean.N.L.sem σ (KicsLean.add.L n (.hole xId) (.hole yId)) =
      .value (N.L.toVal k) := by
    rw [KicsLean.N.L.sem_eq_gsem, hg₁, ← hg₂, ← KicsLean.N.L.sem_eq_gsem, sem_ofNat]
  obtain ⟨a, b, ha, _, hab⟩ := KicsLean.N.L.add.L_sound hσ hsum
  have hx' : KicsLean.N.L.sem σ (.hole xId) = .value (N.L.toVal v) := hx
  rw [hx'] at ha
  cases ha
  refine ⟨N.L.ofVal b, ?_⟩
  rw [← N.L.ofVal_toVal v, Correspondence.addS_ofVal, ← hab, N.L.ofVal_toVal]

/-- The denotation of `sumTo k`, without search: the `x` of the solutions of `add x y = k`. -/
theorem answers_iff (k v : N) :
    KicsLean.answersRaw (sumTo.R k).run v ↔ ∃ w, Correspondence.addS v w = k := by
  constructor
  · exact answers_sound
  · rintro ⟨w, hw⟩
    exact ⟨m₀ v, σS v w, σS_coherent v w, sem_sumTo hw (Nat.le_refl _)⟩

/-- **G2.** For every target `k` and every run of `sumTo k` that reports exhaustive, the covered
values are exactly the `x` of the solutions of `add x y = k`. -/
theorem covers_iff (k : N) (rounds budget : Nat)
    (hex : ((sumTo.R k).search rounds budget).flags.exhaustive = true) (v : N) :
    Covers ((sumTo.R k).search rounds budget) v ↔ ∃ w, Correspondence.addS v w = k :=
  KicsLean.Refining.covers_iff (sumTo.R k) (sumTo.R.good k) rounds budget hex _
    (fun _ h => answers_sound h)
    (fun v ⟨w, hw⟩ => ⟨σS v w, m₀ v, σS_coherent v w, fun _ hm => sem_sumTo hw hm⟩) v

/-! ## G3: step 3i's T1 without a run -/

/-- `sumTwo` is `sumTo two` in the reference reading. -/
theorem toRef_sumTwo_eq (fuel : Nat) :
    (Milestone.sumTwo.L fuel KicsLean.Supply.root).toRef =
      (sumTo.L fuel KicsLean.Supply.root (N.L.embed (n 2))).toRef := by
  rw [Milestone.toRef_sumTwo, toRef_sumTo, N.L.embed_toRef]
  rfl

/-- **G3.** T1 of step 3i (`Milestone.answers_iff`), from G1 and the soundness direction
(`Milestone.answers_sound`), without the 8-round run, so without the scheduler's counts. -/
theorem t1_searchFree (v : N) :
    KicsLean.answersRaw Milestone.sumTwo.R.run v ↔ ∃ w, Correspondence.addS v w = Milestone.twoS := by
  constructor
  · intro h
    obtain ⟨a, b, hab, rfl⟩ := Milestone.answers_sound h
    refine ⟨N.L.ofVal b, ?_⟩
    rw [Correspondence.addS_ofVal, hab]; rfl
  · rintro ⟨w, hw⟩
    have hw' : Correspondence.addS v w = n 2 := hw
    refine ⟨m₀ v, σS v w, σS_coherent v w, ?_⟩
    have := sem_sumTo hw' (Nat.le_refl (m₀ v))
    rw [sem_eq] at this ⊢
    change KicsLean.Sem.map N.L.ofVal
      (KicsLean.N.L.sem (σS v w) (Milestone.sumTwo.L (m₀ v) KicsLean.Supply.root).toRef) = _
    rw [toRef_sumTwo_eq]
    exact this

/-! ## O4: concrete targets -/

/-- Ground values of a search result. -/
def values (r : KicsLean.SearchResult N.L) : List (Option Nat) :=
  r.answers.map fun a => Milestone.toNat? a.value

/-- **O4.** `sumTo 0`, `sumTo 1`, `sumTo 3`: exhaustive, with answers `{0}`, `{0, 1}`,
`{0, 1, 2, 3}`, in the order found. -/
theorem o4 :
    ((sumTo.R (n 0)).search 8).flags.exhaustive = true ∧ values ((sumTo.R (n 0)).search 8) = [some 0] ∧
    ((sumTo.R (n 1)).search 8).flags.exhaustive = true ∧
      values ((sumTo.R (n 1)).search 8) = [some 0, some 1] ∧
    ((sumTo.R (n 3)).search 8).flags.exhaustive = true ∧
      values ((sumTo.R (n 3)).search 8) = [some 0, some 1, some 2, some 3] := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.SumTo.sem_sumTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sem_sumTo

/-- info: 'Cleap.Tests.SumTo.covers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covers_iff

/-- info: 'Cleap.Tests.SumTo.answers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms answers_iff

/-- info: 'Cleap.Tests.SumTo.t1_searchFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t1_searchFree

/-- info: 'Cleap.Tests.SumTo.sumTo.R.good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumTo.R.good

/-- info: 'Cleap.Tests.SumTo.sumTo.R' does not depend on any axioms -/
#guard_msgs in #print axioms sumTo.R

/-- info: 'Cleap.Tests.SumTo.o4' does not depend on any axioms -/
#guard_msgs in #print axioms o4

/-! ## The generated-code audit, over this module and `OpenAnswer` and what they import

`Cleap/Tests/Audit.lean` pins the count for the whole test library and is edited by step A1, so
step R1 audits its own modules here (doc/TASK-R1.md). -/

/--
info: audit: 181 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 180 none, 1 propext + Quot.sound; 553 generated proofs, structural, executable, profiles: 175 none, 378 propext + Quot.sound
-/
#guard_msgs in
#audit_generated

end Cleap.Tests.SumTo
