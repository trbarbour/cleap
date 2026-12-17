import Cleap.Bridge.Paired

/-!
# Cleap.Bridge.Mutants: negative controls for the paired theorems (doc/TASK-S2.md, M1–M3)

Each mutant is a hand-written `Program` that differs from the generated one at one site (V6).
Each control proves that the paired theorem of `Cleap.Bridge.Paired` fails for the mutant, by
exhibiting a value on which source and target disagree, with both sides proved: a failing
tactic would not be evidence.

* **M1, lost sharing** (D27, the lifter variant that inlines a `let`, S1's N2). In `e1p` the
  two uses of `x` get fresh choices. The mutant admits `one`; the source excludes it. In
  `e1b` the generator does not re-inspect `x` at all (`e1b_inner_known`): the analogous
  mutant re-evaluates `coin` in each inner case, and then means what the generated `e2b`
  means (`e1bLost_sem_e2b`).
* **M2, added sharing.** In `e2b` the three `coin`s share one choice. The mutant loses `one`;
  the source has it.
* **M3, eager `let`** (the target image of S1's N1). In `e3` the bound `failed` is forced by a
  generated case before the body. The mutant loses `zero`; the source has it.
-/

namespace Cleap.Bridge

open KicsLean (Valuation Sem Semantics choose ID Supply Coherent answersRaw NonDet)
open Cleap.Source (Obs Val)

/-- The generated `zero <|> one` at choice ID `i`. -/
abbrev coinL (i : ID) : Bit.L := Cleap.choice2 i (fun _ => Bit.L.zero) (fun _ => Bit.L.one)

/-- A paired theorem's target-to-source half fails for `P` against `e` when `P` has an answer
that `e` does not observe. -/
def LosesSoundness (e : Cleap.Source.Tm [] .bit) (P : KicsLean.Program Bit.L) : Prop :=
  ¬ ∀ b, answersRaw P b → Obs e (enc b)

/-- A paired theorem's source-to-target half fails when `e` observes a value `P` never gives. -/
def LosesCompleteness (e : Cleap.Source.Tm [] .bit) (P : KicsLean.Program Bit.L) : Prop :=
  ¬ ∀ b, Obs e (enc b) → answersRaw P b

/-! ## M1: lost sharing -/

/-- `e1p` with the two uses of `x` given fresh choices. -/
def e1pLost : KicsLean.Program Bit.L := fun n s =>
  e1p.M1.L n (fun _ => Bit.L.zero) (fun _ => Bit.L.one) (fun _ => Bit.L.one) (fun _ => Bit.L.zero)
    (Prod.L.mk (coinL (Cleap.Supply.idAt 0 s)) (coinL (Cleap.Supply.idAt 1 s)))

/-- The mutant differs from the generated code only in the pair's second field. -/
theorem e1p_eq (n : Nat) (s : Supply) : e1p.L n s =
    e1p.M1.L n (fun _ => Bit.L.zero) (fun _ => Bit.L.one) (fun _ => Bit.L.one) (fun _ => Bit.L.zero)
      (Prod.L.mk (coinL (Cleap.Supply.idAt 0 s)) (coinL (Cleap.Supply.idAt 0 s))) := rfl

theorem sem_e1pLost (σ : Valuation) (n : Nat) :
    Semantics.sem σ (e1pLost n Supply.root) =
      caseS (coinS σ id₀) (caseS (coinS σ id₁) (.value .zero) (.value .one))
        (caseS (coinS σ id₁) (.value .one) (.value .zero)) := by
  show Semantics.sem σ (e1p.M1.L n _ _ _ _ (Prod.L.mk _ _)) = _
  rw [(e1p_M1 n _ _ _ _ _).sem σ (noHole_coin _), sem_coin,
    (e1p_M3 n _ _).sem σ (noHole_coin _), (e1p_M4 n _ _).sem σ (noHole_coin _), sem_coin]
  rfl

/-- **M1.** The lost-sharing mutant of `e1p` gives `one`, which the source excludes. -/
theorem m1_e1pLost : answersRaw e1pLost .one ∧ ¬ Obs SourceTrees.e1p (enc .one) := by
  refine ⟨⟨0, σ2 id₁ .one .zero, σ2_coherent _ _ _, ?_⟩, fun h => ?_⟩
  · rw [sem_e1pLost, coinS_σ2_other id₁_ne_id₀.symm, coinS_σ2_self]; rfl
  · cases (SourceTrees.e1p_obs _).mp h

theorem m1_e1pLost_fails : LosesSoundness SourceTrees.e1p e1pLost :=
  fun h => m1_e1pLost.2 (h _ m1_e1pLost.1)

/-- `e1b` with each inner case re-evaluating `coin` instead of inspecting the matched constant. -/
def e1bLost : KicsLean.Program Bit.L := fun n s =>
  e1b.M1.L n
    (fun _ => e1b.M2.L n (fun _ => Bit.L.zero) (fun _ => Bit.L.one) (coinL (Cleap.Supply.idAt 1 s)))
    (fun _ => e1b.M3.L n (fun _ => Bit.L.one) (fun _ => Bit.L.zero) (coinL (Cleap.Supply.idAt 2 s)))
    (coinL (Cleap.Supply.idAt 0 s))

/-- The `e1b` mutant that loses sharing means what the code generated for `e2b` means, under
every valuation and at every fuel. (The two are not definitionally equal: they call different
generated case functions with the same bodies.) -/
theorem e1bLost_sem_e2b (σ : Valuation) (n : Nat) :
    Semantics.sem σ (e1bLost n Supply.root) = Semantics.sem σ (e2b.L n Supply.root) := by
  rw [sem_e2b]
  show Semantics.sem σ (e1b.M1.L n _ _ _) = _
  rw [(e1b_M1 n _ _).sem σ (noHole_coin _), sem_coin]
  show caseS _ (Semantics.sem σ (e1b.M2.L n _ _ _)) (Semantics.sem σ (e1b.M3.L n _ _ _)) = _
  rw [(e1b_M2 n _ _).sem σ (noHole_coin _), (e1b_M3 n _ _).sem σ (noHole_coin _), sem_coin,
    sem_coin]
  rfl

/-- **M1 for `e1b`.** The mutant gives `one`, which the source excludes. -/
theorem m1_e1bLost : answersRaw e1bLost .one ∧ ¬ Obs Source.Examples.e1b (enc .one) := by
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨σ, hσ, hv⟩ := p2_st .one ((Source.Examples.e2b_obs _).mpr (.inr rfl))
    exact ⟨0, σ, hσ, by rw [e1bLost_sem_e2b]; exact hv 0⟩
  · cases (Source.Examples.e1b_obs _).mp h

theorem m1_e1bLost_fails : LosesSoundness Source.Examples.e1b e1bLost :=
  fun h => m1_e1bLost.2 (h _ m1_e1bLost.1)

/-! ## M2: added sharing -/

/-- `e2b` with its three `coin`s sharing the first one's choice. -/
def e2bShared : KicsLean.Program Bit.L := fun n s =>
  e2b.M1.L n
    (fun _ => e2b.M2.L n (fun _ => Bit.L.zero) (fun _ => Bit.L.one) (coinL (Cleap.Supply.idAt 0 s)))
    (fun _ => e2b.M3.L n (fun _ => Bit.L.one) (fun _ => Bit.L.zero) (coinL (Cleap.Supply.idAt 0 s)))
    (coinL (Cleap.Supply.idAt 0 s))

theorem sem_e2bShared (σ : Valuation) (n : Nat) :
    Semantics.sem σ (e2bShared n Supply.root) =
      caseS (coinS σ id₀) (caseS (coinS σ id₀) (.value .zero) (.value .one))
        (caseS (coinS σ id₀) (.value .one) (.value .zero)) := by
  show Semantics.sem σ (e2b.M1.L n _ _ _) = _
  rw [(e2b_M1 n _ _).sem σ (noHole_coin _), sem_coin]
  show caseS _ (Semantics.sem σ (e2b.M2.L n _ _ _)) (Semantics.sem σ (e2b.M3.L n _ _ _)) = _
  rw [(e2b_M2 n _ _).sem σ (noHole_coin _), (e2b_M3 n _ _).sem σ (noHole_coin _), sem_coin]
  rfl

/-- **M2.** The added-sharing mutant of `e2b` never gives `one`, which the source observes. -/
theorem m2_e2bShared : Obs Source.Examples.e2b (enc .one) ∧ ¬ answersRaw e2bShared .one := by
  refine ⟨(Source.Examples.e2b_obs _).mpr (.inr rfl), ?_⟩
  rintro ⟨n, σ, _, hv⟩
  rw [sem_e2bShared] at hv
  cases caseS_diag_zero hv

theorem m2_e2bShared_fails : LosesCompleteness Source.Examples.e2b e2bShared :=
  fun h => m2_e2bShared.2 (h _ m2_e2bShared.1)

/-! ## M3: an eager `let` -/

/-- A generated case that inspects its first argument and then returns the second: forcing. -/
@[logic] def force (a b : Bit) : Bit :=
  match a with
  | .zero => b
  | .one => b

theorem force_isCase (n : Nat) (b : Bit.L) : IsCase (fun a => force.L n a b) b b := by
  cases n <;> is_case

/-- `e3` with the bound `failed` forced before the body. -/
def e3Eager : KicsLean.Program Bit.L := fun n _ => force.L n NonDet.fail Bit.L.zero

/-- The generated `e3` binds the failure and ignores it; the mutant forces it. -/
theorem e3_eq (n : Nat) (s : Supply) : ofConst e3.L n s = Bit.L.zero := rfl

/-- **M3.** The eager mutant of `e3` has no answer at all, so it loses `zero`, which the
source observes. -/
theorem m3_e3Eager : Obs Source.Examples.e3 (enc .zero) ∧ ∀ b, ¬ answersRaw e3Eager b := by
  refine ⟨(Source.Examples.e3_obs _).mpr rfl, ?_⟩
  rintro b ⟨n, σ, _, hv⟩
  have : Semantics.sem σ (e3Eager n Supply.root) = .fail :=
    (force_isCase n _).sem σ NoHole.fail
  rw [this] at hv
  cases hv

theorem m3_e3Eager_fails : LosesCompleteness Source.Examples.e3 e3Eager :=
  fun h => m3_e3Eager.2 _ (h _ m3_e3Eager.1)

end Cleap.Bridge
