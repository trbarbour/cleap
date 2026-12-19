import Cleap.Bridge.Target
import Cleap.Bridge.SourceTrees
import Cleap.Source.Examples

/-!
# Cleap.Bridge.Paired: paired source/target theorems (doc/TASK-S2.md, P1–P4)

For each query, the source observations (`Cleap.Source.Obs` on a `Cleap.Source.Tm`, step S1)
and the target denotation (`KicsLean.answersRaw` on the generated `.L`) are proved to agree (V3):

* **(T→S)** `answersRaw P b → Obs e (enc b)`: every value that some fuel and some coherent
  valuation give the generated code is a source observation;
* **(S→T)** `Obs e (enc b) → ∃ σ, Coherent σ ∧ ∀ n, sem σ (P n root) = value b`: every source
  observation is produced by one coherent valuation at **every** fuel (so `n₀ = 0`: these
  queries call no recursive function and contain no holes);
* their conjunction, `Obs e (enc b) ↔ answers P b`.

Neither side is derived from the other: the source side is S1's (or `SourceTrees`'), proved
from the source rules; the target side is computed from the generated code by the
per-construct lemmas of `Cleap.Bridge.Target`.

| Id | Source | Target | Observations |
| --- | --- | --- | --- |
| P1 | `Source.Examples.e1b` | `e1b.L` | `zero` |
| P1p | `SourceTrees.e1p` | `e1p.L` | `zero` |
| P2 | `Source.Examples.e2b` | `e2b.L` | `zero`, `one` |
| P3 | `Source.Examples.e3` | `e3.L` | `zero` |
| P4 | `SourceTrees.e5m` | `e5.L` | `zero` |
-/

namespace Cleap.Bridge

open KicsLean (Valuation Sem Semantics choose ID Supply Coherent answersRaw GTerm)
open Cleap.Source (Obs Val Total)

/-! ## Decoding -/

/-- The source value of a target value (V2). -/
def enc : Bit → Val .bit
  | .zero => .zero
  | .one => .one

theorem enc_injective {b c : Bit} (h : enc b = enc c) : b = c := by
  cases b <;> cases c <;> first | rfl | cases h

/-- Every total source bit is the image of a target value, so an iff over `Bit` is the whole
statement. -/
theorem total_enc {v : Val .bit} (h : Total v) : ∃ b, v = enc b := by
  rcases Total.bit_iff.mp h with rfl | rfl
  · exact ⟨.zero, rfl⟩
  · exact ⟨.one, rfl⟩

/-- The branch index of a bit at a binary choice. -/
def Bit.idx : Bit → Nat
  | .zero => 0
  | .one => 1

/-! ## Valuations -/

/-- A valuation that gives every ID a constant has no argument holes to cohere with. -/
theorem coherent_of_arity {σ : Valuation} (h : ∀ i, (σ i).arity = 0) : Coherent σ :=
  fun i t ht => absurd (h i ▸ ht) (Nat.not_lt_zero t)

/-- Every choice ID takes branch `b`. -/
def σc (b : Bit) : Valuation := fun _ => .app b.idx []

/-- `i` takes branch `b`, every other ID branch `c`. -/
def σ2 (i : ID) (b c : Bit) : Valuation := fun j => if j = i then .app b.idx [] else .app c.idx []

theorem σc_coherent (b : Bit) : Coherent (σc b) := coherent_of_arity fun _ => rfl

theorem σ2_coherent (i : ID) (b c : Bit) : Coherent (σ2 i b c) :=
  coherent_of_arity fun j => by unfold σ2; split <;> rfl

/-- `coinS` at an ID that a valuation maps to the constant branch `b`. -/
theorem coinS_of {σ : Valuation} {i : ID} {b : Bit} (h : σ i = .app b.idx []) :
    coinS σ i = .value b := by
  unfold coinS choose
  rw [h]
  cases b <;> rfl

theorem coinS_σc (b : Bit) (i : ID) : coinS (σc b) i = .value b := coinS_of rfl

theorem coinS_σ2_self (i : ID) (b c : Bit) : coinS (σ2 i b c) i = .value b :=
  coinS_of (by unfold σ2; rw [if_pos rfl])

theorem coinS_σ2_other {i j : ID} (h : j ≠ i) (b c : Bit) : coinS (σ2 i b c) j = .value c :=
  coinS_of (by unfold σ2; rw [if_neg h])

/-- `coinS` is a value or a failure, never a cut. -/
theorem coinS_cases (σ : Valuation) (i : ID) :
    coinS σ i = .value .zero ∨ coinS σ i = .value .one ∨ coinS σ i = .fail := by
  unfold coinS
  split
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-! ## The generated case functions satisfy `IsCase` -/

/-- Proves `IsCase` for a generated case function, after splitting on the recursion fuel. -/
macro "is_case" : tactic =>
  `(tactic| exact ⟨rfl, rfl, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl⟩)

theorem e1b_M1 (n : Nat) (c₀ c₁ : Unit → Bit.L) : IsCase (e1b.M1.L n c₀ c₁) (c₀ ()) (c₁ ()) := by
  cases n <;> is_case
theorem e1b_M2 (n : Nat) (c₀ c₁ : Unit → Bit.L) : IsCase (e1b.M2.L n c₀ c₁) (c₀ ()) (c₁ ()) := by
  cases n <;> is_case
theorem e1b_M3 (n : Nat) (c₀ c₁ : Unit → Bit.L) : IsCase (e1b.M3.L n c₀ c₁) (c₀ ()) (c₁ ()) := by
  cases n <;> is_case
theorem e2b_M1 (n : Nat) (c₀ c₁ : Unit → Bit.L) : IsCase (e2b.M1.L n c₀ c₁) (c₀ ()) (c₁ ()) := by
  cases n <;> is_case
theorem e2b_M2 (n : Nat) (c₀ c₁ : Unit → Bit.L) : IsCase (e2b.M2.L n c₀ c₁) (c₀ ()) (c₁ ()) := by
  cases n <;> is_case
theorem e2b_M3 (n : Nat) (c₀ c₁ : Unit → Bit.L) : IsCase (e2b.M3.L n c₀ c₁) (c₀ ()) (c₁ ()) := by
  cases n <;> is_case

/-- The pair match of `e1p`, on a pair whose second field is `y`: a case on the first field. -/
theorem e1p_M1 (n : Nat) (c₀ c₁ c₂ c₃ : Unit → Bit.L) (y : Bit.L) :
    IsCase (fun x => e1p.M1.L n c₀ c₁ c₂ c₃ (Prod.L.mk x y))
      (e1p.M1.M3.L n (fun _ => c₀ ()) (fun _ => c₁ ()) y)
      (e1p.M1.M4.L n (fun _ => c₂ ()) (fun _ => c₃ ()) y) := by
  cases n <;> is_case
theorem e1p_M3 (n : Nat) (c₀ c₁ : Unit → Bit.L) :
    IsCase (e1p.M1.M3.L n c₀ c₁) (c₀ ()) (c₁ ()) := by
  cases n <;> is_case
theorem e1p_M4 (n : Nat) (c₀ c₁ : Unit → Bit.L) :
    IsCase (e1p.M1.M4.L n c₀ c₁) (c₀ ()) (c₁ ()) := by
  cases n <;> is_case

/-! ## The target meaning of each query -/

/-- The choice IDs of the queries' `coin`s, in order of occurrence. -/
abbrev id₀ : ID := Cleap.Supply.idAt 0 Supply.root
abbrev id₁ : ID := Cleap.Supply.idAt 1 Supply.root
abbrev id₂ : ID := Cleap.Supply.idAt 2 Supply.root

theorem id₁_ne_id₀ : id₁ ≠ id₀ := by decide
theorem id₂_ne_id₀ : id₂ ≠ id₀ := by decide
theorem id₂_ne_id₁ : id₂ ≠ id₁ := by decide

/-- `e1b`: the outer case inspects the shared `coin`; each inner case inspects the constant
the outer one matched (the generator substitutes it, see `e1b_inner_known`). -/
theorem sem_e1b (σ : Valuation) (n : Nat) :
    Semantics.sem σ (e1b.L n Supply.root) = caseS (coinS σ id₀) (.value .zero) (.value .zero) := by
  show Semantics.sem σ (e1b.M1.L n _ _ _) = _
  rw [(e1b_M1 n _ _).sem σ (noHole_coin _), sem_coin]
  show caseS _ (Semantics.sem σ (e1b.M2.L n _ _ Bit.L.zero))
    (Semantics.sem σ (e1b.M3.L n _ _ Bit.L.one)) = _
  rw [(e1b_M2 n _ _).zero, (e1b_M3 n _ _).one]
  rfl

/-- The generator substitutes the matched constant for the re-matched variable: in `e1b`'s
generated code the inner cases inspect `Bit.L.zero` and `Bit.L.one`, not the shared choice. -/
theorem e1b_inner_known (n : Nat) :
    e1b.L n Supply.root = e1b.M1.L n
      (fun _ => e1b.M2.L n (fun _ => Bit.L.zero) (fun _ => Bit.L.one) Bit.L.zero)
      (fun _ => e1b.M3.L n (fun _ => Bit.L.one) (fun _ => Bit.L.zero) Bit.L.one)
      (Cleap.choice2 id₀ (fun _ => Bit.L.zero) (fun _ => Bit.L.one)) := rfl

/-- `e1p`: both cases inspect the one shared `coin`, through the two fields of the pair. -/
theorem sem_e1p (σ : Valuation) (n : Nat) :
    Semantics.sem σ (e1p.L n Supply.root) =
      caseS (coinS σ id₀) (caseS (coinS σ id₀) (.value .zero) (.value .one))
        (caseS (coinS σ id₀) (.value .one) (.value .zero)) := by
  show Semantics.sem σ (e1p.M1.L n _ _ _ _ (Prod.L.mk _ _)) = _
  rw [(e1p_M1 n _ _ _ _ _).sem σ (noHole_coin _), sem_coin,
    (e1p_M3 n _ _).sem σ (noHole_coin _), (e1p_M4 n _ _).sem σ (noHole_coin _), sem_coin]
  rfl

/-- `e2b`: three independent `coin`s. -/
theorem sem_e2b (σ : Valuation) (n : Nat) :
    Semantics.sem σ (e2b.L n Supply.root) =
      caseS (coinS σ id₀) (caseS (coinS σ id₁) (.value .zero) (.value .one))
        (caseS (coinS σ id₂) (.value .one) (.value .zero)) := by
  show Semantics.sem σ (e2b.M1.L n _ _ _) = _
  rw [(e2b_M1 n _ _).sem σ (noHole_coin _), sem_coin]
  show caseS _ (Semantics.sem σ (e2b.M2.L n _ _ _)) (Semantics.sem σ (e2b.M3.L n _ _ _)) = _
  rw [(e2b_M2 n _ _).sem σ (noHole_coin _), (e2b_M3 n _ _).sem σ (noHole_coin _), sem_coin,
    sem_coin]
  rfl

/-- The program of a generated query without a supply parameter. -/
def ofConst (f : Nat → Bit.L) : KicsLean.Program Bit.L := fun n _ => f n

/-- `e3`: the bound failure is never inspected. -/
theorem sem_e3 (σ : Valuation) (n : Nat) :
    Semantics.sem σ (ofConst e3.L n Supply.root) = .value .zero := rfl

/-- `e5`: the pair match takes the first field and never inspects the second. -/
theorem sem_e5 (σ : Valuation) (n : Nat) :
    Semantics.sem σ (ofConst e5.L n Supply.root) = .value .zero := by
  cases n <;> rfl

/-! ## Value sets of `caseS` over `coinS` -/

theorem caseS_same_zero {σ : Valuation} {i : ID} {b : Bit}
    (h : caseS (coinS σ i) (.value Bit.zero) (.value .zero) = .value b) : b = .zero := by
  rcases coinS_cases σ i with hc | hc | hc <;> rw [hc] at h <;> cases h <;> rfl

theorem caseS_diag_zero {σ : Valuation} {i : ID} {b : Bit}
    (h : caseS (coinS σ i) (caseS (coinS σ i) (.value Bit.zero) (.value .one))
      (caseS (coinS σ i) (.value .one) (.value .zero)) = .value b) : b = .zero := by
  rcases coinS_cases σ i with hc | hc | hc <;> rw [hc] at h <;> cases h <;> rfl

/-! ## P1: `let x := coin; same x x` -/

/-- **P1 (T→S).** -/
theorem p1_ts (b : Bit) (h : answersRaw e1b.L b) : Obs Source.Examples.e1b (enc b) := by
  obtain ⟨n, σ, _, hv⟩ := h
  rw [sem_e1b] at hv
  rw [caseS_same_zero hv]
  exact (Source.Examples.e1b_obs _).mpr rfl

/-- **P1 (S→T)**, at every fuel. -/
theorem p1_st (b : Bit) (h : Obs Source.Examples.e1b (enc b)) :
    ∃ σ, Coherent σ ∧ ∀ n, Semantics.sem σ (e1b.L n Supply.root) = .value b := by
  have hb : b = .zero := enc_injective ((Source.Examples.e1b_obs _).mp h)
  subst hb
  exact ⟨σc .zero, σc_coherent _, fun n => by rw [sem_e1b, coinS_σc]; rfl⟩

/-- **P1.** -/
theorem p1 (b : Bit) : Obs Source.Examples.e1b (enc b) ↔ answersRaw e1b.L b :=
  ⟨fun h => let ⟨σ, hσ, hv⟩ := p1_st b h; ⟨0, σ, hσ, hv 0⟩, p1_ts b⟩

/-! ## P1p: E1b through a pair -/

/-- **P1p (T→S).** -/
theorem p1p_ts (b : Bit) (h : answersRaw e1p.L b) : Obs SourceTrees.e1p (enc b) := by
  obtain ⟨n, σ, _, hv⟩ := h
  rw [sem_e1p] at hv
  rw [caseS_diag_zero hv]
  exact (SourceTrees.e1p_obs _).mpr rfl

/-- **P1p (S→T)**, at every fuel. -/
theorem p1p_st (b : Bit) (h : Obs SourceTrees.e1p (enc b)) :
    ∃ σ, Coherent σ ∧ ∀ n, Semantics.sem σ (e1p.L n Supply.root) = .value b := by
  have hb : b = .zero := enc_injective ((SourceTrees.e1p_obs _).mp h)
  subst hb
  exact ⟨σc .zero, σc_coherent _, fun n => by rw [sem_e1p, coinS_σc]; rfl⟩

/-- **P1p.** -/
theorem p1p (b : Bit) : Obs SourceTrees.e1p (enc b) ↔ answersRaw e1p.L b :=
  ⟨fun h => let ⟨σ, hσ, hv⟩ := p1p_st b h; ⟨0, σ, hσ, hv 0⟩, p1p_ts b⟩

/-! ## P2: `same coin coin` -/

/-- **P2 (T→S).** Every target value is observed: the source admits both bits. -/
theorem p2_ts (b : Bit) (_ : answersRaw e2b.L b) : Obs Source.Examples.e2b (enc b) :=
  (Source.Examples.e2b_obs _).mpr (by cases b <;> simp [enc])

/-- **P2 (S→T)**, at every fuel. `one` needs the first `coin` at `zero` and the second at
`one`: the valuation tells the two IDs apart. -/
theorem p2_st (b : Bit) (_ : Obs Source.Examples.e2b (enc b)) :
    ∃ σ, Coherent σ ∧ ∀ n, Semantics.sem σ (e2b.L n Supply.root) = .value b := by
  cases b with
  | zero => exact ⟨σc .zero, σc_coherent _, fun n => by rw [sem_e2b, coinS_σc, coinS_σc]; rfl⟩
  | one =>
    refine ⟨σ2 id₁ .one .zero, σ2_coherent _ _ _, fun n => ?_⟩
    rw [sem_e2b, coinS_σ2_other id₁_ne_id₀.symm, coinS_σ2_self]
    rfl

/-- **P2.** -/
theorem p2 (b : Bit) : Obs Source.Examples.e2b (enc b) ↔ answersRaw e2b.L b :=
  ⟨fun h => let ⟨σ, hσ, hv⟩ := p2_st b h; ⟨0, σ, hσ, hv 0⟩, p2_ts b⟩

/-! ## P3: `let x := failed; zero` -/

/-- **P3 (T→S).** -/
theorem p3_ts (b : Bit) (h : answersRaw (ofConst e3.L) b) : Obs Source.Examples.e3 (enc b) := by
  obtain ⟨n, σ, _, hv⟩ := h
  rw [sem_e3] at hv
  cases hv
  exact (Source.Examples.e3_obs _).mpr rfl

/-- **P3 (S→T)**, at every fuel and under every valuation. -/
theorem p3_st (b : Bit) (h : Obs Source.Examples.e3 (enc b)) :
    ∃ σ, Coherent σ ∧ ∀ n, Semantics.sem σ (ofConst e3.L n Supply.root) = .value b := by
  have hb : b = .zero := enc_injective ((Source.Examples.e3_obs _).mp h)
  subst hb
  exact ⟨σc .zero, σc_coherent _, fun n => sem_e3 _ n⟩

/-- **P3.** -/
theorem p3 (b : Bit) : Obs Source.Examples.e3 (enc b) ↔ answersRaw (ofConst e3.L) b :=
  ⟨fun h => let ⟨σ, hσ, hv⟩ := p3_st b h; ⟨0, σ, hσ, hv 0⟩, p3_ts b⟩

/-! ## P4: the first field of `(zero, failed)` -/

/-- **P4 (T→S).** -/
theorem p4_ts (b : Bit) (h : answersRaw (ofConst e5.L) b) : Obs SourceTrees.e5m (enc b) := by
  obtain ⟨n, σ, _, hv⟩ := h
  rw [sem_e5] at hv
  cases hv
  exact (SourceTrees.e5m_obs _).mpr rfl

/-- **P4 (S→T)**, at every fuel and under every valuation. -/
theorem p4_st (b : Bit) (h : Obs SourceTrees.e5m (enc b)) :
    ∃ σ, Coherent σ ∧ ∀ n, Semantics.sem σ (ofConst e5.L n Supply.root) = .value b := by
  have hb : b = .zero := enc_injective ((SourceTrees.e5m_obs _).mp h)
  subst hb
  exact ⟨σc .zero, σc_coherent _, fun n => sem_e5 _ n⟩

/-- **P4.** -/
theorem p4 (b : Bit) : Obs SourceTrees.e5m (enc b) ↔ answersRaw (ofConst e5.L) b :=
  ⟨fun h => let ⟨σ, hσ, hv⟩ := p4_st b h; ⟨0, σ, hσ, hv 0⟩, p4_ts b⟩

end Cleap.Bridge
