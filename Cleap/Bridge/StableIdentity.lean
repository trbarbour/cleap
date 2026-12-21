import Cleap.Bridge.CaseRecIndexed
library_module bridge

/-!
# Cleap.Bridge.StableIdentity: what "stable identity" means, and a swap that inclusion misses (step V8.3)

doc/TASK-V8.md H5, L3. A family `T : Nat → N.L` exposes its sites: the choice nodes reachable
without crossing a `cut` (`Exposes`), each with its ID and its arities (its type at the term
level). H5 asks that raising fuel keep the IDs **and the types** of sites already exposed, and
their meaning; inclusion of root sets is not the definition.

* `StableIds T`: a site exposed at `n` is exposed at every `m ≥ n`, with the same arities.
* `KeepsMeaning T`: under every valuation, the value at `n` is below the value at `m ≥ n`: an old
  history means at `m` what it meant at `n`, or more.
* **`Refines` gives both** (`stableIds_of_refines`, `keepsMeaning_of_refines`). The term order
  is positional: a choice node refines only to a choice node with the same ID and arities, at the
  same place. So H5 is the term order the rules already ask for, read site by site.

**L3, the swap.** `swapT` reads two inherited roots `a`, `b` at every fuel and exposes exactly the
same sites (`swapT_exposes`: same IDs, same arities), so root sets and even exposed sites are
equal. At fuel 0 `a` decides the value; from fuel 1 on, `b` does. It satisfies inclusion and fails
H5: it doesn't keep meaning (`swapT_not_keepsMeaning`) and doesn't refine (`swapT_not_refines`).
With `b` inherited, a case over it is **not complete** although every premise of `CmpF.caseRec`
other than `Refines` holds (`swap_premises`, `swap_case_not_cmpF`). The observation: the history
`a = 0, b = 1` derives `0` in the source (the case reads `a` through the environment), and the
target gives `⊥` at fuel 0 (the branches need fuel) and `1` at every fuel from 1 (`b` now decides
the scrutinee). Had `b` been private, the final assignment could have set it to agree with `a`:
the swap breaks pairing because the swapped meaning is **shared** with the environment, which is
why H4 keeps inherited roots apart from private ones.
-/

namespace Cleap.Bridge

namespace StableIdentity

open Cleap.Source (Val Tm Derives Env Ctx Le Var)
open KicsLean (Valuation GTerm ID)
open KicsLean.N.L (Approx)
open Cleap.Std (val)
open PVal PairComplete PairCompleteF PairLetF CaseRec

/-! ## Exposed sites -/

/-- **`Exposes t i ars`**: `t` has a choice node with ID `i` and arities `ars`, reachable without
crossing a `cut` (below a successor, a guard's continuation, or any alternative). -/
inductive Exposes : KicsLean.N.L → ID → List Nat → Prop
  | here {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} : Exposes (.choice i ars alts) i ars
  | alt {i j : ID} {ars bs : List Nat} {alts : Nat → KicsLean.N.L} (k : Nat) :
      Exposes (alts k) j bs → Exposes (.choice i ars alts) j bs
  | succ {x : KicsLean.N.L} {j : ID} {bs : List Nat} : Exposes x j bs → Exposes (.succ x) j bs
  | guard {g : ID} {c : KicsLean.Constraint} {x : KicsLean.N.L} {j : ID} {bs : List Nat} :
      Exposes x j bs → Exposes (.guard g c x) j bs

theorem Exposes.choice_inv {i j : ID} {ars bs : List Nat} {alts : Nat → KicsLean.N.L}
    (h : Exposes (.choice i ars alts) j bs) : (j = i ∧ bs = ars) ∨ ∃ k, Exposes (alts k) j bs := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | alt k h => exact .inr ⟨k, h⟩

theorem Exposes.succ_inv {x : KicsLean.N.L} {j : ID} {bs : List Nat} (h : Exposes (.succ x) j bs) :
    Exposes x j bs := by
  cases h with
  | succ h => exact h

theorem Exposes.not_zero {j : ID} {bs : List Nat} : ¬ Exposes .zero j bs := nofun
theorem Exposes.not_fail {j : ID} {bs : List Nat} : ¬ Exposes .fail j bs := nofun
theorem Exposes.not_cut {j : ID} {bs : List Nat} : ¬ Exposes .cut j bs := nofun
theorem Exposes.not_hole {i j : ID} {bs : List Nat} : ¬ Exposes (.hole i) j bs := nofun

/-- **A refinement keeps every exposed site**, with its ID and arities. -/
theorem Exposes.approx {t t' : KicsLean.N.L} (h : Approx t t') {j : ID} {bs : List Nat}
    (he : Exposes t j bs) : Exposes t' j bs := by
  induction he generalizing t' with
  | here => cases h; exact .here
  | alt k _ ih => cases h with | choice ha => exact .alt k (ih (ha k))
  | succ _ ih => cases h with | succ ha => exact .succ (ih ha)
  | guard _ ih => cases h with | guard ha => exact .guard (ih ha)

/-! ## H5 -/

/-- **Stable IDs and types**: a site exposed at `n` is exposed at every larger fuel, with the
same ID and arities. -/
def StableIds (T : Nat → KicsLean.N.L) : Prop :=
  ∀ {n m : Nat}, n ≤ m → ∀ {j : ID} {bs : List Nat}, Exposes (T n) j bs → Exposes (T m) j bs

/-- **Stable meaning**: under every valuation, a history means at a larger fuel what it meant
before, or more. -/
def KeepsMeaning (T : Nat → KicsLean.N.L) : Prop :=
  ∀ {n m : Nat}, n ≤ m → ∀ σ : Valuation, pval σ (T n) ⊑ pval σ (T m)

theorem stableIds_of_refines {T : Nat → KicsLean.N.L} (h : Refines T) : StableIds T :=
  fun hnm _ _ he => he.approx (h hnm)

theorem keepsMeaning_of_refines {T : Nat → KicsLean.N.L} (h : Refines T) : KeepsMeaning T :=
  fun hnm σ => pval_mono σ (h hnm)

/-! ## L3: the swap -/

/-- The two inherited roots. -/
def a : List Nat := [0]
def b : List Nat := [1]

/-- A numeral for the branch index, `fail` past the two branches. -/
def num : Nat → KicsLean.N.L
  | 0 => .zero
  | 1 => .succ .zero
  | _ => .fail

/-- **The swap family.** Both members read `a` and `b`; at fuel 0 `a`'s decision is the value, from
fuel 1 on `b`'s is. -/
def swapT : Nat → KicsLean.N.L
  | 0 => .choice (.prog a) [0, 0] fun k => .choice (.prog b) [0, 0] fun _ => num k
  | _ + 1 => .choice (.prog b) [0, 0] fun k => .choice (.prog a) [0, 0] fun _ => num k

theorem num_not_exposes : ∀ (k : Nat) {j : ID} {bs : List Nat}, ¬ Exposes (num k) j bs
  | 0, _, _, h => nomatch h
  | 1, _, _, h => by cases h with | succ h => exact nomatch h
  | _ + 2, _, _, h => nomatch h

/-- The sites of a two-level choice over `c` and `d`, whatever its leaves. -/
theorem exposes_two {c d : ID} {j : ID} {bs : List Nat} :
    Exposes (.choice c [0, 0] fun k => .choice d [0, 0] fun _ => num k) j bs ↔
      (j = c ∨ j = d) ∧ bs = [0, 0] := by
  constructor
  · intro h
    rcases h.choice_inv with ⟨rfl, rfl⟩ | ⟨k, h⟩
    · exact ⟨.inl rfl, rfl⟩
    · rcases h.choice_inv with ⟨rfl, rfl⟩ | ⟨k', h⟩
      · exact ⟨.inr rfl, rfl⟩
      · exact absurd h (num_not_exposes k)
  · rintro ⟨rfl | rfl, rfl⟩
    · exact .here
    · exact .alt 0 .here

/-- **The swap keeps every site**: at every fuel, exactly `a` and `b`, each with arities
`[0, 0]`. Root sets, IDs and types are all equal across fuels. -/
theorem swapT_exposes (n : Nat) {j : ID} {bs : List Nat} :
    Exposes (swapT n) j bs ↔ (j = .prog a ∨ j = .prog b) ∧ bs = [0, 0] := by
  cases n with
  | zero => exact exposes_two
  | succ n =>
    show Exposes (.choice (.prog b) [0, 0] fun k => .choice (.prog a) [0, 0] fun _ => num k) j bs ↔ _
    rw [exposes_two]
    exact ⟨fun ⟨h, h'⟩ => ⟨h.symm, h'⟩, fun ⟨h, h'⟩ => ⟨h.symm, h'⟩⟩

/-- So the swap satisfies the inclusion H5 rejects as a definition, and more: `StableIds`. -/
theorem swapT_stableIds : StableIds swapT :=
  fun {n m} _ _ _ he => (swapT_exposes m).mpr ((swapT_exposes n).mp he)

/-- The root assignment of the observed history: `a` takes its first branch, `b` its second. -/
def rSwap : List Nat → GTerm := fun c => if c = a then .app 0 [] else .app 1 []

theorem pval_swapT_zero : pval (val rSwap) (swapT 0) = .nzero := rfl
theorem pval_swapT_succ (n : Nat) : pval (val rSwap) (swapT (n + 1)) = .succ .nzero := rfl

/-- **The swap doesn't keep meaning**: the history `a = 0, b = 1` means `0` at fuel 0, `1` at 1. -/
theorem swapT_not_keepsMeaning : ¬ KeepsMeaning swapT := by
  intro h
  have := h (Nat.zero_le 1) (val rSwap)
  rw [pval_swapT_zero, pval_swapT_succ] at this
  exact nomatch this

theorem swapT_not_refines : ¬ Refines swapT :=
  fun h => swapT_not_keepsMeaning (keepsMeaning_of_refines h)

/-! ### Pairing over the swap fails -/

/-- No data roots: every root is a branch site, so every assignment is well-typed. -/
def swapCtx : KicsLean.TypingCtx := fun _ => some .branch

/-- `a` and `b` are inherited. -/
def swapR : List (List Nat) := [a, b]

/-- The environment binds the scrutinee variable to the swap at fuel 0, which reads `a`. -/
def swapEnv : TEnv [.nat] := .cons (swapT 0) .nil

/-- `case x of 0 => 0 | _ + 1 => 1`. -/
def swapSrc : Tm [.nat] .nat := .caseNat (.var .here) .nzero (.succ .nzero)

/-- Branches that need one unit of fuel. -/
def swapTZ : Nat → KicsLean.N.L
  | 0 => .cut
  | _ + 1 => .zero

def swapTF : Nat → KicsLean.N.L → KicsLean.N.L
  | 0, _ => .cut
  | _ + 1, _ => .succ .zero

theorem rootsOK_swap (r : List Nat → GTerm) : RootsOK swapCtx r := fun _ _ h => nomatch h

theorem swapT_supp : ∀ n, Supp ([] ++ swapR) (swapT n)
  | 0 => .choice (by decide) fun k => .choice (by decide) fun _ => num_supp k
  | _ + 1 => .choice (by decide) fun k => .choice (by decide) fun _ => num_supp k
where
  num_supp : ∀ k, Supp ([] ++ swapR) (num k)
    | 0 => .zero
    | 1 => .succ .zero
    | _ + 2 => .fail

/-- **Every premise of `CmpF.caseRec` but `Refines` holds** for the case over the swap: the
scrutinee is complete (at fuel 0, reading the environment), supported by the inherited roots at
every fuel, and the branches are complete, refining and monotone. -/
theorem swap_premises :
    CmpF swapCtx swapR swapEnv (.var .here) swapT ∧
    (SuppEnv swapR swapEnv → ∀ i, Supp ([] ++ swapR) (swapT i)) ∧
    CmpF swapCtx ([] ++ swapR) swapEnv .nzero swapTZ ∧ Refines swapTZ ∧
    (∀ p, CmpF swapCtx ([] ++ swapR) (.cons p swapEnv) (.succ .nzero) fun j => swapTF j p) ∧
    BodyMono swapTF := by
  refine ⟨Cmp.toF (n := 0) (Cmp.var .here), fun _ => swapT_supp, Cmp.toF (n := 1) Cmp.nzero,
    ?_, fun _ => Cmp.toF (n := 1) (Cmp.succ Cmp.nzero), ?_⟩
  · intro n m h
    match n, m, h with
    | 0, _, _ => exact .cut _
    | _ + 1, _ + 1, _ => exact Approx.refl _
  · intro j k _ _ h _
    match j, k, h with
    | 0, _, _ => exact .cut _
    | _ + 1, _ + 1, _ => exact Approx.refl _

theorem swap_case_supp (n : Nat) :
    Supp swapR (caseL n (swapTZ n) (swapTF n) (swapT n)) := by
  have hz : Supp swapR (swapTZ n) := by cases n <;> constructor
  have hf : ∀ p, Supp swapR p → Supp swapR (swapTF n p) := by
    intro _ _; cases n
    · exact .cut
    · exact .succ .zero
  exact Supp.caseL hz hf n (swapT_supp n)

theorem pval_swap_case_zero :
    pval (val rSwap) (caseL 0 (swapTZ 0) (swapTF 0) (swapT 0)) = .bot := rfl

theorem pval_swap_case_succ (n : Nat) :
    pval (val rSwap) (caseL (n + 1) (swapTZ (n + 1)) (swapTF (n + 1)) (swapT (n + 1))) =
      .succ .nzero := rfl

/-- **L3: pairing over the swap fails.** The case over `swapT` is not complete for its source,
although every premise of `CmpF.caseRec` except `Refines swapT` holds (`swap_premises`). The
observation that fails: under the history `a = 0, b = 1` the source derives `0`; every assignment
that keeps the inherited `a` and `b` gives `⊥` at fuel 0 and `1` at every larger fuel. -/
theorem swap_case_not_cmpF :
    ¬ CmpF swapCtx swapR swapEnv swapSrc fun k => caseL k (swapTZ k) (swapTF k) (swapT k) := by
  intro h
  have hρ : Env.Le (.cons Val.nzero .nil) (envOf (val rSwap) swapEnv) :=
    Env.Le.cons (by rw [pval_swapT_zero]; exact Le.nzero) (fun _ x => nomatch x)
  have hτ : SuppEnv swapR swapEnv := ⟨swapT_supp 0, trivial⟩
  have hd : Derives (.cons Val.nzero .nil) swapSrc .nzero :=
    Derives.caseNat_iff.mpr (.inr (.inl ⟨Derives.var_iff.mpr Le.nzero,
      Derives.nzero_iff.mpr Le.nzero⟩))
  obtain ⟨n, r', -, ha, hle⟩ := h hτ rSwap _ _ (rootsOK_swap _) hρ hd
  rw [← pval_agree ha (swap_case_supp n)] at hle
  cases n with
  | zero => rw [pval_swap_case_zero] at hle; exact nomatch hle
  | succ n => rw [pval_swap_case_succ] at hle; exact nomatch hle

/-! ## Pins -/

/-- info: 'Cleap.Bridge.StableIdentity.swap_case_not_cmpF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swap_case_not_cmpF

/-- info: 'Cleap.Bridge.StableIdentity.swapT_exposes' depends on axioms: [propext] -/
#guard_msgs in #print axioms swapT_exposes

end StableIdentity

end Cleap.Bridge
