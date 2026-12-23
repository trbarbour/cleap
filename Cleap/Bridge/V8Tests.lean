import Cleap.Bridge.AllocRec
import Cleap.Bridge.CaseRecTests
import Cleap.Bridge.V7Tests

/-!
# Cleap.Bridge.V8Tests: tests M1–M4 and M6 of step V8

doc/TASK-V8.md. Each test checks decisions one by one, at named sites and under named histories,
not by counting outcomes.

* **M1**: two independent binary choices across two recursive steps: four histories, and each
  decision changes the observation with the other fixed.
* **M2**: one allocating result read twice: only the two diagonal histories, under every valuation.
* **M3**: a sibling first exposed at a larger fuel: every earlier site kept with its arities, and
  under every history of the old and new decisions, the old value is kept or completed.
* **M4**: `caseHaz` and step V7's three shapes, re-proved by L1: the generated completeness proofs
  with `CmpF.caseRec` replaced by `CmpF.caseRec_reordered` type-check, and `caseHaz` is paired
  and correct as before.
* **M6**: `#logic_pairing` on L5's recursion is still refused by name.
-/

namespace Cleap.Bridge.V8Tests

open Cleap.Source (Val)
open KicsLean (Valuation GTerm ID Supply)
open KicsLean.N.L (Approx)
open Cleap.Std (val)
open KicsLean (num)
open PVal PairComplete PairCompleteF PairRec AllocRec StableIdentity

/-- A history's observation: the number a value denotes, if it is total. Stated over every type
(as `totN`), so that it recurses structurally: recursion on `Val .nat` alone compiles through
well-founded recursion, which doesn't reduce. -/
def obs : {a : Cleap.Source.Ty} → Val a → Option Nat
  | _, .nzero => some 0
  | _, .succ v => (obs v).map (· + 1)
  | _, _ => none

/-- Exposed sites up to a depth, with their arities: choice nodes reached through successors,
guards and the alternatives each node offers. -/
def sitesTo : Nat → KicsLean.N.L → List (ID × List Nat)
  | 0, _ => []
  | d + 1, .choice i ars alts =>
    (i, ars) :: (List.range ars.length).flatMap fun k => sitesTo d (alts k)
  | d + 1, .succ x => sitesTo d x
  | d + 1, .guard _ _ x => sitesTo d x
  | _, _ => []

/-- A branch decision as a ground term: the `k`-th constructor, of arity 0. -/
def dec (k : Nat) : GTerm := .app k []

/-! ## M1: two independent binary choices across two recursive steps -/

/-- A second allocating step, `(r + 1) <|> (r + 2)`: both branches keep the recursive result, so
every history reads both decisions. -/
def stTwo : StepS := fun _ s _ q =>
  Cleap.choice2 (.prog (1 :: s)) (fun _ => .succ q) fun _ => .succ (.succ q)

/-- The recursion over the numeral `2` at supply `[1]`: two steps, two sites. -/
def m1T : KicsLean.N.L := recLS (fun _ => .zero) stTwo 0 [1] (.succ (.succ .zero))

/-- The two sites: the step at `[1]`, and the step one level down, at `0 :: [1]`. -/
def c₀ : List Nat := [1, 1]
def c₁ : List Nat := [1, 0, 1]

/-- The history `(d₀, d₁)`: `d₀` at the first site, `d₁` at the second. -/
def hist2 (d₀ d₁ : Nat) : List Nat → GTerm := fun c =>
  if c = c₀ then dec d₀ else if c = c₁ then dec d₁ else dec 0

theorem m1_sites : sitesTo 10 m1T = [(.prog c₀, [0, 0]), (.prog c₁, [0, 0]), (.prog c₁, [0, 0])] := by
  decide +kernel

/-- **M1.** The four histories, decision by decision: the value is `2 + d₀ + d₁`. -/
theorem m1_histories :
    obs (pval (val (hist2 0 0)) m1T) = some 2 ∧ obs (pval (val (hist2 0 1)) m1T) = some 3 ∧
    obs (pval (val (hist2 1 0)) m1T) = some 3 ∧ obs (pval (val (hist2 1 1)) m1T) = some 4 := by
  decide +kernel

/-- Each decision is observed: changing either one, the other fixed, changes the value. -/
theorem m1_each_observed : ∀ d e : Fin 2,
    obs (pval (val (hist2 0 e)) m1T) ≠ obs (pval (val (hist2 1 e)) m1T) ∧
    obs (pval (val (hist2 d 0)) m1T) ≠ obs (pval (val (hist2 d 1)) m1T) := by decide +kernel

/-- With `addC`'s own step `(r + 1) <|> 0` over the numeral 2, the history whose first decision
takes its second branch (the `0`) never reads the second decision: three observations. -/
def m1C : KicsLean.N.L := recLS (fun _ => .zero) stC 0 [1] (.succ (.succ .zero))

theorem m1_addC_step :
    obs (pval (val (hist2 0 0)) m1C) = some 2 ∧ obs (pval (val (hist2 0 1)) m1C) = some 1 ∧
    obs (pval (val (hist2 1 0)) m1C) = some 0 ∧ obs (pval (val (hist2 1 1)) m1C) = some 0 := by
  decide +kernel

/-! ## M2: one allocating result read twice -/

/-- One allocating result: `addC 1 0` at supply `[1]`, one site `c₀`. -/
def m2A : KicsLean.N.L := recLS (fun _ => .zero) stC 0 [1] (.succ .zero)

/-- Read twice: `A + A`, the recursion on one copy with the other as its base. -/
def m2T : KicsLean.N.L := recL (fun _ => m2A) (fun _ _ r => .succ r) 0 m2A

/-- One site, however often the result is read. -/
theorem m2_sites : (sitesTo 10 m2T).eraseDups = [(.prog c₀, [0, 0])] := by decide +kernel

theorem choose_lt_two (σ : Valuation) (k : Nat) (h : KicsLean.choose σ (.prog c₀) [0, 0] = some k) :
    k < 2 := by
  unfold KicsLean.choose at h
  split at h
  · cases h; rename_i h; exact (List.getElem?_eq_some_iff.mp (KicsLean.nth_eq _ _ ▸ h)).1
  · cases h

/-- **M2.** Under every valuation the doubled result is `⊥`, `0 + 0` or `1 + 1`: the decision at
`c₀` is made once and read by both copies, never `0 + 1`. -/
theorem m2_diagonal (σ : Valuation) : obs (pval σ m2T) = none ∨ obs (pval σ m2T) = some 0 ∨
    obs (pval σ m2T) = some 2 := by
  unfold m2T m2A
  rcases h : KicsLean.choose σ (.prog c₀) [0, 0] with _ | _ | _ | k <;> simp only [c₀] at h
  · simp only [recL, recG, recLS, recGS, stC, Cleap.choice2, KicsLean.NonDet.choice, pval, h, obs]
    simp
  · simp only [recL, recG, recLS, recGS, stC, Cleap.choice2, KicsLean.NonDet.choice, pval, h, obs]
    simp
  · simp only [recL, recG, recLS, recGS, stC, Cleap.choice2, KicsLean.NonDet.choice, pval, h, obs]
    simp
  · exact absurd (choose_lt_two σ _ h) (by omega)

/-- Both diagonal histories occur. -/
theorem m2_both : obs (pval (val (hist2 0 0)) m2T) = some 2 ∧
    obs (pval (val (hist2 1 0)) m2T) = some 0 := by decide +kernel

/-! ## M3: a sibling first exposed at a larger fuel -/

/-- Fuel 1 exposes the unknown's narrowing, the first step site and the narrowing of the unknown's
predecessor; fuel 2 adds the sibling step site `c₁` and the next narrowing. -/
theorem m3_sites :
    sitesTo 20 (allocT 1 []) = [(.prog [0], [0, 1]), (.prog c₀, [0, 0]), (.arg 0 (.prog [0]), [0, 1])] ∧
    sitesTo 20 (allocT 2 []) = [(.prog [0], [0, 1]), (.prog c₀, [0, 0]),
      (.arg 0 (.prog [0]), [0, 1]), (.prog c₁, [0, 0]), (.arg 0 (.arg 0 (.prog [0])), [0, 1])] := by
  decide +kernel

/-- Every site exposed at fuel 1 is exposed at fuel 2, with the same arities (L4). -/
theorem m3_old_sites_kept {j : ID} {bs : List Nat} (h : Exposes (allocT 1 []) j bs) :
    Exposes (allocT 2 []) j bs :=
  (allocT_stable.2.1 (Nat.le_succ 1)) h

/-- A history: the unknown's value `x`, the first step's decision `d₀`, the sibling's `d₁`. -/
def hist3 (x d₀ d₁ : Nat) : List Nat → GTerm := fun c =>
  if c = [0] then num x else if c = c₀ then dec d₀ else if c = c₁ then dec d₁ else dec 0

/-- The table of histories: `(x, d₀, d₁)`, the observation at fuel 1 and at fuel 2. -/
def m3Table : List (Nat × Nat × Nat × Option Nat × Option Nat) :=
  (List.range 3).flatMap fun x => (List.range 2).flatMap fun d₀ => (List.range 2).map fun d₁ =>
    (x, d₀, d₁, obs (pval (val (hist3 x d₀ d₁)) (allocT 1 [])),
      obs (pval (val (hist3 x d₀ d₁)) (allocT 2 [])))

/-- **M3.** Decision by decision: under each of the twelve histories, a value seen at fuel 1 is
the value at fuel 2; the old decisions keep their meaning whatever the sibling decides. -/
theorem m3_kept : m3Table.all (fun (_, _, _, v₁, v₂) => v₁.isNone || v₁ == v₂) = true := by
  decide +kernel

/-- The table, history by history. -/
theorem m3_table : m3Table =
    [(0, 0, 0, some 0, some 0), (0, 0, 1, some 0, some 0), (0, 1, 0, some 0, some 0),
     (0, 1, 1, some 0, some 0), (1, 0, 0, none, some 2), (1, 0, 1, none, some 2),
     (1, 1, 0, some 0, some 0), (1, 1, 1, some 0, some 0), (2, 0, 0, none, none),
     (2, 0, 1, none, some 1), (2, 1, 0, some 0, some 0), (2, 1, 1, some 0, some 0)] := by
  decide +kernel

/-- The sibling's decision is observed at fuel 2 and not at fuel 1: with `x = 2, d₀ = 0`, fuel 1
gives no value, and at fuel 2 the sibling's second branch gives `1` while its first needs more
fuel. -/
theorem m3_sibling :
    obs (pval (val (hist3 2 0 1)) (allocT 1 [])) = none ∧
    obs (pval (val (hist3 2 0 0)) (allocT 2 [])) = none ∧
    obs (pval (val (hist3 2 0 1)) (allocT 2 [])) = some 1 := by decide +kernel

/-- And the history `x = 1, d₀ = 1` keeps its value `0` from fuel 1, whatever `d₁` is. -/
theorem m3_old_value :
    obs (pval (val (hist3 1 1 0)) (allocT 1 [])) = some 0 ∧
    obs (pval (val (hist3 1 1 1)) (allocT 2 [])) = some 0 := by decide +kernel

/-! ## M4: `caseHaz` and step V7's shapes, by L1 -/

open Lean Meta in
/-- Re-check a generated completeness proof with every use of `CmpF.caseRec` replaced by L1,
`CmpF.caseRec_reordered`, and add it as the theorem `tgt` with the same statement. Fails if the
proof doesn't use `CmpF.caseRec`. -/
def reproveByL1 (src tgt : Name) : MetaM Unit := do
  let info ← getConstInfo src
  let some v := info.value? (allowOpaque := true) | throwError "{src} has no value"
  unless v.getUsedConstants.contains ``CaseRec.CmpF.caseRec do
    throwError "{src} doesn't apply CmpF.caseRec"
  let v' := v.replace fun e =>
    if e.isConstOf ``CaseRec.CmpF.caseRec then
      some (mkConst ``CaseRecIndexed.CmpF.caseRec_reordered e.constLevels!)
    else none
  if v'.getUsedConstants.contains ``CaseRec.CmpF.caseRec then throwError "replacement incomplete"
  addDecl (.thmDecl { name := tgt, levelParams := info.levelParams, type := info.type, value := v' })

run_meta reproveByL1 ``CaseRecTests.caseHaz.cmpF `Cleap.Bridge.V8Tests.caseHaz_cmpF_L1
run_meta reproveByL1 ``V7Tests.shareHaz.cmpF `Cleap.Bridge.V8Tests.shareHaz_cmpF_L1
run_meta reproveByL1 ``V7Tests.failHaz.cmpF `Cleap.Bridge.V8Tests.failHaz_cmpF_L1
run_meta reproveByL1 ``V7Tests.nestArg.cmpF `Cleap.Bridge.V8Tests.nestArg_cmpF_L1

/-- The four re-proved halves have the generated statements. -/
example : CmpF CaseRecTests.caseHaz.ctx [] .nil (source% CaseRecTests.caseHaz)
    fun n => (CaseRecTests.caseHaz.L n KicsLean.Supply.root).toRef := caseHaz_cmpF_L1
example : CmpF V7Tests.shareHaz.ctx [] .nil (source% V7Tests.shareHaz)
    fun n => (V7Tests.shareHaz.L n KicsLean.Supply.root).toRef := shareHaz_cmpF_L1
example : CmpF V7Tests.failHaz.ctx [] .nil (source% V7Tests.failHaz)
    fun n => (V7Tests.failHaz.L n KicsLean.Supply.root).toRef := failHaz_cmpF_L1
example : CmpF V7Tests.nestArg.ctx [] .nil (source% V7Tests.nestArg)
    fun n => (V7Tests.nestArg.L n KicsLean.Supply.root).toRef := nestArg_cmpF_L1

/-- **M4.** `caseHaz` paired as before, with its completeness half by L1. -/
theorem caseHaz_paired_L1 : AtomPaired.SourceLevelA CaseRecTests.caseHaz.ctx
    (source% CaseRecTests.caseHaz) AtomPaired.encNat
    fun n s => (CaseRecTests.caseHaz.L n s).toRef :=
  paired_ofF (fun n σ hσ => CaseRecTests.caseHaz_snd n σ hσ) caseHaz_cmpF_L1
    CaseRecTests.caseHaz.natOnly

/-- **M4.** `caseHaz` correct as before, its coverage by L1. -/
theorem caseHaz_correct_L1 : Correct CaseRecTests.caseHaz.ctx defaultSchedule
    (source% CaseRecTests.caseHaz) scalarView CaseRecTests.caseHaz.L :=
  Correct.of_claims CaseRecTests.caseHaz.certified CaseRecTests.caseHaz.sound
    (PairRoute.covered_of_pairing_at defaultSchedule_resource defaultSchedule_leaf
      CaseRecTests.caseHaz.R caseHaz_cmpF_L1 CaseRecTests.caseHaz.natOnly CaseRecTests.caseHaz.good
      CaseRecTests.caseHaz.typed CaseRecTests.caseHaz.keyCons CaseRecTests.caseHaz.legal
      CaseRecTests.caseHaz.bbranching)

/-- info: 'Cleap.Bridge.V8Tests.caseHaz_correct_L1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms caseHaz_correct_L1

/-! ## M6: the emitter keeps its refusal -/

/--
error: #logic_pairing: `Cleap.Bridge.V7Tests.addC.L` takes a supply (its step allocates): the table doesn't read a recursion that allocates (step V7 W8, Q25). The premise such a family would need, its support at every fuel (`hts` of `CmpF.caseRec`, `hzs`/`hfs` of `CmpF.recNat`), isn't generated for it
-/
#guard_msgs in
#logic_pairing V7Tests.allocHaz

end Cleap.Bridge.V8Tests
