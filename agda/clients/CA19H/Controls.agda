{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19H, closed cases with expected results written by hand.
module CA19H.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA11H.Workload using (tied; result)
open import CA15E.Prune using (walked)
open import CA18B.Payment using (pruned; settled-report)
open import CA19H.Rule
open import CA19H.Direct
open import CA19H.Right
open import CA19H.Early using (outcome-of)

------------------------------------------------------------------------
-- 1. Bounds of zero. Without any coin no fuel is needed, and nothing is paid but nothing.

no-coins : (direct 0 0 0 9 0 ≡ outcome ((0 , 0) ∷ []) exhausted) × (direct 1 0 0 9 0 ≡ outcome [] exhausted)
no-coins = refl , refl

one-bound : (direct 2 2 0 9 1 ≡ outcome ((2 , 0) ∷ []) cut) × (direct 2 2 0 9 2 ≡ outcome ((2 , 0) ∷ []) exhausted)
          × (direct 2 0 1 9 0 ≡ outcome [] cut) × (direct 2 0 1 9 1 ≡ outcome ((0 , 1) ∷ []) exhausted)
one-bound = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. The boundary, with four ones and two twos: one unit short, and enough. One unit
-- short, all three payments are there and the outcome is still cut.

boundary : (direct 4 4 2 99 5 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) cut) × (direct 4 4 2 99 6 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted)
boundary = refl , refl

------------------------------------------------------------------------
-- 3. No model. The solver refutes the root, so the walked part is complete at any fuel.
-- The reference is cut below the boundary, and the rule says so.

no-model : (direct 9 4 2 99 5 ≡ outcome [] cut) × (direct 9 4 2 99 6 ≡ outcome [] exhausted) × (walked (pruned 9 4 2 99 5) ≡ exhausted)
no-model = refl , refl , refl

-- A solver without budget changes neither part.
no-budget : direct 9 4 2 0 5 ≡ direct 9 4 2 99 5
no-budget = refl

------------------------------------------------------------------------
-- 4. The recorded case: 241 with 120 ones, 60 twos and fuel 90. Agda computes the direct
-- outcome. The theorem gives the reference's, which takes 100,011 nodes, without them.

recorded : direct 241 120 60 99 90 ≡ outcome [] cut
recorded = refl

recorded-reference : result tied 241 120 60 90 ≡ outcome [] cut
recorded-reference = trans (sym (direct-right 241 120 60 99 90)) recorded

recorded-boundary : (result tied 241 120 60 179 ≡ outcome [] cut) × (result tied 241 120 60 180 ≡ outcome [] exhausted)
recorded-boundary = trans (sym (direct-right 241 120 60 99 179)) refl , trans (sym (direct-right 241 120 60 99 180)) refl

------------------------------------------------------------------------
-- 5. The walking control, CA18B's settling and `direct` are equal by computing. So
-- `refl` doesn't show which of them walks the reference.

not-told-apart : (walking 9 4 2 99 3 ≡ direct 9 4 2 99 3) × (settled-report 9 4 2 99 3 ≡ direct 9 4 2 99 3)
not-told-apart = refl , refl

------------------------------------------------------------------------
-- 6. Outside the rule. Four units with two ones and one two: `early` takes two ones and
-- one two, and rejects one and zero ones before it draws the twos. It is complete with
-- fuel 2. `change` has the same payment there, and is cut.

early-ends : (outcome-of 4 2 1 2 ≡ outcome ((2 , 1) ∷ []) exhausted) × (result tied 4 2 1 2 ≡ outcome ((2 , 1) ∷ []) cut) × (rule 2 1 2 ≡ cut)
early-ends = refl , refl , refl

-- No model at all: the first bound alone is the price.
early-refutes : (outcome-of 5 2 1 1 ≡ outcome [] cut) × (outcome-of 5 2 1 2 ≡ outcome [] exhausted)
early-refutes = refl , refl

-- If the twos are drawn after zero ones, the rule holds again, although two ones are
-- rejected early here.
early-agrees : (outcome-of 1 2 1 2 ≡ outcome [] cut) × (outcome-of 0 2 1 2 ≡ outcome [] cut) × (outcome-of 0 2 1 3 ≡ outcome ((0 , 0) ∷ []) exhausted) × (rule 2 1 2 ≡ cut) × (rule 2 1 3 ≡ exhausted)
early-agrees = refl , refl , refl , refl , refl

private
  ends-differ : exhausted ≡ cut → ⊥
  ends-differ ()

-- So the rule isn't a theorem about payment queries in general.
no-rule-for-early : ((t b c m : Nat) → status (outcome-of t b c m) ≡ rule b c m) → ⊥
no-rule-for-early h = ends-differ (h 4 2 1 2)
