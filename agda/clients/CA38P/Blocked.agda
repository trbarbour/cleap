{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38P: why the types of the landed functions aren't enough. They say that an answer is right, but there can be two right answers, and the route
-- theorems are about the one that is found. So each of the three functions needs a statement of its own.
module CA38P.Blocked where

open import Kics.Base
open import Kics.Bag using (sym)
open import CA31A.Stock using (yes; no)
open import CA34A.Asked using (x-is) renaming (Said to Answers)
open import CA35B.Language
open import CA36A.Select
open import CA36A.Wider using (Single; single-guard; or-pair; decide)
open import CA38P.Statements

------------------------------------------------------------------------
-- 1. `names?`. This function has its type, and for x up to 0 it says "x is 0", which needn't be said.

talkative : (H : Condition) (b : Nat) → Named H b ⊎ No-names H b
talkative H (suc b) = names? H (suc b)
talkative H zero    = by (H 0 0) refl
  where
  by : (a : Bool) → H 0 0 ≡ a → Named H 0 ⊎ No-names H 0
  by true  e = inl (named ((x-is 0 , yes) ∷ []) (λ { zero zero _ _ → sym e ; (suc _) _ () _ ; zero (suc _) _ () }) λ _ → refl)
  by false e = names? H 0

names-differ : (listed (talkative (λ _ _ → true) 0) ≡ just ((x-is 0 , yes) ∷ [])) × (listed (names? (λ _ _ → true) 0) ≡ just [])
names-differ = refl , refl

------------------------------------------------------------------------
-- 2. The exclusion, and the pair. x is at most 2, and neither (2 , 0) nor (2 , 1) is wanted. Names can't say that, but either pair can be the guard.

two : Request
two = not-both 2 0 ∷ not-both 2 1 ∷ []

private
  the-refusal : {H : Condition} {b : Nat} (n : Named H b ⊎ No-names H b) → listed n ≡ nothing → No-names H b
  the-refusal (inl _)  ()
  the-refusal (inr un) _ = un

  refused : No-names (meant two) 2
  refused = the-refusal (names? (meant two) 2) refl

  the-list : {H : Condition} {b : Nat} (n : Named H b ⊎ No-names H b) {l : Answers} → listed n ≡ just l → Named H b
  the-list (inl n) _  = n
  the-list (inr _) ()

  rest-of : (v : Nat) → Request
  rest-of v = without 2 v two

-- One choice for each exclusion
exclusion : Bool → Selected two 2
exclusion true  = inl (by-guard 2 0 (rest-of 0) n h refused , guard-works 2 0 (rest-of 0) n h refused)
  where n = the-list (names? (meant (rest-of 0)) 2) refl
        h = guarded 2 0 two (inl refl)
exclusion false = inl (by-guard 2 1 (rest-of 1) n h refused , guard-works 2 1 (rest-of 1) n h refused)
  where n = the-list (names? (meant (rest-of 1)) 2) refl
        h = guarded 2 1 two (inr (inl refl))

pair : Bool → Single (meant two) 2
pair true  = single-guard 2 0 (tt , tt) refl (the-list (names? (or-pair 2 0 (meant two)) 2) refl)
pair false = single-guard 2 1 (tt , tt) refl (the-list (names? (or-pair 2 1 (meant two)) 2) refl)

-- The guard's second number
guard-of : Maybe Pair-and-names → Maybe Nat
guard-of (just (_ , v , _)) = just v
guard-of nothing            = nothing

exclusions-differ : (guard-of (planned (exclusion true)) ≡ just 0) × (guard-of (planned (exclusion false)) ≡ just 1)
exclusions-differ = refl , refl

pairs-differ : {P : Set} → (guard-of (beside-it {H = meant two} {P = P} (inr (inl (pair true)))) ≡ just 0) × (guard-of (beside-it {H = meant two} {P = P} (inr (inl (pair false)))) ≡ just 1)
pairs-differ = refl , refl

-- The landed functions take the first one. A computation sees that for one request. For all requests it needs a statement.
landed : (guard-of (planned (select two 2)) ≡ just 0) × (guard-of (beside-it (decide (meant two) 2)) ≡ just 0)
landed = refl , refl
