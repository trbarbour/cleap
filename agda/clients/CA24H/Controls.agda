{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24H, closed cases with results written by hand, and faulty rules. `result` is the
-- generated search, `direct` the arithmetic.
module CA24H.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (Outcome; outcome; answers; cut; exhausted)
open import CA13D.Arithmetic using (_≤ᵇ_; choose)
open import CA19H.Rule using (rule)
open import CA23N.Query using (result)
open import CA23N.Line using (exchanged)
open import CA24H.Even

-- 3 with up to four of each: nothing, the two ends at the fuel 6, then all. The list is
-- whole at the fuel 7, but only at 8 the search has ended.
by-fuel : (direct 3 4 4 5 ≡ outcome [] cut) × ((direct 3 4 4 6 ≡ outcome ((3 , 0) ∷ (0 , 3) ∷ []) cut)
        × ((direct 3 4 4 7 ≡ outcome ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []) cut)
        × (direct 3 4 4 8 ≡ outcome ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []) exhausted)))
by-fuel = refl , refl , refl , refl

searched-too : (result 3 4 4 5 ≡ outcome [] cut) × ((result 3 4 4 6 ≡ outcome ((3 , 0) ∷ (0 , 3) ∷ []) cut)
             × ((result 3 4 4 7 ≡ outcome ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []) cut)
             × (result 3 4 4 8 ≡ outcome ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []) exhausted)))
searched-too = refl , refl , refl , refl

-- Target 0: both numbers are 0, and that needs the fuel for both bounds.
target-zero : (direct 0 2 3 4 ≡ outcome [] cut) × (direct 0 2 3 5 ≡ outcome ((0 , 0) ∷ []) exhausted)
target-zero = refl , refl

-- One pair only: the largest target. A pair without a 0 comes with the last unit but one.
singleton : (direct 5 2 3 1 ≡ outcome [] cut) × ((direct 5 2 3 2 ≡ outcome ((2 , 3) ∷ []) cut) × ((direct 5 2 3 5 ≡ outcome ((2 , 3) ∷ []) exhausted) × (direct 6 2 3 9 ≡ outcome [] exhausted)))
singleton = refl , refl , refl , refl

-- Unequal bounds: 3 with one x and up to four y. At the partial fuel one pair with a 0 is there, and
-- with 4 and more all.
unequal : (direct 3 1 4 3 ≡ outcome ((0 , 3) ∷ []) cut) × ((direct 3 1 4 4 ≡ outcome ((1 , 2) ∷ (0 , 3) ∷ []) cut) × (direct 3 4 1 4 ≡ outcome ((3 , 0) ∷ (2 , 1) ∷ []) cut))
unequal = refl , refl , refl

-- The exchanged request has the list from its other end.
swapped : answers (direct 3 4 1 4) ≡ exchanged (answers (direct 3 1 4 4))
swapped = refl

-- An odd target has two pairs in the middle, and an even one has one that is its own partner.
odd-and-even : (direct 5 3 3 6 ≡ outcome ((3 , 2) ∷ (2 , 3) ∷ []) exhausted) × (direct 4 3 3 6 ≡ outcome ((3 , 1) ∷ (2 , 2) ∷ (1 , 3) ∷ []) exhausted)
odd-and-even = refl , refl

-- The first and the last one, also if neither has a 0
first-and-last : (outer-pairs 4 3 3 6 ≡ (3 , 1) ∷ (1 , 3) ∷ []) × ((outer-pairs 3 4 4 6 ≡ (3 , 0) ∷ (0 , 3) ∷ []) × ((outer-pairs 5 2 3 5 ≡ (2 , 3) ∷ []) × (outer-pairs 0 2 3 4 ≡ [])))
first-and-last = refl , refl , refl , refl

-- A million pairs between the two, and none of them made
far-ends : outer-pairs 1000000 2000000 2000000 4000000 ≡ (1000000 , 0) ∷ (0 , 1000000) ∷ []
far-ends = refl

------------------------------------------------------------------------
-- 1. The pairs with a 0 are not the first and the last answer at every fuel.

zeros-wrong : ((t b c m : Nat) → zeros t b c ≡ outer (answers (result t b c m))) → ⊥
zeros-wrong h = apart (h 4 3 3 6)
  where
  apart : [] ≡ (3 , 1) ∷ (1 , 3) ∷ [] → ⊥
  apart ()

zeros-there : zeros 3 4 4 ≡ outer (answers (result 3 4 4 6))
zeros-there = refl

-- 2. No list between nothing and the whole one

no-middle : (t b c m : Nat) → List (Nat × Nat)
no-middle t b c m = choose (suc (suc (b + c)) ≤ᵇ (m + t)) (pairs t b c) []

no-middle-wrong : ((t b c m : Nat) → no-middle t b c m ≡ answers (result t b c m)) → ⊥
no-middle-wrong h = apart (h 3 4 4 6)
  where
  apart : [] ≡ (3 , 0) ∷ (0 , 3) ∷ [] → ⊥
  apart ()

no-middle-same : (no-middle 3 4 4 5 ≡ answers (result 3 4 4 5)) × (no-middle 3 4 4 7 ≡ answers (result 3 4 4 7))
no-middle-same = refl , refl

-- 3. A list that is whole doesn't say that the search has ended.

whole-is-end : ((t b c m : Nat) → answers (result t b c m) ≡ pairs t b c → result t b c m ≡ outcome (pairs t b c) exhausted) → ⊥
whole-is-end h = apart (h 3 4 4 7 refl)
  where
  apart : result 3 4 4 7 ≡ outcome (pairs 3 4 4) exhausted → ⊥
  apart ()
