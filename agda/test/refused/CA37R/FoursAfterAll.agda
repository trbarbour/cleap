{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA37R: five blocks are found that share a tuple, and the fours are still said to be paid. That was CA36R's way.
-- expect: UnequalTerms
-- because: 0 != 5 of type Nat
module CA37R.FoursAfterAll where

open import Kics.Base
open import CA36E.Controls using (five-points)
open import CA37F.Controls using (three-are-needed)
open import CA37R.Client using (budget)
open import CA37R.Controls using (count ; fours-paid)

-- Here the five aren't found by anchors of two.
neighbour : fours-paid (count three-are-needed (budget 100 100 0 ∷ [])) ≡ 5
neighbour = refl

refused : fours-paid (count five-points (budget 100 100 0 ∷ [])) ≡ 5
refused = refl
