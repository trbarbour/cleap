{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34R: 0 can't be dropped for the even sums, although no triple is empty. Nothing is in all four there.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA34R.ZeroDropped where

open import Kics.Base
open import CA31D.Controls using (even-sum)
open import CA34E.Right using (numbers-of)
open import CA34R.Zero

accepted : left-over (numbers-of even-sum) ≡ 0 ∷ 1 ∷ []
accepted = refl

refused : left-over (numbers-of even-sum) ≡ 1 ∷ []
refused = refl
