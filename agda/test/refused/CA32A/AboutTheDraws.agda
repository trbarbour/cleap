{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32A: the theorem for other decisions is claimed for one about the first draw. No to four
-- short pieces takes away the pair (4 , 0).
-- expect: UnequalTerms
-- because: 0 != 4
module CA32A.AboutTheDraws where

open import Agda.Builtin.Nat using (_*_)
open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (joined-after)
open import CA32A.Loops
open import CA32A.Problems

accepted : joined-after 9 4 4 2 6 (([] , true) ∷ []) ≡ outcome (filled-in (4 *_) 4 4 2 6) exhausted
accepted = refl

refused : joined-after 9 4 4 2 6 ((for-x , true) ∷ []) ≡ outcome (filled-in (4 *_) 4 4 2 6) exhausted
refused = refl
