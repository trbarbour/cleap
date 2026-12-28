{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32B: a charge of one, claimed to be answered as a charge of two.
-- expect: UnequalTerms
-- because: (zero , 1) ∷ [] ++ [] != []
module CA32B.WrongOffer where

open import Kics.Base
open import CA31A.Stock using (ask-joined; ask-heavy)
open import CA32B.Dispatch

accepted : ask-any 9 4 0 1 1 1 ≡ ask-joined 9 4 0 1 1
accepted = refl

refused : ask-any 9 4 0 1 1 1 ≡ ask-heavy 9 4 0 1 1
refused = refl
