{-# OPTIONS --safe --cubical-compatible #-}

-- After an answer at once the search is over, and 1 is the least credit. After no answer it isn't, and 8 is.
-- expect: UnequalTerms
-- because: 8 != 1 of type Nat
module CA37M.LessThanLeast where

open import Kics.Base
open import CA35M.Controls using (yes ; no ; one-each)
open import CA37M.Places

over : credit 3 0 [] (yes ∷ []) (one-each 3) ≡ just 1
over = refl

still-open : credit 3 0 [] (no ∷ []) (one-each 3) ≡ just 1
still-open = refl
