{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37H: the parts are up to date after nine solves, but the pair that cuts them is only answered by the tenth. Working ahead tells nothing earlier.
-- expect: UnequalTerms
-- because: !=
module CA37H.TooFewSolves where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA37H.Controls
open import CA37H.Paced

accepted : at full (each-of 1) (10 ∷ []) ≡ (from-to 24 24 , 2 , 0) ∷ []
accepted = refl

refused : at full (each-of 1) (9 ∷ []) ≡ (from-to 24 24 , 2 , 0) ∷ []
refused = refl
