{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32N: a call is claimed to find keys that were promised and never looked for.
-- expect: UnequalTerms
-- because: miss != hit
module CA32N.PromiseIsNoSummary where

open import Kics.Base
open import CA32N.Controls
open import CA32N.Shelf
open Roomy

accepted : did (first (for-later 8) ∷ settling ∷ first nothing-kept ∷ []) ≡ (miss , 0 , 1 , 8 , 8) ∷ (settled , 5 , 1 , 2 , 5) ∷ (hit , 0 , 1 , 2 , 5) ∷ []
accepted = refl

refused : did (first (for-later 8) ∷ first nothing-kept ∷ []) ≡ (miss , 0 , 1 , 8 , 8) ∷ (hit , 0 , 1 , 8 , 8) ∷ []
refused = refl
