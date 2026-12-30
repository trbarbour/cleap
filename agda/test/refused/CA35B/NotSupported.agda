{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B: "y isn't 1" with x open and up to 2. The interpreter gives no outcome.
-- expect: UnequalTerms
-- because: nothing != just
module CA35B.NotSupported where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA35B.Language
open import CA35B.Run

accepted : interpret [] (y-differs 1 ∷ []) 1 3 0 9 ≡ just (outcome [] exhausted)
accepted = refl

refused : interpret [] (y-differs 1 ∷ []) 2 3 0 9 ≡ just (outcome ((2 , 0) ∷ []) exhausted)
refused = refl
