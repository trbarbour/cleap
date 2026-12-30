{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B: the name that excludes x = y = 1 is used in place of the guard. It takes x = y = 2 too.
-- expect: UnequalTerms
-- because: != []
module CA35B.NameForGuard where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA35B.Language
open import CA35B.Run
open import CA35B.Controls

accepted : interpret [] (not-both 1 1 ∷ []) 2 4 0 9 ≡ just (renamed 4 0 9)
accepted = refl

refused : interpret [] (not-both 1 1 ∷ []) 2 7 0 9 ≡ just (renamed 7 0 9)
refused = refl
