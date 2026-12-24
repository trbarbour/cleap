{-# OPTIONS --safe --cubical-compatible #-}

-- The bounds add up to what the search needs. With one unit less it is cut, though the only way to pay 4 is there already.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA11H.ShortOnFuel where

open import Kics.Base
open import Kics.Runtime
open import CA11H.Workload

accepted : result tied 4 2 1 3 ≡ outcome ((2 , 1) ∷ []) exhausted
accepted = refl

refused : result tied 4 2 1 2 ≡ outcome ((2 , 1) ∷ []) exhausted
refused = refl
