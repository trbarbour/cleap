{-# OPTIONS --safe --cubical-compatible #-}

-- The list begins with the most ones. The same payments the other way round are another outcome.
-- expect: UnequalTerms
-- because: 3 != 1
module CA12D.OtherOrder where

open import Kics.Base
open import Kics.Runtime
open import CA12D.Replay

accepted : reference 5 3 2 5 ≡ outcome ((3 , 1) ∷ (1 , 2) ∷ []) exhausted
accepted = refl

refused : reference 5 3 2 5 ≡ outcome ((1 , 2) ∷ (3 , 1) ∷ []) exhausted
refused = refl
