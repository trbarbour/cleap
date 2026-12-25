{-# OPTIONS --safe --cubical-compatible #-}

-- Two solutions cost 121. The span with both is accepted, and the one that stops at the first of them is not.
-- expect: UnequalTerms
-- because: 60 != 59 of type Nat
module CA13D.TieLeftOut where

open import Kics.Base
open import CA13D.Threshold

accepted : affordable 0 120 120 60 121 ≡ span 0 60 61
accepted = refl

refused : affordable 0 120 120 60 121 ≡ span 0 59 60
refused = refl
