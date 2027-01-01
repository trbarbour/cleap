{-# OPTIONS --safe --cubical-compatible #-}

-- No search ends after two transitions. After three one can.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA37M.TwoEnds where

open import Kics.Base
open import CA37M.Places

after-three : can-end 7 [] 3 ≡ true
after-three = refl

after-two : can-end 7 [] 2 ≡ true
after-two = refl
