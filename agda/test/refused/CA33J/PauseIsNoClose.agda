{-# OPTIONS --safe --cubical-compatible #-}

-- After a pause with another code the ticket is still there, and nobody closed anything.
-- expect: UnequalTerms
-- because: != closed of type Ended
module CA33J.PauseIsNoClose where

open import Kics.Base
open import CA31J.Controls using (deep-code ; other-code)
open import CA33J.Controls
open import CA33J.Session

accepted : run-of deep-code deep-code (units 1 close) ≡ just (after-one ∷ [] , closed)
accepted = refl

refused : run-of deep-code deep-code (units 1 (pause-for other-code close)) ≡ just (after-one ∷ [] , closed)
refused = refl
