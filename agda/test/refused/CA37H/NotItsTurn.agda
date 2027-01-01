{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37H: with an interval of four the parts aren't brought up to date after three solves.
-- expect: UnequalTerms
-- because: !=
module CA37H.NotItsTurn where

open import Kics.Base
open import CA37H.Controls
open import CA37H.Paced

accepted : its-pace-after (each-of 4) 4 ≡ passing 3 3 false
accepted = refl

refused : its-pace-after (each-of 4) 3 ≡ passing 3 3 false
refused = refl
