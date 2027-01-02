{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Tied cost cannot reverse the second guard.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA39C.Later where

open import Kics.Base
open import CA35B.Language using (meant)
open import CA38B.Fast using (quick-two)
open import CA39C.Controls

neighbour : quick-two (meant needs-two) 2 ≡ just preferred
neighbour = refl

refused : quick-two (meant needs-two) 2 ≡ just other
refused = refl
