{-# OPTIONS --safe --cubical-compatible #-}

-- A number that is one transition out of reach, taken for an invalid one.
-- expect: UnequalTerms
-- because: missing 1 != Seen.refused
module CA21D.PendingInvalid where

open import Kics.Base
open import CA21D.Checking using (continue)
open import CA21D.Controls hiding (refused)
import CA21D.Controls as C

opaque
  unfolding continue

  accepted : checked 3 (2 ∷ []) ≡ missing 1
  accepted = refl

  refused : checked 3 (2 ∷ []) ≡ C.refused
  refused = refl
