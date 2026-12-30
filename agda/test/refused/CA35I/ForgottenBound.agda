{-# OPTIONS --safe --cubical-compatible #-}

-- Queries whose numbers leave out the bound of z. A text would then open the search of another
-- bound. The proof that numbers lead back to their query fails. `CA35I.Bundles.there-and-back`
-- is the neighbour that is accepted.
-- expect: UnequalTerms
-- because: zero != c of type Nat
module CA35I.ForgottenBound where

open import Kics.Base
open import CA35I.Bundles using (Bundle; bundle)

two-of : Bundle → List Nat
two-of (bundle b t c) = b ∷ t ∷ []

from-two : List Nat → Maybe Bundle
from-two (b ∷ t ∷ []) = just (bundle b t 0)
from-two _            = nothing

back : (q : Bundle) → from-two (two-of q) ≡ just q
back (bundle b t c) = refl
