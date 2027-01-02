{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a positive answer for two blocks says that they share nothing
-- expect: UnequalTerms
-- because: false != true
module CA38H.PositiveIsZero where

open import Kics.Base
open import CA38G.Labels using (single)
open import CA38H.View

asked-with : Nat → Bool
asked-with k = apart {2} (from-answers ((two 0 1 , k) ∷ [])) (single 1) (single 0)

accepted : asked-with 0 ≡ true
accepted = refl

refused-one : asked-with 4 ≡ true
refused-one = refl
