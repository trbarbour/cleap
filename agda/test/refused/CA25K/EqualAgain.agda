{-# OPTIONS --safe --cubical-compatible #-}

-- Two pages that differ for 2 transitions don't differ for 3. So nothing can be concluded
-- from a larger page.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA25K.EqualAgain where

open import Kics.Base
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA25K.Controls

opaque
  unfolding more more-is moreᶜ

  accepted : agreeing list compressed 2 (start list (sooner 7)) (start compressed (later 7)) ≡ true ∷ true ∷ false ∷ []
  accepted = refl

  refused : agreeing list compressed 3 (start list (sooner 7)) (start compressed (later 7)) ≡ true ∷ true ∷ false ∷ false ∷ []
  refused = refl
