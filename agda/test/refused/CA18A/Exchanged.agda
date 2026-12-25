{-# OPTIONS --safe --cubical-compatible #-}

-- A certificate with two equal answers exchanged. All that CA10A's interface offers holds of
-- it, also the values. What fails is that it reads, at the second place, the derivation that
-- the honest certificate reads there.
-- expect: UnequalTerms
-- because: false != true
module CA18A.Exchanged where

open import Kics.Base
open import CA10A.Answers using (founded)
open import CA11J.Controls using (draws)
open import CA11J.RoundsCertified using (more-is; answers-by-rounds)
open import CA18A.Controls

opaque
  unfolding swapped more-is

  -- Accepted: of the honest certificate.
  accepted : branches (just (_ , founded (answers-by-rounds draws 0 asked-for) second)) ≡ false ∷ true ∷ true ∷ []
  accepted = refl

  refused : branches (just (_ , founded swapped second)) ≡ false ∷ true ∷ true ∷ []
  refused = refl
