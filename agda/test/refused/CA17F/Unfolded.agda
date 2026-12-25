{-# OPTIONS --safe --cubical-compatible #-}

-- A client can't see what `sealed` is, so Agda can't write the search into the client.
-- expect: UnequalTerms
-- because: got (sealed 1 9 small) != 0 ∷ []
module CA17F.Unfolded where

open import Kics.Base
open import CA17F.Controls using (small)
open import CA17F.Requests

-- Accepted, of the transparent form.
accepted : got (plain 1 9 small) ≡ 0 ∷ []
accepted = refl

refused : got (sealed 1 9 small) ≡ 0 ∷ []
refused = refl
