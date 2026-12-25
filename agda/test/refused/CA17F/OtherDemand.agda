{-# OPTIONS --safe --cubical-compatible #-}

-- The forms agree when the demands match. A request with one transition less is another one.
-- expect: UnequalTerms
-- because: [] != 0 ∷ []
module CA17F.OtherDemand where

open import Kics.Base
open import CA17F.Controls using (small)
open import CA17F.Requests

accepted : got′ (fixed 1 9 small) ≡ got (plain 1 9 small)
accepted = refl

refused : got (plain 1 8 small) ≡ got′ (fixed 1 9 small)
refused = refl
