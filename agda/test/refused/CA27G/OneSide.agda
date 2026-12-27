{-# OPTIONS --safe --cubical-compatible #-}

-- A path drew the first key, so its two sides hold different paths. With one index for both, number 2 gets the route and result of the side false. Where only the second key is drawn, one index is right.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA27G.OneSide where

open import Kics.Base
open import CA24L.Controls using (xy ; second-first ; first-only)
open import CA25F.Select using (selected)
open import CA27G.Controls using (shared-answer)

accepted : shared-answer second-first 2 ≡ selected 2 xy 1 [] second-first 2
accepted = refl

refused : shared-answer first-only 2 ≡ selected 2 xy 1 [] first-only 2
refused = refl
