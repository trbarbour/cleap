{-# OPTIONS --safe --cubical-compatible #-}

-- The two proofs of `x or y` for one row are different, though the row is the same. Counting proofs counts that row twice.
-- expect: UnequalTerms
-- because: inl refl != inr refl
module CA18H.ProofsAreRows where

open import Kics.Base
open import Kics.Bag using (_≅_)
open import CA18H.Controls

accepted : fst (_≅_.from three-proved a) ≡ fst (_≅_.from three-proved b)
accepted = refl

refused : _≅_.from three-proved a ≡ _≅_.from three-proved b
refused = refl
