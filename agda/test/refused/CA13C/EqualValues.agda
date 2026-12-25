{-# OPTIONS --safe --cubical-compatible #-}

-- Both releases give 7. The second one isn't the left occurrence.
-- expect: UnequalTerms
-- because: inr refl != inl refl
module CA13C.EqualValues where

open import Kics.Base
open import CA13C.Controls using (both-sides; module Sevens)

accepted : Sevens.label both-sides {7} (inl refl) ≡ inl refl
accepted = refl

refused : Sevens.label both-sides {7} (inr (inl refl)) ≡ inl refl
refused = refl
