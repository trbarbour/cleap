{-# OPTIONS --safe --cubical-compatible #-}

-- An equal answer at the old position is another occurrence. Only the map that keeps the derivation is right.
-- expect: UnequalTerms
-- because: != inl refl of type
module CA10E.SamePlace where

open import Kics.Base
open import CA10E.Fuel
open import CA10E.Controls using (sevens)

accepted : More.extend [] sevens 1 2 tt {v = 7} (inl refl) ≡ inr (inr (inl refl))
accepted = refl

refused : More.extend [] sevens 1 2 tt {v = 7} (inl refl) ≡ inl refl
refused = refl
