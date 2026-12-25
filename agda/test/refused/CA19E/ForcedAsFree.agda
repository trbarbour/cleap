{-# OPTIONS --safe --cubical-compatible #-}

-- The equality forces one bit. Counted like a free bit it doubles the number.
-- expect: UnequalTerms
-- because: 4 != 8 of type Nat
module CA19E.ForcedAsFree where

open import Kics.Base
open import CA13H.Language using (_≐_)
open import CA18C.Regions using (Entry)
open import CA19E.Count
open import CA19E.Controls

equal : List (Entry 3 2)
equal = narrowed 3 2 0 (inl tt ≐ inr (inl tt) ∷ []) x-and-y

accepted : all-completions equal ≡ 4
accepted = refl

refused : all-completions equal ≡ all-doubled equal
refused = refl
