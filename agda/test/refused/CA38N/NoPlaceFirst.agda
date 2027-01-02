{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N: a text has a reference to no place, and it is misspelled. The reference is said to be what it is refused for.
-- expect: UnequalTerms
-- because: unfit CA33I.Together.Unfit.malformed != dangling 8 of
module CA38N.NoPlaceFirst where

open import Kics.Base
open import CA34T.Once using (dangling ; encode)
open import CA35T.Controls using (text ; first)
open import CA38N.Controls using (lenient ; zero-before)
open import CA38N.Quick using (decode-shared)

opaque
  unfolding encode decode-shared

  accepted : lenient 5 (text (first ∷ []) (9 ∷ [])) ≡ inl (dangling 8)
  accepted = refl

  refused : lenient 5 (zero-before (text (first ∷ []) (9 ∷ []))) ≡ inl (dangling 8)
  refused = refl
