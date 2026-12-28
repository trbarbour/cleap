{-# OPTIONS --safe --cubical-compatible #-}

-- One of two sessions clears a part. A copy for that one costs a place, while the other one keeps all three. Named together, both have one place.
-- expect: UnequalTerms
-- because: 4 != 1 of type Nat
module CA32L.CopyFrees where

open import Kics.Base
open import CA30K.Pool using (clear)
open import CA32L.Controls using (two-share ; charged ; _then_)
open import CA32L.Thrift using (each ; together)

accepted : charged 2 9 (two-share then together 1 (0 ∷ []) (true ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 1 ∷ []
accepted = refl

refused : charged 2 9 (two-share then each (clear 1 (true ∷ [])) ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 1 ∷ []
refused = refl
