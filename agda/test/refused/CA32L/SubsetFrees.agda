{-# OPTIONS --safe --cubical-compatible #-}

-- Two of three sessions name themselves. The third one keeps the index, so its three places stay. If all three are named, they go.
-- expect: UnequalTerms
-- because: 3 != 0 of type Nat
module CA32L.SubsetFrees where

open import Kics.Base
open import CA32L.Controls using (three ; charged ; _then_)
open import CA32L.Thrift using (together)

accepted : charged 3 9 (three then together 1 (0 ∷ 2 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ []
accepted = refl

refused : charged 3 9 (three then together 1 (2 ∷ []) [] ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ []
refused = refl
