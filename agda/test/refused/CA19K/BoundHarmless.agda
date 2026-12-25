{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19K: the bound on the translated quota is not the quota. With all answers wanted,
-- the two microsteps too many find the second answer and the end.
-- expect: UnequalTerms
-- because: 2 ∷ [] != []
module CA19K.BoundHarmless where

open import Kics.Base
open import CA19K.Controls using (pair; one-reply)

accepted : one-reply 1 6 pair ≡ one-reply 1 4 pair
accepted = refl

wrong : one-reply 2 6 pair ≡ one-reply 2 4 pair
wrong = refl
