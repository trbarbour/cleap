{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32H: the first two rows, then the last two, then the first two. If a level may have both
-- halves, the tree keeps the way that the last chunk didn't use. It doesn't end where the two part.
-- expect: UnequalTerms
-- because: 3 != 1 of type Nat
module CA32H.OneWay where

open import Kics.Base
open import CA32H.Controls using (after-chunks)

in-turn : List (List Nat)
in-turn = (0 ∷ 1 ∷ []) ∷ (14 ∷ 15 ∷ []) ∷ (0 ∷ 1 ∷ []) ∷ []

accepted : snd (snd (after-chunks 0 in-turn)) ≡ 1
accepted = refl

refused : snd (snd (after-chunks 1 in-turn)) ≡ 1
refused = refl
