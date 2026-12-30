{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K: planes 0 and 1 are known to be parallel. A triple with both is free, so the queue pays two of the four, not all.
-- expect: UnequalTerms
-- because: 2 != 4 of type Nat
module CA35K.FreeIsPaid where

open import Kics.Base
open import CA34H.Cliques using (four)
open import CA35K.Controls

accepted : Seen.queued (Z.after-turns (Z.all-of (four p₀ p₃ p₅ p₁ ∷ []) ∷ Z.second 9 ∷ [])) ≡ 2
accepted = refl

refused : Seen.queued (Z.after-turns (Z.all-of (four p₀ p₃ p₅ p₁ ∷ []) ∷ Z.second 9 ∷ [])) ≡ 4
refused = refl
