{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33H: eight numbers, each in another part of the rows. If a half needs two numbers, there are at
-- most four ways, and so three levels with both halves. If one number is enough, there are more.
-- expect: UnequalTerms
-- because: 7 != 3 of type Nat
module CA33H.TooFewUses where

open import Kics.Base
open import CA32H.Size using (measured ; halvings)
open import CA33H.Controls using (now ; spread-out)

accepted : measured halvings 4 4 zero (now 4 2 spread-out) ≡ 3
accepted = refl

refused : measured halvings 4 4 zero (now 4 1 spread-out) ≡ 3
refused = refl
