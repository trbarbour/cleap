{-# OPTIONS --safe --cubical-compatible #-}

-- The two programs have trees of one shape with the same leaves. The second look is
-- at another draw.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA12H.OtherDraw where

open import Kics.Base
open import Kics.Examples
open import CA12H.Entries using (programOf)
open import CA12H.Origins using (origins)
import CA12H.Expected as Hand

control : origins (observeNat (programOf links freshCoins [])) ≡ Hand.freshCoins-origins
control = refl

wrong : origins (observeNat (programOf links freshCoins [])) ≡ Hand.sharedCoin-origins
wrong = refl
