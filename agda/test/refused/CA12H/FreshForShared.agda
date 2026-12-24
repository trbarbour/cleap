{-# OPTIONS --safe --cubical-compatible #-}

-- The entry of a program with two draws doesn't have the term expected of one draw.
-- expect: UnequalTerms
-- because: freshCoinsᴱ ≡ Hand.sharedCoin
module CA12H.FreshForShared where

open import Kics.Base
open import Kics.Examples
open import CA12H.Entries using (sourceOf)
import CA12H.Expected as Hand

control : sourceOf links freshCoins ≡ Hand.freshCoins
control = refl

wrong : sourceOf links freshCoins ≡ Hand.sharedCoin
wrong = refl
