{-# OPTIONS --safe --cubical-compatible #-}

-- `letFresh = let x = fresh coin in x + x` doesn't have the entry that its text suggests.
-- expect: UnequalTerms
-- because: letFreshᴱ ≡ Hand.sharedCoin
module CA12H.LetIsNoBinding where

open import Kics.Base
open import Kics.Examples
open import CA12H.Entries using (sourceOf)
import CA12H.Expected as Hand

control : sourceOf links boundFresh ≡ Hand.sharedCoin
control = refl

wrong : sourceOf links letFresh ≡ Hand.sharedCoin
wrong = refl
