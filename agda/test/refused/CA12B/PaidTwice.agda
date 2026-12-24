{-# OPTIONS --safe --cubical-compatible #-}

-- A key that is met again is counted once.
-- expect: UnequalTerms
-- because: 1 != 2
module CA12B.PaidTwice where

open import Kics.Base
open import CA12B.Paths
open import CA12B.Controls using (below)

accepted : fresh [] below (inl tt) ≡ 1
accepted = refl

refused : fresh [] below (inl tt) ≡ 2
refused = refl
