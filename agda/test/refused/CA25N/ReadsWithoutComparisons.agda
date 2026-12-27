{-# OPTIONS --safe --cubical-compatible #-}

-- The comparisons are gone, and the next pair is read all the same.
-- expect: UnequalTerms
-- because: 10 != 22 of type Nat
module CA25N.ReadsWithoutComparisons where

open import Kics.Base
open import CA25N.Controls
open import CA25N.Purse
open import CA25N.Restored
open import CA25N.Series

accepted : total (bills whole (purse 100 4) goods) ≡ purse 10 4
accepted = refl

refused : total (bills whole (purse 100 4) goods) ≡ purse 22 4
refused = refl
