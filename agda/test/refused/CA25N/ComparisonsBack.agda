{-# OPTIONS --safe --cubical-compatible #-}

-- The comparisons are given back before each call, and only the first call's are counted.
-- expect: UnequalTerms
-- because: 18 != 6 of type Nat
module CA25N.ComparisonsBack where

open import Kics.Base
open import CA25N.Controls
open import CA25N.Purse
open import CA25N.Restored
open import CA25N.Series

accepted : total (used-by as-left whole (purse 100 6) (purse 100 6) bads) ≡ purse 10 6
accepted = refl

refused : total (used-by comparisons-again whole (purse 100 6) (purse 100 6) bads) ≡ purse 30 6
refused = refl
