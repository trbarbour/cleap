{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34E: for blocks the upper limit is the smallest triple. For four sets that aren't closed it can be less.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA34E.ForcedZero where

open import Kics.Base
open import CA30R.Ledger using (highest)
open import CA31D.Controls using (odd-sum)
open import CA33E.Interval
open import CA34E.Controls
open import CA34E.Right

accepted : highest (four-limits (numbers-of odd-sum)) ≡ Blocks.smallest-triple {3} (numbers-of odd-sum)
accepted = refl

refused : highest (four-limits four-sets) ≡ Blocks.smallest-triple {3} four-sets
refused = refl
