{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34C: a sum with 5 uses of y, taken for a charge of 3, which needs 6.
-- expect: UnequalTerms
-- because: 5 != 6 of type Nat
module CA34C.OneUseShort where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Charge using (ask-charged)
open import CA34C.Balanced
open import CA34C.Equal

accepted : ask-with (sum-of (plus (plus use (plus use use)) (plus use (plus use use)))) 9 6 6 1 7 ≡ ask-charged 6 6 1 3 7
accepted = any-shape-fresh _ (plus (plus use (plus use use)) (plus use (plus use use))) refl 3 refl 9 6 6 1 7

refused : ask-with (sum-of (plus (plus use (plus use use)) (plus use use))) 9 6 6 1 7 ≡ ask-charged 6 6 1 3 7
refused = any-shape-fresh _ (plus (plus use (plus use use)) (plus use use)) refl 3 refl 9 6 6 1 7
