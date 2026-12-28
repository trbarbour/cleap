{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32D: of four bits, each block says that one is 1. The number is 15. One tuple is in all
-- four blocks, so even with everything solved the limit is 16.
-- expect: UnequalTerms
-- because: 16 != 15 of type Nat
module CA32D.FourTimes where

open import Kics.Base
open import CA32D.Controls using (four-bits ; all-known ; uppers)

accepted : fst (snd (uppers four-bits (all-known four-bits))) ≡ 16
accepted = refl

refused : fst (snd (uppers four-bits (all-known four-bits))) ≡ 15
refused = refl
