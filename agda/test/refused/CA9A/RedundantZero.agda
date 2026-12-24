{-# OPTIONS --safe --cubical-compatible #-}

-- With one spelling for each number a numeral survives decoding and encoding. With leading zeros it doesn't.
-- expect: UnequalTerms
-- because: end != o end
module CA9A.RedundantZero where

open import Kics.Base
open import CA9A.Naturals

accepted : toBin (toNat (two e)) ≡ two e
accepted = refl

refused : spell (value (o end)) ≡ o end
refused = refl
