{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34C: the balanced sum and CA33C's, taken for one sum. Up to 3 uses they are.
-- expect: UnequalTerms
-- because: at
module CA34C.NotTheSameSum where

open import Kics.Base
open import CA33C.Written using (uses)
open import CA34C.Balanced

accepted : many 2 2 ≡ uses 2
accepted = refl

refused : many 3 3 ≡ uses 3
refused = refl
