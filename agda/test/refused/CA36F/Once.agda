{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA36F: a request comes twice, and only one reply is claimed for it. It is worked out once, but both get it.
-- expect: UnequalTerms
-- because: 5 != 4 of type Nat
module CA36F.Once where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA36F.Batch
open import CA36F.Controls using (six ; asked)

neighbour : size (batch six (by-frequency asked) asked) ≡ 5
neighbour = refl

refused : size (batch six (by-frequency asked) asked) ≡ 4
refused = refl
