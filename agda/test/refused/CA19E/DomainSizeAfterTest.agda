{-# OPTIONS --safe --cubical-compatible #-}

-- After a test, multiplying by the number of values counts rows that failed it.
-- expect: UnequalTerms
-- because: 6 != 8 of type Nat
module CA19E.DomainSizeAfterTest where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA19E.Count
open import CA19E.Controls

accepted : tested 3 2 either-true open-two ≡ 6
accepted = refl

refused : tested 3 2 either-true open-two ≡ by-domain-size
refused = refl
