{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S: while the last pair between the two sides is open, they are one part.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA36S.OpenPair where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA36S.Controls

accepted : size (Seen.parts (Two.gone 0 (10 ∷ []))) ≡ 2
accepted = refl

refused : size (Seen.parts (Two.gone 0 (9 ∷ []))) ≡ 2
refused = refl
