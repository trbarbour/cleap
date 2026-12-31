{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S: a part without the members of the question keeps its number, even a wrong one. So it isn't read again.
-- expect: UnequalTerms
-- because: 777 != 8 of type Nat
module CA36S.OtherPart where

open import Kics.Base
open import CA30R.Ledger using (highest)
open import CA36S.Controls

last-one : List (List Nat × (Nat × _)) → Nat
last-one []                 = 0
last-one ((_ , _ , k) ∷ []) = highest k
last-one (_ ∷ ps)           = last-one ps

accepted : last-one (after-pair c d 0) ≡ 777
accepted = refl

refused : last-one (after-pair c d 0) ≡ 8
refused = refl
