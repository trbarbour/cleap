{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32P: six pairs and four triples need ten solves. With nine the question for the four isn't
-- asked, and the limits don't meet.
-- expect: UnequalTerms
-- because: 6 != 7 of type Nat
module CA32P.OneShort where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA31D.Controls using (even-sum)
open import CA32P.Controls using (run)

accepted : run 4 6 1 even-sum ≡ (from-to 7 7 , 0 , 0)
accepted = refl

refused : run 4 5 1 even-sum ≡ (from-to 7 7 , 0 , 0)
refused = refl
