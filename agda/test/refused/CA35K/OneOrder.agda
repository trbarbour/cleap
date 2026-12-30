{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K: an answer that is kept under the queue's order alone can be lost for the limits.
-- expect: UnequalTerms
-- because: 6 != 7 of type Nat
module CA35K.OneOrder where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA35K.Controls

accepted : Seen.between (All.after-turns (All.all-of its-group ∷ All.second 9 ∷ All.first 20 ∷ [])) ≡ from-to 7 7
accepted = refl

refused : Seen.between (One.after-turns (One.all-of its-group ∷ One.second 9 ∷ One.first 20 ∷ [])) ≡ from-to 7 7
refused = refl
