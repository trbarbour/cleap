{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35S: without a budget nobody asks the last question, and the limits stay at 7 to 8.
-- expect: UnequalTerms
-- because: 7 != 8 of type Nat
module CA35S.NoBudget where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA35S.Controls

accepted : Seen.with-verdict (O.after 1 (30 ∷ [])) ≡ from-to 8 8
accepted = refl

refused : Seen.with-verdict (O.after 0 (30 ∷ [])) ≡ from-to 8 8
refused = refl
