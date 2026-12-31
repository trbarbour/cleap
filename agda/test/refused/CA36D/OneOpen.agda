{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D: where one region is still open, the other one's number doesn't settle the sum.
-- expect: UnequalTerms
-- because: 24 != 16 of type Nat
module CA36D.OneOpen where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA36D.Controls

accepted : Seen.by-regions (W.after 0 (2 ∷ [])) ≡ from-to 16 24
accepted = refl

refused : Seen.by-regions (W.after 0 (2 ∷ [])) ≡ from-to 16 16
refused = refl
