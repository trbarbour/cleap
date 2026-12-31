{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K: the same payments with one look at the end don't give the same limits.
-- expect: UnequalTerms
-- because: 15 != 16 of type Nat
module CA36K.LookLater where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA32D.Many using (if-gaining ; all-earlier)
open import CA36K.Histories

accepted : Seen.between (looked-at all-earlier) ≡ Seen.between (look-late all-earlier)
accepted = refl

refused : Seen.between (looked-at if-gaining) ≡ Seen.between (look-late if-gaining)
refused = refl
