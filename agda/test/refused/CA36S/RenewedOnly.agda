{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36S: a pair that was apart gets an answer that it shares something. To renew the parts isn't enough then, since no part has both members.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA36S.RenewedOnly where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA30R.Ledger using (pair-solved)
open import CA30R.Spend using (pair)
open import CA32D.Many using (if-gaining)
open import CA36S.Controls
open import CA36S.Kept using (renew)

accepted : size (after-pair a c 2) ≡ 1
accepted = refl

refused : size (renew if-gaining sizes (pair-solved two-sides a c 2) (pair a c) marked) ≡ 1
refused = refl
