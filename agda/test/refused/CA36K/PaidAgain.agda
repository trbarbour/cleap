{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K: the same triple twice in one batch is paid once.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA36K.PaidAgain where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (plain)
open import CA36K.Controls
open import CA36K.Histories

accepted : Seen.queued (Gaining.after-pairs (Gaining.turns (Gaining.offer (plain oldest ∷ plain oldest ∷ [])) ∷ Gaining.group 2 ∷ [])) ≡ 1
accepted = refl

refused : Seen.queued (Gaining.after-pairs (Gaining.turns (Gaining.offer (plain oldest ∷ plain oldest ∷ [])) ∷ Gaining.group 2 ∷ [])) ≡ 2
refused = refl
