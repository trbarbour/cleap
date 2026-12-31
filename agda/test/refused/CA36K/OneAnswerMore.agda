{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K: with one more answer from the queue the client doesn't have the number, though it has enough credit.
-- expect: UnequalTerms
-- because: 16 != 15 of type Nat
module CA36K.OneAnswerMore where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (plain)
open import CA36K.Controls
open import CA36K.Histories

accepted : Seen.between (Gaining.after-pairs (Gaining.turns (Gaining.first 7) ∷ [])) ≡ from-to 15 15
accepted = refl

refused : Seen.between (Gaining.after-pairs (Gaining.turns (Gaining.offer (plain oldest ∷ [])) ∷ Gaining.group 1 ∷ Gaining.turns (Gaining.first 7) ∷ [])) ≡ from-to 15 15
refused = refl
