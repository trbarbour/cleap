{-# OPTIONS --safe --cubical-compatible #-}

-- The credit of a stop as the credit of all demands. The ticket has the units that were given up to the stop, and no others.
-- expect: UnequalTerms
-- because: 0 != 5
module CA32J.StoppedCredit where

open import Kics.Base
open import CA29J.Ask
open import CA30J.Controls using (seven-of-deep)
open import CA30J.Tied
open import CA31J.Batch
open import CA32J.Controls
open import CA32J.Pieces

credit-after : Nat → Nat
credit-after m = credit (now (last (taken m (begin seven-of-deep 0) (each-piece short (in-pieces 2 seven) (begin seven-of-deep 0)))))

accepted : credit-after 3 ≡ 5
accepted = refl

refused : credit-after 1 ≡ 5
refused = refl
