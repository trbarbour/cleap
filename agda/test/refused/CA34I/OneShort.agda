{-# OPTIONS --safe --cubical-compatible #-}

-- The coins with three numbers for a query. The driver would take the last one for the first
-- limit. `CA34I.Controls.four` is the neighbour that is accepted.
-- expect: UnequalTerms
-- because: 4 != 3 of type Nat
module CA34I.OneShort where

open import Kics.Base
open import Saved.Coins using (coins; payment; redrawn)
open import Saved.Driver

short : Client
short = record { queries = coins ; width = 3 ; fits = λ { (payment _ _ _) → refl ; (redrawn _ _ _) → refl } ; parts = pair }
