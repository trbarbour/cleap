{-# OPTIONS --safe --cubical-compatible #-}

-- The subtree that stopped has no answer, and the outcome without it is still another one.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA20D.Dropped where

open import Kics.Base
open import Kics.Runtime
open import CA18D.Word using (length)
open import CA19B.Plan
open import CA19B.Words using (stopped)
open import CA20D.Account
open import CA20D.Controls

accepted : told-by (from-start 1 hopeless) ≡ outcome (7 ∷ []) cut
accepted = refl

refused : told-by (from-start 1 hopeless) ≡ told-by (have (7 ∷ []) ∷ [])
refused = refl
