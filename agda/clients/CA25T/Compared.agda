{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25T, a guard that is wrong on purpose: it compares the credit with the number that
-- stands in the text. That is out of date after the first page.
module CA25T.Compared where

open import Kics.Base
open import CA23D.Limited using (Event)
open import CA24A.Compared using (stale; see-by)
open import CA24A.Declining using (Seen)
open import CA24O.Opening using (Funded; _from-first_)
open import Saved.Opening using (Queries)

module _ (Q : Queries) where
  open Queries Q

  see-stale : (given : Nat) → {q : Query} → List Event → Funded Q q → List (Seen Answer × Nat)
  see-stale given {q} es (c from-first first) = see-by (stale tree first q given) es c
