{-# OPTIONS --safe --cubical-compatible #-}

module CA39K.Final where

open import Kics.Base
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31R.Client using (narrower)
open import CA37S.Queues using (Queue)

-- Inspect the shape only for a still-open final publication.
-- The last argument is CA38L's sum-limits on the current queue state.
finish : {n : Nat} → List (Queue n) → Limits → Limits → Limits
finish ws k s with meets k
... | true = k
... | false with ws
...   | _ ∷ [] = narrower k s
...   | _ = k
