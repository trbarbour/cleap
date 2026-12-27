{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25T, a saved search opened with a credit (CA24O), whose moves are guarded (CA24A). A
-- text is opened by CA24O's own `open-funded`, so it is judged as Saved judges it. After that a
-- move that the credit doesn't cover is declined before anything is given up, by the rule
-- `while-able`: the search, its credit and the text to store stay as they are.
--
-- Two things to add to what a client can mix up (CA24O.Opening):
--
--   declined T C     this move isn't made: it could cost T, and there are C. It says nothing of
--                    the text, nor of whether the search has the number T
--   passed o         what CA23D's client shows
module CA25T.Opening where

open import Kics.Base
open import CA23D.Limited using (Event)
open import CA24A.Declining using (Rule; while-able; Seen; Guarded; _charging_leaving_; guarded)
open import CA24O.Opening as O using (Funded; _from-first_)
open import Saved.Opening using (Queries)

module _ (Q : Queries) where
  open Queries Q

  -- What is seen, the transitions charged, and the search afterwards. No record, for the reason
  -- given at CA23D.Limited.Step.
  data Handled (q : Query) : Set where
    _charging_and_ : Seen Answer → Nat → Funded Q q → Handled q

  handle-by : Rule → {q : Query} → Event → Funded Q q → Handled q
  handle-by ρ {q} e (c from-first first) = by (guarded ρ tree first q e c)
    where
    by : Guarded Answer → Handled q
    by (o charging n leaving c) = o charging n and (c from-first first)

  handle : {q : Query} → Event → Funded Q q → Handled q
  handle = handle-by while-able

  -- What is seen for each event with its charge, as soon as it is there.
  see      : {q : Query} → List Event → Funded Q q → List (Seen Answer × Nat)
  see-then : {q : Query} → List Event → Handled q → List (Seen Answer × Nat)
  see []       r = []
  see (e ∷ es) r = see-then es (handle e r)
  see-then es (o charging n and r) = (o , n) ∷ see es r
