{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38R, closed cases with numbers written by hand: the limits at a credit, and what the client and direct counting spent of it.
module CA38R.Controls where

open import Kics.Base
open import CA13H.Language using (_is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA32D.Many using (if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; all-pairs)
open import CA35E.Controls using (three ; x ; y ; z)
open import CA35R.Controls using (in-a-ring)
open import CA37R.Parts using (paid-in-all ; parts)
open import CA15C.Finite using (size)
open import CA38R.First

private variable
  j n : Nat

record Seen : Set where
  constructor seen
  field
    now       : Limits
    by-client : Nat
    directly  : Nat

with-credit : Family (Block j) n → Way → Cap → Nat → Seen
with-credit {j} {n} as w c a = by (Run.run if-gaining as (each tuples as) (Zeros.proved by-position as (all-pairs n)) nothing w c a)
  where
  by : Outcome j n → Seen
  by o@(handed qs _ k) = seen (limits-at o) (size qs) (paid-in-all (parts k))
  by o                 = seen (limits-at o) 0 (spent o)

------------------------------------------------------------------------
-- 1. CA35R's ring: four blocks of three bits that all share 000, and 7 of the 8 rows

-- Direct counting needs all eleven choices of two blocks or more. The cap cuts 14 to 8, and it can't tell 7 from 8. So nothing is saved.
ring-at-once : (with-credit in-a-ring at-once without 5 ≡ seen (from-to 4 14) 0 5) × ((with-credit in-a-ring at-once with-cap 5 ≡ seen (from-to 4 8) 0 5)
             × ((with-credit in-a-ring at-once with-cap 10 ≡ seen (from-to 5 8) 0 10) × (with-credit in-a-ring at-once with-cap 11 ≡ seen (from-to 7 7) 0 11)))
ring-at-once = refl , refl , refl , refl

-- With three solves the client tells more, and the cap tells more again.
ring-client : (with-credit in-a-ring client-first without 3 ≡ seen (from-to 6 10) 3 0) × (with-credit in-a-ring client-first with-cap 3 ≡ seen (from-to 6 8) 3 0)
ring-client = refl , refl

-- Ten of the eleven are paid by the client, and direct counting pays all ten again. So 21 are needed with this way, and 20 aren't enough.
paid-again : (with-credit in-a-ring client-first with-cap 21 ≡ seen (from-to 7 7) 10 11) × (with-credit in-a-ring client-first with-cap 20 ≡ seen (from-to 7 8) 10 10)
paid-again = refl , refl

------------------------------------------------------------------------
-- 2. One bit: a block without conditions, one where the bit is 1, and one where it is 0. The first one shows both rows.

-- The cap ends the count before anything is paid.
one-bit : Family (Block 1) 3
one-bit = ((tt , says []) , says (inl tt is true ∷ [])) , says (inl tt is false ∷ [])
  where
  says = block 1 (tt , inl tt)

full-at-first : (with-credit one-bit at-once without 9 ≡ seen (from-to 2 2) 0 3) × (with-credit one-bit at-once with-cap 9 ≡ seen (from-to 2 2) 0 0)
full-at-first = refl , refl

-- The client doesn't know of the cap, and it pays two pairs.
client-pays : with-credit one-bit client-first with-cap 9 ≡ seen (from-to 2 2) 2 0
client-pays = refl

------------------------------------------------------------------------
-- 3. One solve more can give a worse lower limit: 5 with eight, and 4 with nine. A count reads its limits only where its budget ends. So with several regions
-- "no wider with the cap" doesn't follow from `Fewer.one-region`: what one region saves is one solve more for the next one.

worse-later : Family (Block 3) 4
worse-later = (((tt , three (y is false ∷ x is false ∷ [])) , three (x ≢ y ∷ x ≐ z ∷ [])) , three (z ≐ x ∷ [])) , three (x is false ∷ [])

one-more : (with-credit worse-later at-once without 8 ≡ seen (from-to 5 7) 0 8) × (with-credit worse-later at-once without 9 ≡ seen (from-to 4 6) 0 9)
one-more = refl , refl
