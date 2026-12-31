{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37K, whole histories of CA36K's five blocks, with numbers written by hand. No other step should import this module: it is the slowest to check.
module CA37K.Histories where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA27F.Union using (joint ; tuples)
open import CA30R.Ledger using (Limits ; from-to)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (plain)
open import CA35K.Record using (all-orders)
open import CA36K.Controls using (five-blocks ; sizes)
open import CA36K.Histories using (oldest ; its-first ; its-second)
open import CA37K.Client
open import CA37K.Recall

open Remembering all-orders if-gaining 0 joint tuples five-blocks sizes upper-first (just 0)

record Seen : Set where
  constructor seen-as
  field
    client-has with-memory : Limits
    solves unused          : Nat     -- of the ten pairs and more

after-pairs : List Move → Seen
after-pairs ws = by (all ws (opened-with (moves (turns (first 10) ∷ []) (begin []))))
  where
  by : Both → Seen
  by (both s L l) = seen-as (best (client s)) (between L) (size (paid s)) (returned s + l)

offered : Move
offered = turns (offer (plain its-first ∷ plain its-second ∷ plain oldest ∷ []))

------------------------------------------------------------------------
-- 1. Alone the client has the number after two triples.

alone-too : after-pairs (turns (first 7) ∷ []) ≡ seen-as (from-to 15 15) (from-to 15 15) 12 5
alone-too = refl

-- With one triple from the queue first the memory doesn't help, although there is a look after each payment. The client's own history reaches the
-- choice of 1, 3 and 4 for the oldest block. This one never does.
never-seen : after-pairs (turns (offer (plain oldest ∷ [])) ∷ group 1 ∷ turns (first 1) ∷ turns (first 1) ∷ turns (first 1) ∷ turns (first 4) ∷ []) ≡ seen-as (from-to 15 16) (from-to 15 16) 14 4
never-seen = refl

------------------------------------------------------------------------
-- 2. The same three triples from the queue. A look after the second one finds the number, and one after the third one doesn't.

a-look-between : after-pairs (offered ∷ group 2 ∷ group 1 ∷ []) ≡ seen-as (from-to 15 15) (from-to 15 15) 12 1
a-look-between = refl

one-look : after-pairs (offered ∷ group 3 ∷ []) ≡ seen-as (from-to 15 16) (from-to 15 16) 13 0
one-look = refl

------------------------------------------------------------------------
-- 3. Limits that meet by the memory, before the client knows it: the client isn't asked any more, and the solves are left over.

stopped : Both
stopped = one (turns (first 3)) (both (begin []) (look-is (from-to 15 15) (nothing-yet (ledger-in (begin [])))) 2)

nothing-paid : (size (paid (itself stopped)) ≡ 0) × (left stopped ≡ 5)
nothing-paid = refl , refl

-- What only the client knows counts too, such as the number from its certificate.
client-knows : between (reading (state (done (ledger-of (client (begin []))) (from-to 15 15)) [] [] 0 0 0) (look-is (from-to 0 99) (nothing-yet (ledger-in (begin []))))) ≡ from-to 15 15
client-knows = refl
