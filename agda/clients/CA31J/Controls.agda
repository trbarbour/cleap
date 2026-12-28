{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31J, closed cases with replies written by hand. The questions, codes and tickets are CA30J's: 7 of
-- the 8 rows of `deep` win, and both questions of its book want all 8.
module CA31J.Controls where

open import Kics.Base
open import CA14C.Program using (map)
open import CA23F.Interval using (_to_)
open import CA29J.Ask
open import CA29J.Controls using (Shown ; shown ; show)
open import CA30J.Controls using (seven-of-deep ; book)
open import CA30J.Tied
open import CA31J.Batch
open import CA31J.Exact

open Desk book
open Batches book

------------------------------------------------------------------------
-- 1. Replies on the way. Three units are enough for 7 rows.

all-shown : (step : Step) → List Nat → List Shown × Shown
all-shown step ks = by (each-of step ks (begin seven-of-deep 0))
  where
  by : Run seven-of-deep → List Shown × Shown
  by (run rs s) = map show rs , show (now s)

on-the-way : all-shown more (1 ∷ 1 ∷ 4 ∷ 2 ∷ [])
           ≡ (shown (between (4 to 8)) 0 (4 to 8) ∷ shown (between (6 to 8)) 0 (6 to 8) ∷ shown reached 3 (7 to 7) ∷ shown reached 5 (7 to 7) ∷ [] , shown reached 5 (7 to 7))
on-the-way = refl

the-short-way : all-shown short (1 ∷ 1 ∷ 4 ∷ 2 ∷ []) ≡ all-shown more (1 ∷ 1 ∷ 4 ∷ 2 ∷ [])
the-short-way = refl

-- NO UNIT, several times: the bounds stay, before the end and after it.
zeros : (all-shown short (0 ∷ 0 ∷ 1 ∷ 0 ∷ 5 ∷ 0 ∷ []) ≡ all-shown more (0 ∷ 0 ∷ 1 ∷ 0 ∷ 5 ∷ 0 ∷ []))
      × (all-shown short (0 ∷ 0 ∷ 1 ∷ 0 ∷ 5 ∷ 0 ∷ [])
         ≡ (shown (between (0 to 8)) 0 (0 to 8) ∷ shown (between (0 to 8)) 0 (0 to 8) ∷ shown (between (4 to 8)) 0 (4 to 8) ∷ shown (between (4 to 8)) 0 (4 to 8) ∷ shown reached 3 (7 to 7) ∷ shown reached 3 (7 to 7) ∷ []
           , shown reached 3 (7 to 7)))
zeros = refl , refl

------------------------------------------------------------------------
-- 2. The desk

desk : (issued for-code : Code) → List Nat → Maybe (List Shown × Shown)
desk c d ks = by (issue c 0)
  where
  shown-all : Maybe Served → Maybe (List Shown × Shown)
  shown-all nothing              = nothing
  shown-all (just (served rs T)) = just (map show rs , show (reply-of T))
  by : Maybe Ticket → Maybe (List Shown × Shown)
  by nothing  = nothing
  by (just T) = shown-all (batch short d ks T)

deep-code other-code : Code
deep-code  = 8 ∷ 0 ∷ []
other-code = 8 ∷ 1 ∷ []

own-batch : desk deep-code deep-code (1 ∷ 2 ∷ 9 ∷ []) ≡ just (shown (between (4 to 8)) 0 (4 to 8) ∷ shown missed 0 (7 to 7) ∷ shown missed 9 (7 to 7) ∷ [] , shown missed 9 (7 to 7))
own-batch = refl

-- Another code, a shorter one, and another code without a demand
refused-codes : (desk deep-code other-code (1 ∷ 2 ∷ 9 ∷ []) ≡ nothing) × (desk deep-code (8 ∷ []) (1 ∷ []) ≡ nothing) × (desk deep-code other-code [] ≡ nothing)
refused-codes = refl , refl , refl

one-by-one-at : (issued for-code : Code) → List Nat → Maybe (List Shown)
one-by-one-at c d ks = by (issue c 0)
  where
  shown-all : Maybe Served → Maybe (List Shown)
  shown-all nothing              = nothing
  shown-all (just (served rs T)) = just (map show rs)
  by : Maybe Ticket → Maybe (List Shown)
  by nothing  = nothing
  by (just T) = shown-all (one-by-one d ks T)

-- No demand and the own code: no reply, and the ticket as it was
empty-batch : desk deep-code deep-code [] ≡ just ([] , shown (between (0 to 8)) 0 (0 to 8))
empty-batch = refl

-- Checked one by one, an empty list of demands lets another code through.
let-through : (one-by-one-at deep-code other-code [] ≡ just []) × (one-by-one-at deep-code other-code (0 ∷ []) ≡ nothing)
let-through = refl , refl
