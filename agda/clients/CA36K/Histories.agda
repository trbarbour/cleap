{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K, whole histories of Controls' five blocks, with numbers written by hand. The client looks after each of its solves. No other step
-- should import this module: it is the slowest to check.
module CA36K.Histories where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (joint ; tuples)
open import CA30R.Ledger using (Limits ; from-to)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (Choice ; if-gaining ; all-earlier)
open import CA33F.Tail using (Asked ; plain ; question)
open import CA35K.Record using (all-orders)
open import CA36K.Controls
open import CA36K.Right

record Seen : Set where
  constructor seen
  field
    between : Limits
    queued  : Nat                  -- paid from the queue
    back    : Nat
    solved  : List (List Nat)      -- the triples that were paid, the earliest first

private
  place : {n : Nat} → Var n → Nat
  place {suc n} (inl _) = n
  place {suc n} (inr x) = place x

  members : Question 5 → List Nat
  members (pair a b)     = place a ∷ place b ∷ []
  members (triple a b c) = place c ∷ place b ∷ place a ∷ []

  without : Nat → List (Asked 5) → List (List Nat)
  without zero    []       = []
  without zero    (q ∷ qs) = members (question q) ∷ without 0 qs
  without (suc k) []       = []
  without (suc k) (_ ∷ qs) = without k qs

module With (which : Choice 5) where
  open Grouped all-orders which 0 joint tuples five-blocks sizes upper-first (just 0) public

  -- The client pays the ten pairs first.
  after-pairs : List Move → Seen
  after-pairs ws = by (moves (turns (first 10) ∷ ws) (begin []))
    where
    by : State → Seen
    by s = seen (best (client s)) (drawn s) (returned s) (without 10 (paid s))

module Gaining = With if-gaining
module All     = With all-earlier

oldest its-first its-second : Question 5
oldest     = triple b₂ b₁ b₀
its-first  = triple b₃ b₁ b₀
its-second = triple b₄ b₃ b₀

------------------------------------------------------------------------
-- 1. Enough credit for both. Alone the client has the number after 2 triples. If the queue pays the triple of the three oldest blocks first, then 4 are
-- paid, nothing is left to ask, and the number isn't known.

alone : Gaining.after-pairs (Gaining.turns (Gaining.first 7) ∷ []) ≡ seen (from-to 15 15) 0 5 ((0 ∷ 1 ∷ 3 ∷ []) ∷ (0 ∷ 3 ∷ 4 ∷ []) ∷ [])
alone = refl

one-from-the-queue : Gaining.after-pairs (Gaining.turns (Gaining.offer (plain oldest ∷ [])) ∷ Gaining.group 1 ∷ Gaining.turns (Gaining.first 7) ∷ []) ≡
                     seen (from-to 15 16) 1 4 ((0 ∷ 1 ∷ 2 ∷ []) ∷ (0 ∷ 1 ∷ 3 ∷ []) ∷ (0 ∷ 3 ∷ 4 ∷ []) ∷ (0 ∷ 2 ∷ 4 ∷ []) ∷ [])
one-from-the-queue = refl

------------------------------------------------------------------------
-- 2. The same three payments, in the same order. After two of them the limits meet, but only for somebody who looks then.

module _ (which : Choice 5) where
  open With which

  offered : Move
  offered = turns (offer (plain its-first ∷ plain its-second ∷ plain oldest ∷ []))

  looked-at look-late : Seen
  looked-at = after-pairs (offered ∷ group 2 ∷ group 1 ∷ [])
  look-late = after-pairs (offered ∷ group 3 ∷ [])

a-look-between : looked-at if-gaining ≡ seen (from-to 15 15) 2 1 ((0 ∷ 1 ∷ 3 ∷ []) ∷ (0 ∷ 3 ∷ 4 ∷ []) ∷ [])
a-look-between = refl

one-look : look-late if-gaining ≡ seen (from-to 15 16) 3 0 ((0 ∷ 1 ∷ 3 ∷ []) ∷ (0 ∷ 3 ∷ 4 ∷ []) ∷ (0 ∷ 1 ∷ 2 ∷ []) ∷ [])
one-look = refl

-- With all earlier members it doesn't matter when somebody looks.
no-matter : (Seen.between (looked-at all-earlier) ≡ from-to 15 16) × (Seen.between (look-late all-earlier) ≡ from-to 15 16)
no-matter = refl , refl

------------------------------------------------------------------------
-- 3. The same triple three times in one group. It is paid once, and read in vain twice. One solve comes back.

private
  after-three : Gaining.State
  after-three = Gaining.moves (Gaining.turns (Gaining.first 10) ∷ Gaining.turns (Gaining.offer (plain oldest ∷ plain oldest ∷ plain its-first ∷ plain oldest ∷ [])) ∷ Gaining.group 3 ∷ []) (Gaining.begin [])

three-times : (Gaining.drawn after-three ≡ 2) × ((Gaining.wasted after-three ≡ 2) × (Gaining.returned after-three ≡ 1))
three-times = refl , refl , refl
