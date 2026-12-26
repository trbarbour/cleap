{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20I, small histories. Every number of transitions is written by hand.
module CA20I.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine using (length)
open import CA12A.Controls using (deep)
open import CA11J.Rounds
open import CA19J.Controls using (hasty; patient)
open import CA19J.Marks
open import CA19J.Runs using (quotas)
open import CA20I.Counting
open import CA20I.Exact using (noted)

-- `deep` has the answers 2 and 1, at prices 1 and 3. With 1 as the first limit, the first
-- three transitions take the choice at the top, leave the next choice for later, and give
-- the 2. Then a round opens, one choice is left for later again, and one side fails: three
-- more, without an answer. The next two open a round and give the 1. The last one fails.
begin : Session Nat
begin = by-rounds 1 deep

session-after : List Request → Session Nat
session-after rs = left-over (serve-counted rs begin)

opaque
  unfolding more more-counted

  ----------------------------------------------------------------------
  -- Nothing asked, or nothing allowed: no transition, at any session

  zero-quota : {A : Set} (k : Nat) (s : Session A) → more-counted (k answers-within 0) s ≡ reply [] s 0
  zero-quota zero    s = refl
  zero-quota (suc k) s = refl

  zero-demand : {A : Set} (q : Nat) (s : Session A) → more-counted (0 answers-within q) s ≡ reply [] s 0
  zero-demand zero    s = refl
  zero-demand (suc q) s = zero-demand q s

  ----------------------------------------------------------------------
  -- An early answer leaves quota over. Failures after the last answer count.

  early : more-counted (1 answers-within 100) begin ≡ reply (2 ∷ []) (session-after hasty) 3
  early = refl

  only-failures : (answers-given (more-counted (1 answers-within 3) (session-after hasty)) ≡ []) × (transitions (more-counted (1 answers-within 3) (session-after hasty)) ≡ 3)
  only-failures = refl , refl

  ----------------------------------------------------------------------
  -- The end: the count stops with the search, and later requests cost nothing

  all-of-it : more-counted (5 answers-within 100) begin ≡ reply (2 ∷ 1 ∷ []) (session [] []) 9
  all-of-it = refl

  no-more : more-counted (5 answers-within 100) (session-after (5 answers-within 100 ∷ [])) ≡ reply [] (session [] []) 0
  no-more = refl

  -- The last answer fills this request, so the failure after it is still to come.
  last-answer : (transitions (more-counted (2 answers-within 100) begin) ≡ 8) × (transitions (more-counted (1 answers-within 100) (session-after (2 answers-within 100 ∷ []))) ≡ 1)
  last-answer = refl , refl

  ----------------------------------------------------------------------
  -- A request that ends as a round opens. The round is one transition, so a request ends
  -- before it or after it, and never within it.

  before-the-round : (Session.pending (session-after hasty) ≡ []) × (length (Session.waiting (session-after hasty)) ≡ 1)
  before-the-round = refl , refl

  just-opened : more-counted (1 answers-within 1) (session-after hasty) ≡ reply [] (session (Session.pending (session-after (hasty ++ 1 answers-within 1 ∷ []))) []) 1
  just-opened = refl

  open-now : length (Session.pending (session-after (hasty ++ 1 answers-within 1 ∷ []))) ≡ 2
  open-now = refl

  ----------------------------------------------------------------------
  -- Adding the quotas is wrong

  -- The history made 6 transitions within quotas of 103. A checkpoint with 6 goes back to
  -- where the client was. One with 103 has gone on, and has an answer that the client never got.
  the-sum : (transitions (serve-counted patient begin) ≡ 6) × (quotas patient ≡ 103)
  the-sum = refl , refl

  by-count : (noted 1 deep patient ≡ from-limit 1 after 1 having-spent 6) × (fst (replay-all (noted 1 deep patient)) ≡ 2 ∷ [])
  by-count = refl , refl

  by-quotas : fst (replay-all {t = deep} (from-limit 1 after 1 having-spent 103)) ≡ 2 ∷ 1 ∷ []
  by-quotas = refl

  -- However a client divides its requests, the transitions up to the end are the same nine.
  one-at-a-time : Nat → List Request
  one-at-a-time zero    = []
  one-at-a-time (suc n) = 1 answers-within 1 ∷ one-at-a-time n

  divided : (transitions (serve-counted (one-at-a-time 9) begin) ≡ 9) × (transitions (serve-counted (one-at-a-time 20) begin) ≡ 9) × (quotas (one-at-a-time 20) ≡ 20)
  divided = refl , (refl , refl)
