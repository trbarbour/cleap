{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31Q, closed cases, each computed by Agda: a case where a probe wins, one where all
-- probes are lost, and what the client would say without settling.
module CA31Q.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA15E.Prune using (visits; skipped)
open import CA19F.Package using (Route; hints-for; plain)
open import CA20F.Use using (report-on)
open import CA27B.Numbers using (go-on)
open import CA30Q.Controls using (ended; mixed; fresh)
open import CA30Q.Desk
open import CA31B.Visits using (settling; all-nodes)
open import CA31C.Controls using (says; the-route; opposite; a-path-after; nothing-after; stopped-after)
open import CA31Q.Bound using (looked)
open import CA31Q.Desk

-- The nodes that the first search visits, the choices that the hunt passes, the nodes that
-- settling visits if there is no path, and those of the ordinary search
record Work : Set where
  constructor work
  field first hunting settled whole : Nat

work-of : (n : Nat) → Ask → Work
work-of n a@(ask q k m δ ρ) = on (the-route a)
  where
  on : Route → Work
  on (hints-for t P) = let R = report-on k m t P in work (visits R) (looked k m n 0 (go-on ρ) t P) (settling (skipped R)) (all-nodes k m t P)
  on plain           = work 0 0 0 0

------------------------------------------------------------------------
-- 1. A CASE WHERE PROBING WINS. The first search sees at once that nothing pays, and settling
-- visits 84 nodes. The second probe finds a path, after 23 choices, and nothing is settled. One
-- probe is too few: its 15 choices are lost.

long : Ask
long = fresh (bundle 99 1 4) 5

wins : (says 2 0 [] (the-route long) ≡ a-path-after 2) × (work-of 2 long ≡ work 0 23 84 84) × (joined-reply 2 0 long ≡ outcome [] cut)
wins = refl , refl , refl

too-few : (says 1 0 [] (the-route long) ≡ stopped-after 1) × (work-of 1 long ≡ work 0 15 84 84) × (joined-reply 1 0 long ≡ outcome [] cut)
too-few = refl , refl , refl

------------------------------------------------------------------------
-- 2. A CASE WHERE PROBING LOSES. The draws of `crossed` exclude each other, so no path is a
-- witness. Settling is stopped after 4 nodes, and the hunt passes up to 12 choices for nothing.

loses : (says 9 0 [] (the-route (opposite 1)) ≡ nothing-after 4) × (work-of 0 (opposite 1) ≡ work 0 0 4 4) × (work-of 2 (opposite 1) ≡ work 0 8 4 4) × (work-of 9 (opposite 1) ≡ work 0 12 4 4)
loses = refl , refl , refl , refl

-- The reply is right all the same, and so it is where the search ends.
no-path : (joined-reply 9 0 (opposite 1) ≡ outcome [] cut) × (joined-reply 9 0 (opposite 2) ≡ outcome [] exhausted) × (joined-reply 9 0 ended ≡ outcome [] exhausted)
no-path = refl , refl , refl

------------------------------------------------------------------------
-- 3. With answers, in their order, and without and with probes. The first search visits 14 nodes
-- and settling the 23 that it skipped.

with-answers : (joined-reply 0 0 (fresh (bundle 2 2 0) 3) ≡ outcome ((1 , 0) ∷ []) exhausted) × (joined-reply 9 0 (fresh (bundle 2 2 0) 3) ≡ outcome ((1 , 0) ∷ []) exhausted)
             × (work-of 9 (fresh (bundle 2 2 0) 3) ≡ work 14 26 23 37)
with-answers = refl , refl , refl

on-the-page : (total (joined-page 0 0 mixed) ≡ (3 , cut)) × (total (joined-page 2 0 mixed) ≡ (3 , cut))
on-the-page = refl , refl
