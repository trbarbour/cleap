{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31B, closed cases, each computed by Agda: a refused path where the search ends,
-- one where it is cut, a path that is good, and what the client would say if it took a
-- refusal, or what was skipped, for a status.
module CA31B.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA15E.Prune using (Skip; visits; skipped)
open import CA15E.Sound using (spared)
open import CA19F.Package using (Route; hints-for; plain; route)
open import CA20F.Use using (report-on)
open import CA28O.Preset using (route-after)
open import CA30Q.Controls using (ended; crossed-kept; computed; unnamed; named; settled-first; mixed; witness; fresh)
open import CA30Q.Desk
open import CA31B.Desk
open import CA31B.Settle using (status-from)
open import CA31B.Visits using (settling)

------------------------------------------------------------------------
-- 1. Refused. With three units of fuel the search for `bundle` ends, and with two it is cut.

shorter : Ask
shorter = fresh (bundle 9 2 0) 2

refused-ends : (witness ended ≡ false) × (settling-reply ended ≡ outcome [] exhausted)
refused-ends = refl , refl

refused-cut : (witness shorter ≡ false) × (settling-reply shorter ≡ outcome [] cut)
refused-cut = refl , refl

-- Two draws that exclude each other: the same
opposite-ends : settling-reply (fresh (crossed 9) 2) ≡ outcome [] exhausted
opposite-ends = refl

opposite-cut : settling-reply (fresh (crossed 9) 1) ≡ outcome [] cut
opposite-cut = refl

------------------------------------------------------------------------
-- 2. Good, or good once it is named, or after a decision

good : (witness computed ≡ true) × (settling-reply computed ≡ outcome [] cut)
good = refl , refl

by-name : (witness unnamed ≡ false) × (settling-reply unnamed ≡ outcome [] cut) × (witness named ≡ true) × (settling-reply named ≡ outcome [] cut)
by-name = refl , refl , refl , refl

after-it : settling-reply settled-first ≡ outcome [] cut
after-it = refl

-- The answers stay in their order, and the page is complete or not as before.
in-order : settling-reply (fresh (change 2 2 1) 3) ≡ outcome ((2 , 0) ∷ (0 , 1) ∷ []) exhausted
in-order = refl

on-the-page : total (settling-page mixed) ≡ (3 , cut)
on-the-page = refl

------------------------------------------------------------------------
-- 3. The work, in nodes: the first search, what is settled, and what it skipped in all

work : Ask → Nat × Nat × Nat
work (ask q k m δ ρ) = on (route-after δ (route (Posed.offer (pose q)) [] (Posed.args (pose q))))
  where
  on : Route → Nat × Nat × Nat
  on (hints-for t P) = let R = report-on k m t P in visits R , settling (skipped R) , spared (skipped R)
  on plain           = 0 , 0 , 0

-- Seen at the start that nothing pays: everything is skipped, and settling is the whole search.
at-once : work ended ≡ (0 , 32 , 32)
at-once = refl

-- With answers the first search has work to do. The ordinary search visits 14 + 23 nodes, and
-- a client that searches again 14 more.
with-answers : (settling-reply (fresh (bundle 2 2 0) 3) ≡ outcome ((1 , 0) ∷ []) exhausted) × (work (fresh (bundle 2 2 0) 3) ≡ (14 , 23 , 23))
with-answers = refl , refl

-- The second search stops at the first subtree that is cut.
stops : (settling-reply (fresh (bundle 2 2 0) 2) ≡ outcome [] cut) × (work (fresh (bundle 2 2 0) 2) ≡ (5 , 6 , 11))
stops = refl , refl

------------------------------------------------------------------------
-- 4. Two wrong ways to do without the second search

hasty lost : {n : Nat} → List (Skip n (Nat × Nat)) → Status
hasty us = cut
lost  us = exhausted

wrong : Ask → Status × Status
wrong (ask q k m δ ρ) = on (route-after δ (route (Posed.offer (pose q)) [] (Posed.args (pose q))))
  where
  on : Route → Status × Status
  on (hints-for t P) = let us = skipped (report-on k m t P) in hasty us , lost us
  on plain           = exhausted , exhausted

-- The first is wrong where the search ends, and the second where it is cut.
both-wrong : (wrong ended ≡ (cut , exhausted)) × (status (settling-reply ended) ≡ exhausted)
           × (wrong shorter ≡ (cut , exhausted)) × (status (settling-reply shorter) ≡ cut)
both-wrong = refl , refl , refl , refl
