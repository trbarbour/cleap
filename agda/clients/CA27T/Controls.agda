{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27T, small searches by computing, on both stores.
module CA27T.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23C.Trace using (Shown)
open import CA25K.Probing using (look)
open import CA26I.Probing using (Caller; Tally; tally; probing)
open import CA26I.Reading using (costs)
open import CA26J.Reached using (at-place)
open import CA26J.Words using (Word)
open import CA27T.Balanced
open import CA27T.Family

On-both : (Keeping → Set) → Set
On-both P = P list × P compressed

-- The searches for k = 1 and L = 7: the answer comes with transition 1, 2, ..., 7, or not.
one-of-7 : (h : Keeping) → Nat → SessionIn h Nat
one-of-7 h = candidate 7 h 0 7

from : Nat → Nat → List Nat
from zero    c = []
from (suc n) c = c ∷ from n (suc c)

each : {B C : Set} → (B → C) → List B → List C
each f []       = []
each f (x ∷ xs) = f x ∷ each f xs

-- What a caller finds, its probes, and their transitions.
all-8 : (h : Keeping) → Caller (Maybe Nat) → List (Tally (Maybe Nat))
all-8 h P = each (λ c → probing h 1 (one-of-7 h c) P 0 0) (from 8 0)

-- For L = 2 without the transition that follows: the status says more than the count.
ends-at-2 : (h : Keeping) → Word Nat → SessionIn h Nat
ends-at-2 h w = at-place h w

opaque
  unfolding more more-is moreᶜ more-countedᶜ more-counted from-list

  -- Three probes for each of the 8, also for the one without an answer. That one makes 4, 6 and 7
  -- transitions.
  three : On-both λ h → all-8 h (balanced 1 7) ≡ tally (just 1) 3 3 ∷ tally (just 2) 3 5 ∷ tally (just 3) 3 8 ∷ tally (just 4) 3 9 ∷ tally (just 5) 3 14 ∷ tally (just 6) 3 15 ∷ tally (just 7) 3 17 ∷ tally nothing 3 17 ∷ []
  three = refl , refl

  -- Told after one probe that there is none, a caller needs four for some others.
  four : On-both λ h → all-8 h (absent-first 1 7) ≡ tally (just 1) 3 3 ∷ tally (just 2) 4 7 ∷ tally (just 3) 4 9 ∷ tally (just 4) 4 15 ∷ tally (just 5) 4 17 ∷ tally (just 6) 4 20 ∷ tally (just 7) 4 21 ∷ tally nothing 1 7 ∷ []
  four = refl , refl

  -- No answer wanted, or more than there are transitions: no probe.
  no-probe : On-both λ h → (probing h 0 (one-of-7 h 3) (balanced 0 7) 0 0 ≡ tally (just 0) 0 0) × (probing h 8 (one-of-7 h 3) (balanced 8 7) 0 0 ≡ tally nothing 0 0)
  no-probe = (refl , refl) , (refl , refl)

  -- A reply with its cost: one request finds the place.
  by-cost : On-both λ h → each (λ c → costs h 1 (one-of-7 h c) 7) (from 8 0) ≡ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 7 ∷ []
  by-cost = refl , refl

  -- If the search is over just at L = 2, one page has three forms for the three places, by its
  -- status. Halving needs two probes there.
  status-tells : On-both λ h → each (λ w → look h (1 answers-within 2) (ends-at-2 h w)) ((just 7 ∷ nothing ∷ []) ∷ (nothing ∷ just 7 ∷ []) ∷ (nothing ∷ nothing ∷ []) ∷ [])
                             ≡ ((7 ∷ []) , cut) ∷ ((7 ∷ []) , exhausted) ∷ ([] , exhausted) ∷ []
  status-tells = refl , refl

  -- The searches of this step go on for one transition more. Then it doesn't.
  status-silent : On-both λ h → each (λ c → look h (1 answers-within 2) (candidate 7 h 0 2 c)) (from 3 0) ≡ ((7 ∷ []) , cut) ∷ ((7 ∷ []) , cut) ∷ ([] , cut) ∷ []
  status-silent = refl , refl
