{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22C, small cases with results written by hand. `deep` (CA12A) has the answers 2
-- and 1, after 3 and 8 of its 9 transitions. The last transition is a failure.
--
-- Three faulty variants are here: the criterion with q in place of q + 1, a budget that
-- charges nothing, and a caller who hears what a request cost.
module CA22C.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep)
open import CA19J.Runs using (used-by)
open import CA20J.Checkpoint using (probe)
open import CA22C.Observing
open import CA22C.Criterion

-- The place after T transitions.
from : Nat → Session Nat
from T = place 1 deep (probe T)

lefts : List Nat → List Nat
lefts []       = []
lefts (T ∷ Ts) = still-left 1 deep (probe T) ∷ lefts Ts

-- With the answers of each request.
replies : List Request → Session Nat → List (List Nat × Status)
replies []       x = []
replies (r ∷ rs) x = on (more r x)
  where
  on : List Nat × Session Nat → List (List Nat × Status)
  on (vs , y) = (vs , state-of y) ∷ replies rs y

opaque
  unfolding more-is

  nine : lefts (0 ∷ 2 ∷ 4 ∷ 5 ∷ 7 ∷ 8 ∷ 9 ∷ []) ≡ 9 ∷ 7 ∷ 5 ∷ 4 ∷ 2 ∷ 1 ∷ 0 ∷ []
  nine = refl

  ----------------------------------------------------------------------
  -- q = 0: the caller may look, and sees whether the search is over. After 8 transitions
  -- all answers are given, and only a failure is left. That shows.

  nothing-allowed : (statuses (steps 0) (from 0) ≡ cut ∷ []) × ((statuses (steps 0) (from 8) ≡ cut ∷ []) × (statuses (steps 0) (from 9) ≡ exhausted ∷ []))
  nothing-allowed = refl , (refl , refl)

  -- FAULTY: with q in place of q + 1 the places 8 and 9 would be alike for q = 0.
  one-less : (least 1 0 ≡ least 0 0) × ((least 1 1 ≡ 1) × (least 0 1 ≡ 0))
  one-less = refl , (refl , refl)

  ----------------------------------------------------------------------
  -- A gap: 4 and 5 are both between the two answers, with 5 and 4 left. Four transitions
  -- tell them apart, and three don't.

  in-a-gap : (statuses (steps 4) (from 4) ≡ cut ∷ cut ∷ cut ∷ cut ∷ cut ∷ []) × (statuses (steps 4) (from 5) ≡ cut ∷ cut ∷ cut ∷ cut ∷ exhausted ∷ [])
  in-a-gap = refl , refl
  gap-too-long : statuses (steps 3) (from 4) ≡ statuses (steps 3) (from 5)
  gap-too-long = refl

  ----------------------------------------------------------------------
  -- One request isn't enough. With 2 and 1 left, 2 transitions end both.

  one-request : (statuses (probe 2) (from 7) ≡ exhausted ∷ []) × (statuses (probe 2) (from 8) ≡ exhausted ∷ [])
  one-request = refl , refl
  step-by-step : (statuses (steps 2) (from 7) ≡ cut ∷ cut ∷ exhausted ∷ []) × (statuses (steps 2) (from 8) ≡ cut ∷ exhausted ∷ exhausted ∷ [])
  step-by-step = refl , refl

  ----------------------------------------------------------------------
  -- An early success. From 2 the next transition gives an answer. A request for one answer
  -- stops there, however large its quota is, and shows `cut` though 7 would end the search.
  -- What it didn't use is left only to a caller who pays for what was made.

  stops-early : (statuses (1 answers-within 7 ∷ []) (from 2) ≡ cut ∷ []) × ((statuses (probe 7) (from 2) ≡ exhausted ∷ []) × (used-by (1 answers-within 7) (from 2) ≡ 1))
  stops-early = refl , (refl , refl)
  what-is-paid : (watched by-quota 7 (fixed (1 answers-within 7 ∷ probe 7)) (from 2) ≡ cut ∷ cut ∷ [])
               × (watched by-work  7 (fixed (1 answers-within 7 ∷ probe 7)) (from 2) ≡ cut ∷ exhausted ∷ [])
  what-is-paid = refl , refl

  ----------------------------------------------------------------------
  -- FAULTY: requests cost nothing. Then a budget of 1 shows more than min (left, 2).

  for-nothing : (watched (λ _ _ → 0) 1 (fixed (ones 2)) (from 7) ≡ cut ∷ exhausted ∷ []) × (watched (λ _ _ → 0) 1 (fixed (ones 2)) (from 5) ≡ cut ∷ cut ∷ [])
  for-nothing = refl , refl

  -- FAULTY: the caller hears what a request cost. From 0 and from 2 more than 3 are left,
  -- so 3 transitions show no difference in the statuses. The costs differ.
  told-the-cost : (statuses (1 answers-within 3 ∷ []) (from 0) ≡ statuses (1 answers-within 3 ∷ []) (from 2))
                × ((used-by (1 answers-within 3) (from 0) ≡ 3) × (used-by (1 answers-within 3) (from 2) ≡ 1))
  told-the-cost = refl , (refl , refl)

  ----------------------------------------------------------------------
  -- A caller who also sees the answers tells more. One transition is enough for 0 and 2.
  -- For the statuses alone they are alike up to 6. So this says nothing against CA20J: to
  -- go on exactly needs the number itself.

  with-answers : (replies (1 answers-within 1 ∷ []) (from 0) ≡ ([] , cut) ∷ []) × (replies (1 answers-within 1 ∷ []) (from 2) ≡ (2 ∷ [] , cut) ∷ [])
  with-answers = refl , refl
  without-them : (statuses (steps 6) (from 0) ≡ statuses (steps 6) (from 2)) × ((least 9 7 ≡ 7) × (least 7 7 ≡ 7))
  without-them = refl , (refl , refl)

  -- Also at the end: 7 and 8 both show `cut`, and from 7 an answer is still to come.
  last-answer : (replies (steps 0) (from 7) ≡ replies (steps 0) (from 8)) × (replies (steps 1) (from 7) ≡ ([] , cut) ∷ (1 ∷ [] , cut) ∷ [])
  last-answer = refl , refl

  ----------------------------------------------------------------------
  -- Two different searches with 3 left each. A request for one answer stops at the answer
  -- of the first, and goes to the end of the second. So as much left is the same only
  -- within one search (`same-place`).

  two-searches : (statuses (1 answers-within 3 ∷ []) (by-rounds 1 (choice [] (ret 5) fail)) ≡ cut ∷ [])
               × ((statuses (1 answers-within 3 ∷ []) (by-rounds 1 (choice [] (fail {Nat}) fail)) ≡ exhausted ∷ [])
               × ((still-left 1 (choice [] (ret 5) fail) [] ≡ 3) × (still-left 1 (choice [] (fail {Nat}) fail) [] ≡ 3)))
  two-searches = refl , (refl , (refl , refl))
