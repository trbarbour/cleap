{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20J, small sessions and their one number. `deep` has the answers 2 and 1, after 3
-- and 8 of its 9 transitions. `pairs` has 7 and 7, after 5 and 7 of 8. `split` has 6
-- transitions with the first limit 1, and 5 with the first limit 2.
module CA20J.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep)
open import CA17A.Controls using (split; pairs)
open import CA19J.Controls using (hasty; patient)
open import CA19J.Runs using (spent; quotas)
open import CA20J.Checkpoint

-- What a client sees after going back to a number: the answers so far, and the status.
seen : Nat → Tree Nat → Nat → List Nat × Status
seen first t T = look (replay-all {first = first} {t = t} (having-spent T))
  where
  look : List Nat × Session Nat → List Nat × Status
  look (vs , y) = vs , state-of y

-- And what a request gives then.
then-gives : Nat → Tree Nat → Nat → Request → List Nat
then-gives first t T r = fst (more r (snd (replay-all {first = first} {t = t} (having-spent T))))

accepted-as : Nat → Tree Nat → Nat → Maybe (List Nat × Status)
accepted-as first t T = look (resume {first = first} {t = t} (having-spent T))
  where
  look : Maybe (List Nat × Session Nat) → Maybe (List Nat × Status)
  look nothing         = nothing
  look (just (vs , y)) = just (vs , state-of y)

opaque
  unfolding more-is

  totals : (all-of-it 1 deep ≡ 9) × ((all-of-it 1 pairs ≡ 8) × ((all-of-it 1 split ≡ 6) × (all-of-it 2 split ≡ 5)))
  totals = refl , (refl , (refl , refl))

  ----------------------------------------------------------------------
  -- Nothing asked, nothing wanted, nothing allowed: the number is 0, and it is the beginning.

  no-work : (checkpoint 1 deep [] ≡ having-spent 0) × ((checkpoint 1 deep (0 answers-within 100 ∷ []) ≡ having-spent 0) × (checkpoint 1 deep (1 answers-within 0 ∷ []) ≡ having-spent 0))
  no-work = refl , (refl , refl)
  from-0 : resume {first = 1} {t = deep} (having-spent 0) ≡ just ([] , by-rounds 1 deep)
  from-0 = refl

  -- Failures that were passed after the last answer count, though they show in no answer.
  failures-count : (checkpoint 1 deep hasty ≡ having-spent 3) × (checkpoint 1 deep patient ≡ having-spent 6)
  failures-count = refl , refl
  failures-show : (seen 1 deep 3 ≡ seen 1 deep 6) × ((then-gives 1 deep 3 (1 answers-within 2) ≡ []) × (then-gives 1 deep 6 (1 answers-within 2) ≡ 1 ∷ []))
  failures-show = refl , (refl , refl)

  -- One step before an answer, at it, and one after.
  around-an-answer : (seen 1 deep 2 ≡ ([] , cut)) × ((seen 1 deep 3 ≡ (2 ∷ [] , cut)) × (seen 1 deep 4 ≡ (2 ∷ [] , cut)))
  around-an-answer = refl , (refl , refl)
  one-further : (then-gives 1 deep 3 (1 answers-within 4) ≡ []) × (then-gives 1 deep 4 (1 answers-within 4) ≡ 1 ∷ [])
  one-further = refl , refl

  -- Equal answers. The number says how many of them were given, and what was given last doesn't.
  sevens : (seen 1 pairs 5 ≡ (7 ∷ [] , cut)) × (seen 1 pairs 7 ≡ (7 ∷ 7 ∷ [] , cut))
  sevens = refl , refl

  -- After the last answer. A client that sees only answers can't tell 7 from 8 here: a
  -- request for all gives none. The status can. So `needed` is about replies with their status.
  after-the-last : (then-gives 1 pairs 7 (100 answers-within 100) ≡ []) × ((then-gives 1 pairs 8 (100 answers-within 100) ≡ []) × (seen 1 pairs 8 ≡ (7 ∷ 7 ∷ [] , exhausted)))
  after-the-last = refl , (refl , refl)

  ----------------------------------------------------------------------
  -- The quotas aren't the number. `hasty` found its answer after 3 transitions.

  four-allowed : List Request
  four-allowed = 1 answers-within 4 ∷ []

  quotas-too-many : (quotas hasty ≡ 100) × ((seen 1 deep 100 ≡ (2 ∷ 1 ∷ [] , exhausted)) × (accepted-as 1 deep 100 ≡ nothing))
  quotas-too-many = refl , (refl , refl)

  -- This one is worse. It is a number that other histories have, so nothing refuses it.
  quotas-unnoticed : (spent four-allowed (by-rounds 1 deep) ≡ 3) × ((quotas four-allowed ≡ 4) × (accepted-as 1 deep 4 ≡ just (2 ∷ [] , cut)))
  quotas-unnoticed = refl , (refl , refl)

  ----------------------------------------------------------------------
  -- Which numbers are accepted, and what they don't say

  the-last-one : (accepted-as 1 deep 9 ≡ just (2 ∷ 1 ∷ [] , exhausted)) × (accepted-as 1 deep 10 ≡ nothing)
  the-last-one = refl , refl

  -- The same number for another tree, or another first limit, is accepted too.
  another-query : (accepted-as 1 deep 3 ≡ just (2 ∷ [] , cut)) × ((accepted-as 1 split 3 ≡ just (3 ∷ [] , cut)) × (accepted-as 2 split 3 ≡ just (1 ∷ [] , cut)))
  another-query = refl , (refl , refl)
