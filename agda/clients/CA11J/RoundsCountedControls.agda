{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, the controls for the counted requests, with every number written by hand.
--
-- They pin down what a transition is. The tree `deep` has the answers 2 and 1, after 3 and 8
-- of its 9 transitions, and `pairs` has 7 and 7, after 5 and 7 of 8 (CA20J.Controls). If one
-- of these numbers has to be changed, then every number that was stored before is wrong:
-- raise `counting-version` with it.
module CA11J.RoundsCountedControls where

open import Kics.Base
open import Kics.Runtime using (Tree; Status; exhausted; cut)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed; SessionIn; by-rounds-in; state-in)
open import CA11J.RoundsCounted
open import CA12A.Controls using (deep)
open import CA17A.Controls using (pairs)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)

private
  each : Request
  each = 1 answers-within 100

  -- Each reply: the answers, the transitions and the status.
  Told : Set
  Told = List Nat × (Nat × Status)

  told-by : (h : Keeping) → List Request → SessionIn h Nat → List Told
  told-by h []       x = []
  told-by h (r ∷ rs) x = on (more-counted-in h r x)
    where
    on : ReplyIn h Nat → List Told
    on (reply-in vs y n) = (vs , (n , state-in h y)) ∷ told-by h rs y

opaque
  unfolding more-counted more-countedᶜ from-list resume-at

  -- Version 1 of the rule.
  rule : (h : Keeping) → Set
  rule h = (told-by h (each ∷ each ∷ each ∷ each ∷ []) (by-rounds-in h 1 deep) ≡ (2 ∷ [] , (3 , cut)) ∷ (1 ∷ [] , (5 , cut)) ∷ ([] , (1 , exhausted)) ∷ ([] , (0 , exhausted)) ∷ [])
         × (told-by h (each ∷ each ∷ each ∷ []) (by-rounds-in h 1 pairs) ≡ (7 ∷ [] , (5 , cut)) ∷ (7 ∷ [] , (2 , cut)) ∷ ([] , (1 , exhausted)) ∷ [])
  version-1 : (counting-version ≡ 1) × (rule list × rule compressed)
  version-1 = refl , ((refl , refl) , (refl , refl))

  -- After the first 7, on either store: the other 7 comes, and comes once.
  resumed-between : (h : Keeping) → Set
  resumed-between h = told-by h (each ∷ each ∷ []) (resume-at h 1 pairs 5) ≡ (7 ∷ [] , (2 , cut)) ∷ ([] , (1 , exhausted)) ∷ []
  equal-answers : resumed-between list × resumed-between compressed
  equal-answers = refl , refl

  -- At the beginning, in a gap without an answer, and at the end.
  elsewhere : (told-by compressed (each ∷ []) (resume-at compressed 1 deep 0) ≡ (2 ∷ [] , (3 , cut)) ∷ [])
    × ((told-by compressed (each ∷ []) (resume-at compressed 1 deep 6) ≡ (1 ∷ [] , (2 , cut)) ∷ []) × (told-by list (each ∷ []) (resume-at list 1 deep 9) ≡ ([] , (0 , exhausted)) ∷ []))
  elsewhere = refl , (refl , refl)

  -- Past the end nothing is refused, and the quota in place of the transitions loses the 1.
  not-noticed : resume-at list 1 deep 10 ≡ resume-at list 1 deep 9
  not-noticed = refl
  from-the-quota : told-by list (each ∷ []) (resume-at list 1 deep 100) ≡ ([] , (0 , exhausted)) ∷ []
  from-the-quota = refl
