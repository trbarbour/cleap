{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26I, small searches, by computing. `deep` (CA12A) has the answers 2 and 1 after 3
-- and 8 of its 9 transitions, with the first limit 1. `sevens` (CA23C) has three equal answers.
module CA26I.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsStores
open import CA11J.RoundsCounted using (resume-at)
open import CA12A.Controls using (deep; failing)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23C.Controls using (numbers; sevens)
open import CA23C.Trace using (silent; yields; ended; going)
open import CA24C.Observed using (notes)
open import CA26I.Probing
open import CA26I.Reading using (gives)
open import CA26I.Right using (result; probes; reached)
open import CA26I.Wrong

from : (h : Keeping) → Nat → SessionIn h Nat
from h T = snd (more-in h (T answers-within T) (by-rounds-in h 1 deep))

seven : (h : Keeping) → SessionIn h Nat
seven h = by-rounds-in h 2 sevens

-- The answer 2 comes first, and then nothing for all of a failing tree.
gap : Tree Nat
gap = choice [] (ret 2) (choice (true ∷ []) (failing 3 (false ∷ true ∷ [])) (ret 1))

opaque
  unfolding more moreᶜ more-countedᶜ more-counted from-list resume-at

  the-notes : notes list 9 (from list 0) ≡ silent (silent (yields 2 (silent (silent (silent (silent (yields 1 (silent ended))))))))
  the-notes = refl

  -- No answers are wanted: 0, and no probe.
  nothing-wanted : (result list 0 9 (from list 0) ≡ just 0) × (probes list 0 9 (from list 0) ≡ [])
  nothing-wanted = refl , refl

  -- The first answer. A limit just at it is enough, and one below isn't.
  first-one : (result list 1 9 (from list 0) ≡ just 3) × ((result compressed 1 3 (from compressed 0) ≡ just 3) × (result compressed 1 2 (from compressed 0) ≡ nothing))
  first-one = refl , (refl , refl)
  its-probes : (probes list 1 9 (from list 0) ≡ 9 ∷ 4 ∷ 2 ∷ 3 ∷ []) × (probes compressed 1 2 (from compressed 0) ≡ 2 ∷ [])
  its-probes = refl , refl

  -- The last answer isn't the end. There is one more transition, and it isn't counted.
  last-one : (result list 2 9 (from list 0) ≡ just 8) × ((result compressed 2 100 (from compressed 0) ≡ just 8) × (state-in list (snd (more-in list (2 answers-within 9) (from list 0))) ≡ cut))
  last-one = refl , (refl , refl)

  -- There is no third, however large the limit is, and one probe says so.
  no-third : (result list 3 100 (from list 0) ≡ nothing) × (probes list 3 100 (from list 0) ≡ 100 ∷ [])
  no-third = refl , refl

  -- From a place in the middle, and on a session that is over.
  later-place : (result compressed 1 9 (from compressed 3) ≡ just 5) × (result list 1 9 (from list 9) ≡ nothing)
  later-place = refl , refl

  -- Equal answers are counted one by one.
  equal-answers : (notes list 5 (seven list) ≡ silent (yields 7 (silent (yields 7 (yields 7 ended)))))
                × ((result list 1 9 (seven list) ≡ just 2) × ((result compressed 2 9 (seven compressed) ≡ just 4) × (result compressed 3 9 (seven compressed) ≡ just 5)))
  equal-answers = refl , (refl , (refl , refl))

  -- Many transitions without an answer. The page for the second answer is the same for all of them.
  long-gap : (result list 1 100 (by-rounds-in list 9 gap) ≡ just 2) × (result compressed 2 100 (by-rounds-in compressed 9 gap) ≡ just 19)
  long-gap = refl , refl

  -- The program's count, and going on.
  counted : probing compressed 1 (from compressed 0) (locate 1 9) 0 0 ≡ tally (just 3) 4 11
  counted = refl
  goes-on : (keep-on list 1 9 (from list 0) ≡ just 3) × ((keep-on compressed 2 9 (from compressed 0) ≡ just 8) × (keep-on list 3 100 (from list 0) ≡ nothing))
  goes-on = refl , (refl , refl)

  -- After a history of 3 transitions the number for the next answer is 3 + 5.
  stored : notes list 2 (resume-at list 1 deep (3 + 5)) ≡ notes compressed 2 (snd (more-in compressed (1 answers-within 9) (reached 1 deep compressed ((1 answers-within 7) ∷ []))))
  stored = refl

  ----------------------------------------------------------------------
  -- WRONG: a page with exactly one answer. The largest page has two, so it finds nothing.

  too-many : (told (λ w → gives list w (from list 0) w) (exactly 1 9) ≡ nothing) × (told (λ w → gives list w (from list 0) w) (exactly 1 7) ≡ just 3)
  too-many = refl , refl

  -- WRONG: halving on equal pages. The place 0 has its answer one transition after the place
  -- 1. The pages differ for 2 transitions, not for 3 to 6, and again for 7.
  comes-back : (differ numbers list compressed (from list 0) (from compressed 1) 2 ≡ 1) × ((differ numbers list compressed (from list 0) (from compressed 1) 3 ≡ 0) × (differ numbers list compressed (from list 0) (from compressed 1) 7 ≡ 1))
  comes-back = refl , (refl , refl)
  misses : (by-pages numbers list compressed (from list 0) (from compressed 1) 6 ≡ nothing) × (by-pages numbers list compressed (from list 0) (from compressed 1) 8 ≡ just 7)
  misses = refl , refl
