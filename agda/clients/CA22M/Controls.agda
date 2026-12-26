{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22M, small events, with everything shown written by hand. `deep` has the answers 2
-- and 1, after 3 and 8 of its 9 transitions, and `pairs` has 7 and 7, after 5 and 7 of 8
-- (CA20J.Controls). The first limit is 1.
module CA22M.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree; Status; exhausted; cut)
open import CA10J.Linked
open import CA11J.Controls using (draws)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed; by-rounds-in; serve-in)
open import CA11J.RoundsStoresCertified using (more-alike)
open import CA12A.Controls using (deep)
open import CA17A.Controls using (pairs)
open import CA18A.Occurrences using (place)
open import CA19I.Stores using (page₂; origin₂)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22M.Client
open import CA22M.Exact using (At; by-way-of; same-origins)

private
  the : Tree Nat → ⊤ → Tree Nat
  the t _ = t

from : Tree Nat → Keeping → Nat → List Event → List (Shown Nat)
from t h T es = show-all (the t) 1 tt es (from-number (the t) 1 tt h T)

one : Event
one = page (1 answers-within 100)

opaque
  unfolding more-counted more-countedᶜ from-list

  -- From the beginning, with a move after each page and the check in calls of 2. The second
  -- 7 comes once, and the numbers go on.
  each-page : (h : Keeping) → Set
  each-page h = from pairs h 0 (one ∷ move-to compressed ∷ allow 2 ∷ allow 2 ∷ allow 2 ∷ one ∷ move-to list ∷ allow 100 ∷ one ∷ [])
              ≡ answered (7 ∷ []) 5 cut ∷ missing 5 ∷ missing 3 ∷ missing 1 ∷ there ∷ answered (7 ∷ []) 7 cut ∷ missing 7 ∷ there ∷ answered [] 8 exhausted ∷ []
  from-list-on : each-page list
  from-list-on = refl
  from-compressed-on : each-page compressed
  from-compressed-on = refl

  -- A page is asked for too early, and the client moves in the middle of a check: it begins again.
  too-early : from deep compressed 3 (one ∷ allow 2 ∷ one ∷ move-to list ∷ allow 3 ∷ one ∷ [])
            ≡ missing 3 ∷ missing 1 ∷ missing 1 ∷ missing 3 ∷ there ∷ answered (1 ∷ []) 8 cut ∷ []
  too-early = refl

  -- The whole search has 9 transitions. A replay that ends with it is there, and its next
  -- page is empty. One more is an overrun: no such number.
  exhausted-replay : (h : Keeping) → Set
  exhausted-replay h = from deep h 9 (allow 8 ∷ allow 1 ∷ one ∷ []) ≡ missing 1 ∷ there ∷ answered [] 9 exhausted ∷ []
  invalid-overrun : (h : Keeping) → Set
  invalid-overrun h = from deep h 10 (allow 8 ∷ allow 1 ∷ one ∷ move-to list ∷ []) ≡ missing 2 ∷ no-such-number ∷ no-such-number ∷ no-such-number ∷ []
  at-the-end : (exhausted-replay list × exhausted-replay compressed) × (invalid-overrun list × invalid-overrun compressed)
  at-the-end = (refl , refl) , (refl , refl)

  -- A number that nobody could count to costs no more than the search.
  huge : from deep compressed 1000000000000000000000000000000 (allow 8 ∷ allow 100 ∷ []) ≡ missing 999999999999999999999999999992 ∷ no-such-number ∷ []
  huge = refl

  -- No allowance does nothing, and the number 0 needs none.
  nothing-allowed : (from deep list 3 (allow 0 ∷ []) ≡ missing 3 ∷ []) × (from deep list 0 (allow 0 ∷ one ∷ []) ≡ there ∷ answered (2 ∷ []) 3 cut ∷ [])
  nothing-allowed = refl , refl

  -- Wrong on purpose. A client that saves the transitions since its last restart, 2, and not
  -- all 7, gets the first 7 again.
  since-restart : from pairs list 2 (allow 2 ∷ one ∷ []) ≡ there ∷ answered (7 ∷ []) 5 cut ∷ []
  since-restart = refl

------------------------------------------------------------------------
-- Origins of equal answers. `draws` has the value (2 , 0) at the places 1, 3 and 5.

history calls-made : List Request
history    = 2 answers-within 100 ∷ []
calls-made = whole 5 ∷ whole 9 ∷ []
two three : List Request
two   = 2 answers-within 100 ∷ []
three = 3 answers-within 100 ∷ []

opaque
  unfolding more-alike

  -- Two answers from the compressed store are 14 transitions. The list gets there by a check
  -- in two calls, of 5 and of the 9 that are missing then.
  served : At 0 (shape draws) compressed 14 (snd (serve-in compressed history (by-rounds-in compressed 0 (shape draws))))
  served = by-way-of history refl refl
  checked : At 0 (shape draws) list 14 (snd (serve-in list calls-made (by-rounds-in list 0 (shape draws))))
  checked = by-way-of calls-made refl refl

  -- The next (2 , 0), on a page of two and on one of three.
  in-two : (2 , 0) ∈ page₂ compressed draws 0 (At.way served) two
  in-two = inr (inl refl)
  in-three : (2 , 0) ∈ page₂ list draws 0 (At.way checked) three
  in-three = inr (inl refl)
  one-place : place (page₂ compressed draws 0 (At.way served) two) in-two ≡ place (page₂ list draws 0 (At.way checked) three) in-three
  one-place = refl

one-origin : origin₂ compressed draws 0 (At.way served) two in-two ≡ origin₂ list draws 0 (At.way checked) three in-three
one-origin = same-origins draws 0 served checked two three in-two in-three one-place
