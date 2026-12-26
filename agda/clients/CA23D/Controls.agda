{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23D, small events, with everything shown written by hand. `deep` has 9 transitions,
-- with the answers 2 and 1 after 3 and 8 of them, and `pairs` has 7 and 7, after 5 and 7 of
-- 8 (CA20J.Controls). The first limit is 1. Beside what is shown stands the charge.
module CA23D.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (Tree; Status; exhausted; cut; _≤_)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA12A.Controls using (deep)
open import CA17A.Controls using (pairs)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited
open import CA23D.Compared
open import CA23D.Within using (never-more; charged)

private
  the : Tree Nat → ⊤ → Tree Nat
  the t _ = t

from : Tree Nat → Keeping → (T C : Nat) → List Event → List (Shown Nat × Nat)
from t h T C es = show-all (the t) 1 tt es (begun (the t) 1 tt h T C)

one : Event
one = page (1 answers-within 100)

-- A statement for all four pairs of stores, two of them with a move to the same.
All-pairs : (Keeping → Keeping → Set) → Set
All-pairs P = (P list list × P list compressed) × (P compressed list × P compressed compressed)

same-tree : nine ≡ deep
same-tree = refl

opaque
  unfolding more-counted more-countedᶜ from-list

  -- The example of the brief. The number is 10, one more than the search. Eight transitions
  -- and a move, twice, and then nine: 25 altogether, and a credit of 25 is enough for that.
  Eight-and-move : Keeping → Keeping → Set
  Eight-and-move h h′ = from deep h 10 25 (work 8 ∷ move-to h′ ∷ work 8 ∷ move-to h ∷ work 8 ∷ work 1 ∷ [])
    ≡ (suspended 2 , 8) ∷ (suspended 10 , 0) ∷ (suspended 2 , 8) ∷ (suspended 10 , 0) ∷ (suspended 2 , 8) ∷ (no-such-number , 1) ∷ []
  eight-and-move : All-pairs Eight-and-move
  eight-and-move = (refl , refl) , (refl , refl)

  -- With a credit of 12 the second replay is stopped after four, and the third has nothing.
  -- Neither says that the number is wrong.
  Twelve : Keeping → Keeping → Set
  Twelve h h′ = from deep h 10 12 (work 8 ∷ move-to h′ ∷ work 8 ∷ move-to h ∷ work 8 ∷ one ∷ [])
    ≡ (suspended 2 , 8) ∷ (suspended 10 , 0) ∷ (out-of-credit 6 , 4) ∷ (out-of-credit 10 , 0) ∷ (out-of-credit 10 , 0) ∷ (out-of-credit 10 , 0) ∷ []
  twelve : All-pairs Twelve
  twelve = (refl , refl) , (refl , refl)

  -- Without a move nine are enough to find out, and eight aren't. With eight, the number 9,
  -- which the search has, looks no different but for what is missing.
  just-enough : (from deep list 10 9 (work 8 ∷ work 8 ∷ []) ≡ (suspended 2 , 8) ∷ (no-such-number , 1) ∷ [])
              × (from deep compressed 10 8 (work 100 ∷ work 1 ∷ []) ≡ (out-of-credit 2 , 8) ∷ (out-of-credit 2 , 0) ∷ [])
  just-enough = refl , refl
  the-last-number : (from deep list 9 9 (work 100 ∷ one ∷ []) ≡ (there , 9) ∷ (answered [] 9 exhausted , 0) ∷ [])
                  × (from deep list 9 8 (work 100 ∷ work 1 ∷ []) ≡ (out-of-credit 1 , 8) ∷ (out-of-credit 1 , 0) ∷ [])
  the-last-number = refl , refl

  -- A huge allowance is charged with the transitions made, and a huge number costs no more
  -- than the search.
  huge : from deep compressed 1000000000000000000000000000000 100 (work 1000000000000000000000000000000 ∷ work 5 ∷ []) ≡ (no-such-number , 9) ∷ (no-such-number , 0) ∷ []
  huge = refl

  -- From the beginning, with a move after each page. The pages are new work and aren't
  -- charged. The second 7 comes once. After the last move there is credit for 4 of 8.
  Paging : Keeping → Keeping → Set
  Paging h h′ = from pairs h 0 16 (one ∷ move-to h′ ∷ work 2 ∷ one ∷ work 9 ∷ one ∷ move-to h ∷ work 9 ∷ one ∷ move-to h ∷ work 9 ∷ [])
    ≡ (answered (7 ∷ []) 5 cut , 0) ∷ (suspended 5 , 0) ∷ (suspended 3 , 2) ∷ (suspended 3 , 0) ∷ (there , 3) ∷ (answered (7 ∷ []) 7 cut , 0)
    ∷ (suspended 7 , 0) ∷ (there , 7) ∷ (answered [] 8 exhausted , 0) ∷ (suspended 8 , 0) ∷ (out-of-credit 4 , 4) ∷ []
  paging : All-pairs Paging
  paging = (refl , refl) , (refl , refl)

  -- No credit at all: the number 0 needs none, and no other gets anywhere.
  nothing-given : (from deep list 0 0 (one ∷ []) ≡ (answered (2 ∷ []) 3 cut , 0) ∷ []) × (from deep list 3 0 (work 9 ∷ []) ≡ (out-of-credit 3 , 0) ∷ [])
  nothing-given = refl , refl

------------------------------------------------------------------------
-- Wrong on purpose: the credit given back at a move

reset : Tree Nat → Keeping → (T C : Nat) → List Event → List (Shown Nat × Nat)
reset t h T C es = show-reset C (the t) 1 tt es (begun (the t) 1 tt h T C)

-- Eight transitions and a move to the same store, n times.
rounds : Nat → List Event
rounds zero    = []
rounds (suc n) = work 8 ∷ move-to list ∷ rounds n

eights : Nat → Nat
eights zero    = 0
eights (suc n) = 8 + eights n

opaque
  unfolding more-counted more-countedᶜ from-list

  -- This client replays without end, though each session keeps to the credit of 12.
  forever : (n : Nat) → total (reset deep list 10 12 (rounds n)) ≡ eights n
  forever zero    = refl
  forever (suc n) = cong (8 +_) (forever n)

-- The right one stops.
stops : (n : Nat) → charged (the deep) 1 tt (rounds n) (begun (the deep) 1 tt list 10 12) ≤ 12
stops n = never-more (the deep) 1 tt list 10 12 (rounds n)
