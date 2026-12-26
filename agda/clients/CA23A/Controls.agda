{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23A, small schedules, with every page written by hand: its answers, its number,
-- its status and the transitions made again for it. `deep` has 9 transitions, with the
-- answers 2 and 1 after 3 and 8 of them (CA20J.Controls). The first limit is 1.
module CA23A.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree; Status; exhausted; cut)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA12A.Controls using (deep)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23A.Compared
open import CA23A.Exact
open import CA23A.Paging

private
  the : Tree Nat → ⊤ → Tree Nat
  the t _ = t

with-list : Keeping → List After → List Request → List (Page Nat)
with-list h as rs = from-start (the deep) 1 tt by-list h as rs

discarding halving : Keeping → List Request → List (Page Nat)
discarding h rs = from-start (the deep) 1 tt (always h) h tt rs
halving    h rs = from-start (the deep) 1 tt (geometric h) h 0 rs

one : Request
one = 1 answers-within 100

nothing-asked short : List Request
nothing-asked = one ∷ (0 answers-within 5) ∷ (5 answers-within 0) ∷ (0 answers-within 5) ∷ []
short         = (1 answers-within 3) ∷ (1 answers-within 2) ∷ one ∷ []

-- A statement for all four pairs of stores.
All-pairs : (Keeping → Keeping → Set) → Set
All-pairs P = (P list list × P list compressed) × (P compressed list × P compressed compressed)

opaque
  unfolding more-counted more-countedᶜ from-list

  -- Three pages, kept after the second only. The quotas are 100, and the answers come
  -- early: the numbers are 3 and 8, and the replay before the second page has 3 transitions.
  Mixed : Keeping → Keeping → Set
  Mixed h h′ = with-list h (discard h′ ∷ keep ∷ keep ∷ []) (one ∷ one ∷ one ∷ [])
    ≡ page (2 ∷ []) 3 cut 0 ∷ page (1 ∷ []) 8 cut 3 ∷ page [] 9 exhausted 0 ∷ []
  mixed : All-pairs Mixed
  mixed = (refl , refl) , (refl , refl)

  -- Discarded after each page: the second page costs 3 more, and the third 8.
  Each : Keeping → Keeping → Set
  Each h h′ = with-list h (discard h′ ∷ discard h ∷ []) (one ∷ one ∷ one ∷ [])
    ≡ page (2 ∷ []) 3 cut 0 ∷ page (1 ∷ []) 8 cut 3 ∷ page [] 9 exhausted 8 ∷ []
  each : All-pairs Each
  each = (refl , refl) , (refl , refl)

  -- A discard after the last page has no reader and costs nothing.
  last-discard : with-list list (keep ∷ discard list ∷ []) (one ∷ one ∷ []) ≡ with-list list (keep ∷ keep ∷ []) (one ∷ one ∷ [])
  last-discard = refl

  -- Requests that ask for nothing or allow nothing. Each one finds the session discarded,
  -- and pays the whole number again for no transition of its own. Keeping pays nothing.
  zero-work : (discarding list nothing-asked ≡ page (2 ∷ []) 3 cut 0 ∷ page [] 3 cut 3 ∷ page [] 3 cut 3 ∷ page [] 3 cut 3 ∷ [])
            × (with-list list [] nothing-asked ≡ page (2 ∷ []) 3 cut 0 ∷ page [] 3 cut 0 ∷ page [] 3 cut 0 ∷ page [] 3 cut 0 ∷ [])
  zero-work = refl , refl
  -- The geometric policy pays once, since the number hasn't doubled.
  zero-work-once : halving compressed nothing-asked ≡ page (2 ∷ []) 3 cut 0 ∷ page [] 3 cut 3 ∷ page [] 3 cut 0 ∷ page [] 3 cut 0 ∷ []
  zero-work-once = refl

  -- Before the first transition there is nothing to make again.
  at-zero : discarding list ((0 answers-within 5) ∷ one ∷ []) ≡ page [] 0 cut 0 ∷ page (2 ∷ []) 3 cut 0 ∷ []
  at-zero = refl

  -- Nine pages of one transition. Discarding each time makes 36 again, which is nine times
  -- eight halves, and the geometric policy 1 + 2 + 4 + 8.
  by-ones : (made-again (discarding list (ones 9)) ≡ 36) × ((made-again (discarding compressed (ones 9)) ≡ 36) × (triangle 9 ≡ 36))
  by-ones = refl , (refl , refl)
  by-ones-halving : (made-again (halving list (ones 9)) ≡ 15) × (made-again (halving compressed (ones 9)) ≡ 15)
  by-ones-halving = refl , refl

  -- Two wrong counts. The sum of the quotas is past the end after one page, and the answer
  -- 1 is lost. With the replay counted, it is lost after two short pages.
  right-count : counting right-rule (the deep) 1 tt list 0 (one ∷ one ∷ []) ≡ page (2 ∷ []) 3 cut 0 ∷ page (1 ∷ []) 8 cut 3 ∷ []
  right-count = refl
  wrong-quota : counting adds-quota (the deep) 1 tt list 0 (one ∷ one ∷ []) ≡ page (2 ∷ []) 100 cut 0 ∷ page [] 200 exhausted 9 ∷ []
  wrong-quota = refl
  wrong-replay : (counting adds-replay (the deep) 1 tt list 0 short ≡ page (2 ∷ []) 3 cut 0 ∷ page [] 8 cut 3 ∷ page [] 17 exhausted 8 ∷ [])
               × (counting right-rule  (the deep) 1 tt list 0 short ≡ page (2 ∷ []) 3 cut 0 ∷ page [] 5 cut 3 ∷ page (1 ∷ []) 8 cut 5 ∷ [])
  wrong-replay = refl , refl
