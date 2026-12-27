{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26H, small cases with everything seen written by hand. The query `the-deep` of
-- Saved.Controls has 9 transitions, with the answers 2 and 1 after 3 and 8 of them, if the first
-- limit is 1. Beside what is seen stand the transitions made again, and the new ones.
module CA26H.Controls where

open import Kics.Base
open import Kics.Runtime using (exhausted; cut)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA23D.Controls using (All-pairs; one)
open import CA23D.Limited hiding (refused)
open import Saved.Controls using (small; the-deep; mine; twins)
open import Saved.Header using (First; as-stored; exactly; Refusal; save; malformed; too-long; other-query; other-first)
open import CA26H.Paged
open import CA26H.Compared
open import CA26H.Right using (after)

Shows : Set
Shows = List (Line small) × Maybe (List Symbol)

data Told : Set where
  text-refused : Refusal → Told
  saw          : Shows → Told

told-by : (Paged small the-deep → Shows) → Opened small the-deep → Told
told-by f (refused why) = text-refused why
told-by f (opened r)    = saw (f r)

-- What is seen, and the text to store at the end.
ask : (credit allowance : Nat) → First → Keeping → (number : Nat) → List Event → Told
ask C P w h T es = told-by (λ r → see small es r , text-of small (after small es r)) (open-paged small C P 60 w the-deep h (save mine 1 T))

stored : Nat → Maybe (List Symbol)
stored T = just (save mine 1 T)

Both : (First → Set) → Set
Both P = P as-stored × P (exactly 1)

-- Two pages of one answer, each with a quota of 9.
two-pages : List Event
two-pages = page (1 answers-within 9) ∷ page (1 answers-within 9) ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  -- The next answer comes after 5 new transitions. The page asks for up to 99, and 5 are left: it
  -- is served in full, on the last unit. There is nothing left for the one after it.
  On-the-last-unit : First → Keeping → Set
  On-the-last-unit w h = ask 3 5 w h 3 (work 9 ∷ one ∷ one ∷ [])
    ≡ saw ((passed there , (3 , 0)) ∷ (passed (answered (1 ∷ []) 8 cut) , (0 , 5)) ∷ (out-of-pages [] 8 , (0 , 0)) ∷ [] , stored 8)
  on-the-last-unit : Both λ w → On-the-last-unit w list × On-the-last-unit w compressed
  on-the-last-unit = (refl , refl) , (refl , refl)

  -- One less, and the page is stopped just before the answer. The four transitions aren't lost:
  -- the text stored then goes on there, and one more transition gives the answer.
  one-short : ask 3 4 as-stored list 3 (work 9 ∷ one ∷ []) ≡ saw ((passed there , (3 , 0)) ∷ (out-of-pages [] 7 , (0 , 4)) ∷ [] , stored 7)
  one-short = refl
  goes-on-there : ask 7 1 as-stored compressed 7 (work 9 ∷ one ∷ []) ≡ saw ((passed there , (7 , 0)) ∷ (passed (answered (1 ∷ []) 8 cut) , (0 , 1)) ∷ [] , stored 8)
  goes-on-there = refl

  -- Two answers wanted, and the allowance ends after the first: it is shown.
  some-of-it : ask 0 4 as-stored list 0 (page (2 answers-within 99) ∷ []) ≡ saw ((out-of-pages (2 ∷ []) 4 , (0 , 4)) ∷ [] , stored 4)
  some-of-it = refl

  -- The search ends on the last unit. That is `exhausted`, and not a matter of the service. An
  -- exhausted search goes on saying so with nothing left.
  ends-on-the-last-unit : ask 8 1 as-stored list 8 (work 9 ∷ one ∷ one ∷ [])
    ≡ saw ((passed there , (8 , 0)) ∷ (passed (answered [] 9 exhausted) , (0 , 1)) ∷ (passed (answered [] 9 exhausted) , (0 , 0)) ∷ [] , stored 9)
  ends-on-the-last-unit = refl

  -- A cut of the search and one of the service. The first page has just its own quota of 2.
  -- The second wanted 2 as well, and got 1.
  two-cuts : ask 3 3 as-stored list 3 (work 9 ∷ page (1 answers-within 2) ∷ page (1 answers-within 2) ∷ [])
    ≡ saw ((passed there , (3 , 0)) ∷ (passed (answered [] 5 cut) , (0 , 2)) ∷ (out-of-pages [] 6 , (0 , 1)) ∷ [] , stored 6)
  two-cuts = refl

  -- No answers wanted, or no transitions: both are answered in full, with nothing left.
  zero-demand : ask 0 0 as-stored list 0 (page (0 answers-within 5) ∷ page (1 answers-within 0) ∷ page (1 answers-within 1) ∷ [])
    ≡ saw ((passed (answered [] 0 cut) , (0 , 0)) ∷ (passed (answered [] 0 cut) , (0 , 0)) ∷ (out-of-pages [] 0 , (0 , 0)) ∷ [] , stored 0)
  zero-demand = refl

  -- What a page added is made again after a move, and then it is replay: 3 + 8 = 11. The
  -- allowance pays for the 5 and the 1 only. A page asked for during the replay costs nothing.
  Moves : Keeping → Keeping → Set
  Moves h h′ = ask 11 6 as-stored h 3 (work 9 ∷ one ∷ move-to h′ ∷ one ∷ work 9 ∷ one ∷ [])
    ≡ saw ((passed there , (3 , 0)) ∷ (passed (answered (1 ∷ []) 8 cut) , (0 , 5)) ∷ (passed (suspended 8) , (0 , 0)) ∷ (passed (suspended 8) , (0 , 0)) ∷ (passed there , (8 , 0))
      ∷ (passed (answered [] 9 exhausted) , (0 , 1)) ∷ [] , stored 9)
  moves : All-pairs Moves
  moves = (refl , refl) , (refl , refl)

  -- Neither pays for the other: no credit and much allowance, and the reverse.
  apart : (ask 2 99 as-stored list 3 (work 9 ∷ one ∷ []) ≡ saw ((passed (out-of-credit 1) , (2 , 0)) ∷ (passed (out-of-credit 1) , (0 , 0)) ∷ [] , nothing))
        × (ask 99 0 as-stored list 3 (work 9 ∷ one ∷ []) ≡ saw ((passed there , (3 , 0)) ∷ (out-of-pages [] 3 , (0 , 0)) ∷ [] , stored 3))
  apart = refl , refl

  -- A text that isn't admitted opens nothing, whatever the two numbers.
  failed-opening : (C P : Nat) → let judged = λ limit w text → told-by (λ r → see small (one ∷ []) r , nothing) (open-paged small C P limit w the-deep list text) in
    (judged 60 as-stored [] ≡ text-refused malformed) × ((judged 60 as-stored (save twins 1 3) ≡ text-refused other-query)
    × ((judged 60 (exactly 2) (save mine 1 3) ≡ text-refused other-first) × (judged 9 as-stored (save mine 1 3) ≡ text-refused too-long)))
  failed-opening C P = refl , (refl , (refl , refl))

  -- Wrong on purpose: charged by the quota. The first page took 3 of 9, and nothing is left.
  by-quota : told-by (λ r → see-by-quota small two-pages r , nothing) (open-paged small 0 9 60 as-stored the-deep list (save mine 1 0))
    ≡ saw ((passed (answered (2 ∷ []) 3 cut) , (0 , 9)) ∷ (out-of-pages [] 3 , (0 , 0)) ∷ [] , nothing)
  by-quota = refl
  by-transitions : ask 0 9 as-stored list 0 two-pages ≡ saw ((passed (answered (2 ∷ []) 3 cut) , (0 , 3)) ∷ (passed (answered (1 ∷ []) 8 cut) , (0 , 5)) ∷ [] , stored 8)
  by-transitions = refl
