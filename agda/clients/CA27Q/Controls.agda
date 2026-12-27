{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27Q, small cases with everything seen written by hand. `the-deep` (Saved.Controls) has 9
-- transitions, with the answers 2 and 1 after 3 and 8 of them. The first limit is 1. Beside what is
-- seen stand the transitions made again, the new ones, and the symbols read.
module CA27Q.Controls where

open import Kics.Base
open import Kics.Runtime using (exhausted; cut)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (All-pairs)
open import CA23D.Limited using (work; page; move-to; answered; there; suspended; out-of-credit; no-such-number)
open import CA11J.Rounds using (_answers-within_)
open import CA24A.Declining using (declined) renaming (passed to by-guard)
open import CA25I.Controls using (at-number; long; opens; one)
open import CA25I.Desk using (Command; tell; text-of; close)
open import CA26Q.Desk using (Policy; reserving; sharing; told; opened; unfunded; closed; no-text; out-of-commands)
open import Saved.Controls using (the-deep; small)
open import CA27Q.Shared

Seen′ : Set
Seen′ = Seen small

ok : _ → Seen′
ok o = passed (told (by-guard o))

free : Seen′ → Line small
free o = o , (0 , (0 , 0))

makes : Nat → Seen′ → Line small
makes n o = o , (0 , (n , 0))

again : Nat → Seen′ → Line small
again n o = o , (n , (0 , 0))

in-place : (name number : Nat) → Line small
in-place n T = passed (opened n T) , (0 , (0 , long T))

no-more : Line small
no-more = free (passed out-of-commands)

text-at : (name replayed number : Nat) → Line small
text-at n m T = again m (at-the-end n (its-text (at-number T)))

-- With enough input.
run : Policy → (commands credit allowance slots : Nat) → List (Command small) → List (Line small)
run ρ m C P S cs = serve small ρ m (says small cs) (opening-desk small C P 1000 S)

pages : (quota : Nat) → _
pages q = page (9 answers-within q)

-- The second search spends what the first would need, if nothing is set aside.
Unreserved : List (Command small)
Unreserved = opens list (at-number 3) ∷ opens list (at-number 5) ∷ tell 1 (work 9) ∷ text-of 1 ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  -- Two searches and an allowance of 7. The first page takes 5 of them. The second search asks
  -- for 4 and gets 2. Neither balance pays for the other: 10 of the credit are still free.
  Competing : Keeping → Keeping → Set
  Competing h h′ = run reserving 99 13 7 2 (opens h (at-number 3) ∷ opens h′ (at-number 0) ∷ tell 0 (work 9) ∷ tell 0 (pages 5) ∷ tell 1 (pages 4) ∷ tell 1 (pages 1) ∷ tell 0 (pages 0) ∷ tell 1 (move-to h) ∷ tell 1 (work 9) ∷ [])
    ≡ in-place 0 3 ∷ in-place 1 0 ∷ again 3 (ok there) ∷ makes 5 (ok (answered (1 ∷ []) 8 cut)) ∷ makes 2 (out-of-pages [] 2) ∷ free (out-of-pages [] 2) ∷ free (ok (answered [] 8 cut)) ∷ free (ok (suspended 2)) ∷ again 2 (ok there) ∷ []
  competing : All-pairs Competing
  competing = (refl , refl) , (refl , refl)

  -- An allowance that is used up by a page's own quota isn't short. The next page is, and a
  -- page that has nothing more to make isn't, though nothing is left.
  exact : run reserving 99 0 5 1 (opens list (at-number 0) ∷ tell 0 (pages 5) ∷ tell 0 (pages 1) ∷ [])
    ≡ in-place 0 0 ∷ makes 5 (ok (answered (2 ∷ []) 5 cut)) ∷ free (out-of-pages [] 5) ∷ []
  exact = refl
  exact-end : run reserving 99 0 9 1 (opens list (at-number 0) ∷ tell 0 (pages 99) ∷ tell 0 (pages 99) ∷ [])
    ≡ in-place 0 0 ∷ makes 9 (ok (answered (2 ∷ 1 ∷ []) 9 exhausted)) ∷ free (ok (answered [] 9 exhausted)) ∷ []
  exact-end = refl

  -- The last command is a page. The next one isn't served, and the text comes in its place.
  after-page : run reserving 2 0 9 1 (opens list (at-number 0) ∷ tell 0 one ∷ text-of 0 ∷ [])
    ≡ in-place 0 0 ∷ makes 3 (ok (answered (2 ∷ []) 3 cut)) ∷ no-more ∷ text-at 0 0 3 ∷ []
  after-page = refl

  -- The last command is an opening, a part of a replay, or a move of a search with new pages. What
  -- is missing is made at the cap: 3, then 2, and then 8 again.
  LastReplay : Keeping → Keeping → Set
  LastReplay h h′ = (run reserving 1 3 0 1 (opens h (at-number 3) ∷ tell 0 (work 9) ∷ []) ≡ in-place 0 3 ∷ no-more ∷ text-at 0 3 3 ∷ [])
    × ((run reserving 2 3 0 1 (opens h (at-number 3) ∷ tell 0 (work 1) ∷ tell 0 (work 9) ∷ []) ≡ in-place 0 3 ∷ again 1 (ok (suspended 2)) ∷ no-more ∷ text-at 0 2 3 ∷ [])
    × (run reserving 4 11 5 1 (opens h (at-number 3) ∷ tell 0 (work 9) ∷ tell 0 one ∷ tell 0 (move-to h′) ∷ tell 0 (work 9) ∷ [])
      ≡ in-place 0 3 ∷ again 3 (ok there) ∷ makes 5 (ok (answered (1 ∷ []) 8 cut)) ∷ free (ok (suspended 8)) ∷ no-more ∷ text-at 0 8 8 ∷ []))
  last-replay : All-pairs LastReplay
  last-replay = ((refl , (refl , refl)) , (refl , (refl , refl))) , ((refl , (refl , refl)) , (refl , (refl , refl)))

  -- With one less the move is declined, and the text is there at once.
  declined-move : run reserving 4 10 5 1 (opens list (at-number 3) ∷ tell 0 (work 9) ∷ tell 0 one ∷ tell 0 (move-to list) ∷ tell 0 (work 9) ∷ [])
    ≡ in-place 0 3 ∷ again 3 (ok there) ∷ makes 5 (ok (answered (1 ∷ []) 8 cut)) ∷ free (passed (told (declined 8 7))) ∷ no-more ∷ text-at 0 0 8 ∷ []
  declined-move = refl

  -- A number past the end is found at the cap, after the 9 that there are, and also before it.
  -- The other search has its text all the same. One line for each, the newest first.
  overrun : run reserving 2 13 0 2 (opens list (at-number 3) ∷ opens compressed (at-number 10) ∷ text-of 0 ∷ [])
    ≡ in-place 0 3 ∷ in-place 1 10 ∷ no-more ∷ again 9 (at-the-end 1 wrong-number) ∷ text-at 0 3 3 ∷ []
  overrun = refl
  overrun-before : run reserving 3 10 9 1 (opens list (at-number 10) ∷ tell 0 (work 99) ∷ tell 0 one ∷ tell 0 one ∷ [])
    ≡ in-place 0 10 ∷ again 9 (ok no-such-number) ∷ free (ok no-such-number) ∷ no-more ∷ free (at-the-end 0 wrong-number) ∷ []
  overrun-before = refl

  -- Without the reservation the cap can't promise it. With it, the second text
  -- isn't opened.
  unpaid-end : run sharing 3 6 0 2 Unreserved ≡ in-place 0 3 ∷ in-place 1 5 ∷ again 5 (ok there) ∷ no-more ∷ text-at 1 0 5 ∷ again 1 (at-the-end 0 (unpaid 2)) ∷ []
  unpaid-end = refl
  paid-end : run reserving 3 6 0 2 Unreserved
    ≡ in-place 0 3 ∷ (passed (unfunded 5 3) , (0 , (0 , long 5))) ∷ free (passed CA26Q.Desk.nobody) ∷ no-more ∷ text-at 0 3 3 ∷ []
  paid-end = refl

  -- No command at all, nothing open, a closed search, and a caller that is done at the cap.
  nothing-open : (run reserving 0 9 9 1 (text-of 0 ∷ []) ≡ no-more ∷ []) × ((run reserving 0 9 9 1 [] ≡ [])
    × ((run reserving 2 9 9 1 (opens list (at-number 3) ∷ close 0 ∷ close 0 ∷ []) ≡ in-place 0 3 ∷ free (passed closed) ∷ no-more ∷ [])
    × (run reserving 1 9 9 1 (opens list (at-number 3) ∷ []) ≡ in-place 0 3 ∷ [])))
  nothing-open = refl , (refl , (refl , refl))
