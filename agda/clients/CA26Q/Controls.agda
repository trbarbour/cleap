{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26Q, small cases with everything seen written by hand. `the-deep` (Saved.Controls) has 9
-- transitions, with the answers 2 and 1 after 3 and 8 of them. The first limit is 1. Beside what is
-- seen stand the transitions and the symbols charged. The input is enough but for `no-input`.
module CA26Q.Controls where

open import Kics.Base
open import Kics.Runtime using (exhausted; cut)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA23D.Controls using (All-pairs)
open import CA23D.Limited using (Event; work; page; move-to; answered; there; suspended; out-of-credit; no-such-number)
open import CA24A.Declining using (passed; declined)
open import CA25I.Controls using (at-number; long; opens; one)
open import CA25I.Desk using (Command; open-text; tell; text-of; close)
open import Saved.Controls using (the-deep; small)
open import Saved.Header using (as-stored; malformed)
open import CA26Q.Desk

Seen′ : Set
Seen′ = Seen small

ok : _ → Seen′
ok o = told (passed o)

free : Seen′ → Line small
free o = o , (0 , 0)

-- With enough input.
run : Policy → (credit slots commands : Nat) → List (Command small) → List (Line small)
run ρ C S m cs = serve small ρ m (says small cs) (opening-desk small C 1000 S)

-- The first search has come to 3, and has room for one move. The second needs 5.
spending : (h h′ : Keeping) → List (Command small)
spending h h′ = opens h (at-number 3) ∷ tell 0 (work 9) ∷ tell 0 (move-to h′) ∷ opens h (at-number 5) ∷ tell 1 (work 9) ∷ tell 0 (work 9) ∷ tell 0 one ∷ text-of 0 ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  -- One credit of 8. The first search uses 3, and 5 are left when its move is accepted. The second
  -- one then spends all 5. With a guard alone the first is lost: no page, and no text.
  Weaker : Keeping → Keeping → Set
  Weaker h h′ = run sharing 8 2 99 (spending h h′)
    ≡ (opened 0 3 , (0 , long 3)) ∷ (ok there , (3 , 0)) ∷ free (ok (suspended 3)) ∷ (opened 1 5 , (0 , long 5)) ∷ (ok there , (5 , 0)) ∷ free (ok (out-of-credit 3)) ∷ free (ok (out-of-credit 3)) ∷ free no-text ∷ []
  weaker : All-pairs Weaker
  weaker = (refl , refl) , (refl , refl)

  -- With the reservation 2 are free, and the second text isn't opened. The first comes back.
  Stronger : Keeping → Keeping → Set
  Stronger h h′ = run reserving 8 2 99 (spending h h′)
    ≡ (opened 0 3 , (0 , long 3)) ∷ (ok there , (3 , 0)) ∷ free (ok (suspended 3)) ∷ (unfunded 5 2 , (0 , long 5)) ∷ free nobody ∷ (ok there , (3 , 0)) ∷ free (ok (answered (1 ∷ []) 8 cut)) ∷ free (its-text (at-number 8)) ∷ []
  stronger : All-pairs Stronger
  stronger = (refl , refl) , (refl , refl)

  -- In the other order the second is opened first, and the move of the first is declined. It
  -- stays ready, and both have their pages.
  other-order : run reserving 8 2 99 (opens list (at-number 3) ∷ tell 0 (work 9) ∷ opens list (at-number 5) ∷ tell 0 (move-to list) ∷ tell 0 one ∷ tell 1 (work 9) ∷ tell 1 one ∷ [])
    ≡ (opened 0 3 , (0 , long 3)) ∷ (ok there , (3 , 0)) ∷ (opened 1 5 , (0 , long 5)) ∷ free (told (declined 3 0)) ∷ free (ok (answered (1 ∷ []) 8 cut)) ∷ (ok there , (5 , 0)) ∷ free (ok (answered (1 ∷ []) 8 cut)) ∷ []
  other-order = refl

  -- What a reservation costs: the first search never works, and the second isn't opened though
  -- nothing was spent. When the first is closed, all of its part is free again.
  idle : run reserving 5 2 99 (opens list (at-number 5) ∷ opens list (at-number 5) ∷ close 0 ∷ opens list (at-number 5) ∷ tell 1 (work 9) ∷ [])
    ≡ (opened 0 5 , (0 , long 5)) ∷ (unfunded 5 0 , (0 , long 5)) ∷ free closed ∷ (opened 1 5 , (0 , long 5)) ∷ (ok there , (5 , 0)) ∷ []
  idle = refl
  idle-shared : run sharing 5 2 99 (opens list (at-number 5) ∷ opens list (at-number 5) ∷ tell 1 (work 9) ∷ [])
    ≡ (opened 0 5 , (0 , long 5)) ∷ (opened 1 5 , (0 , long 5)) ∷ (ok there , (5 , 0)) ∷ []
  idle-shared = refl

  -- What isn't used goes back. A replay closed after 2 of 5 gives back 3. One for the number 10 is
  -- refused after 9 transitions, and gives back 1. The 4 are enough for a number 4, and then for nothing.
  given-back : run reserving 15 1 99 (opens list (at-number 5) ∷ tell 0 (work 2) ∷ close 0 ∷ opens compressed (at-number 10) ∷ tell 1 (work 99) ∷ close 1 ∷ opens list (at-number 5) ∷ opens list (at-number 4) ∷ tell 2 (work 99) ∷ tell 2 (move-to list) ∷ [])
    ≡ (opened 0 5 , (0 , long 5)) ∷ (ok (suspended 3) , (2 , 0)) ∷ free closed ∷ (opened 1 10 , (0 , long 10)) ∷ (ok no-such-number , (9 , 0)) ∷ free closed
    ∷ (unfunded 5 4 , (0 , long 5)) ∷ (opened 2 4 , (0 , long 4)) ∷ (ok there , (4 , 0)) ∷ free (told (declined 4 0)) ∷ []
  given-back = refl

  -- A move during a replay may use what was set aside for it. After 1 of 3 there are 2 for it and
  -- 1 free: just enough to begin again. Then 1 is missing, and the replay goes on where it was.
  moves : run reserving 4 1 99 (opens list (at-number 3) ∷ tell 0 (work 1) ∷ tell 0 (move-to compressed) ∷ tell 0 (work 1) ∷ tell 0 (move-to list) ∷ tell 0 (work 9) ∷ [])
    ≡ (opened 0 3 , (0 , long 3)) ∷ (ok (suspended 2) , (1 , 0)) ∷ free (ok (suspended 3)) ∷ (ok (suspended 2) , (1 , 0)) ∷ free (told (declined 3 2)) ∷ (ok there , (2 , 0)) ∷ []
  moves = refl

  -- One slot. A text without a slot isn't looked at. The slot is used again, and the name isn't.
  slots : run reserving 99 1 99 (opens list (at-number 3) ∷ opens list (at-number 0) ∷ close 0 ∷ opens list (at-number 0) ∷ tell 0 one ∷ tell 1 one ∷ close 0 ∷ [])
    ≡ (opened 0 3 , (0 , long 3)) ∷ free no-slot ∷ free closed ∷ (opened 1 0 , (0 , long 0)) ∷ free nobody ∷ free (ok (answered (2 ∷ []) 3 cut)) ∷ free nobody ∷ []
  slots = refl

  -- Without any input each attempt is free, so only the commands bound them. The third isn't
  -- served, and nothing after it.
  no-input : serve small reserving 2 (says small (opens list (at-number 3) ∷ opens list (at-number 3) ∷ opens list (at-number 3) ∷ opens list (at-number 3) ∷ [])) (opening-desk small 9 0 1)
    ≡ free out-of-input ∷ free out-of-input ∷ free out-of-commands ∷ []
  no-input = refl

  -- A refused text takes no slot, and a number that is too large costs nothing but its symbols.
  no-harm : run reserving 3 1 99 (opens list [] ∷ opens list (at-number 1000000) ∷ opens list (at-number 3) ∷ tell 0 (work 3) ∷ [])
    ≡ free (refused malformed) ∷ (unfunded 1000000 3 , (0 , long 1000000)) ∷ (opened 0 3 , (0 , long 3)) ∷ (ok there , (3 , 0)) ∷ []
  no-harm = refl
