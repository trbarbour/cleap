{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35M, small cases with all that is said written by hand. The search is that of CA33M.Controls: 18
-- transitions, with answers after 6, 8, 15 and 17 of them. Its text is at 8.
module CA35M.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (All-pairs)
open import CA27I.Controls using (wide)
open import CA29K.Room using (Line)
open import CA32M.Controls using (declined)
open import CA32M.Steps using (after-it)
open import CA33M.Controls using (with-pages; at-desk; begun; makes-to)
open import CA33M.Planning using (pages-for)
open import CA34M.Schedules using (before)
open import CA35M.Traces
open import CA35M.Last using (silent; pages)
open import Saved.Controls using (the-deep)

yes no : Bool
yes = true
no  = false

------------------------------------------------------------------------
-- Traces alone

-- The search from 8 on
known : Trace
known = no ∷ no ∷ no ∷ no ∷ no ∷ no ∷ yes ∷ no ∷ yes ∷ no ∷ []

-- One answer for each page, and no more than 4 transitions
one-each : Nat → List Request
one-each m = pages m (1 answers-within 4)

-- The first page is stopped by its cap, and the others by answers, at 15 and 17.
three-pages : (stops known (one-each 3) ≡ 4 ∷ 3 ∷ 2 ∷ []) × ((replay-for 8 known (one-each 3) ≡ 23) × (replay-any 8 (one-each 3) ≡ 24))
three-pages = refl , (refl , refl)

-- Ten transitions each. With answers at once the last page begins after 2, and without any after 8.
early-dense : Trace
early-dense = yes ∷ yes ∷ yes ∷ no ∷ no ∷ no ∷ no ∷ no ∷ no ∷ no ∷ []
two-traces : (stops early-dense (one-each 3) ≡ 1 ∷ 1 ∷ 1 ∷ []) × ((replay-for 8 early-dense (one-each 3) ≡ 18)
           × ((stops (silent 10) (one-each 3) ≡ 4 ∷ 4 ∷ 2 ∷ []) × (replay-for 8 (silent 10) (one-each 3) ≡ 24)))
two-traces = refl , (refl , (refl , refl))
-- The less credit buys less work: 3 transitions, and not 10. To come to the end takes four pages more, and
-- they begin later than those of the silent trace.
all-ten : (stops early-dense (one-each 5) ≡ 1 ∷ 1 ∷ 1 ∷ 4 ∷ 3 ∷ []) × (replay-for 8 early-dense (one-each 5) ≡ 23)
all-ten = refl , refl

-- One answer each, after 3 and after 5 transitions. The earlier one needs more credit: it makes the first
-- page stop, and nothing stops the second.
after-3 after-5 : Trace
after-3 = no ∷ no ∷ yes ∷ no ∷ no ∷ no ∷ no ∷ no ∷ no ∷ no ∷ []
after-5 = no ∷ no ∷ no ∷ no ∷ yes ∷ no ∷ no ∷ no ∷ no ∷ no ∷ []
not-by-number : (stops after-3 (one-each 3) ≡ 3 ∷ 4 ∷ 3 ∷ []) × ((before (stops after-3 (one-each 3)) ≡ 7) × ((stops after-5 (one-each 3) ≡ 4 ∷ 1 ∷ 4 ∷ []) × (before (stops after-5 (one-each 3)) ≡ 5)))
not-by-number = refl , (refl , (refl , refl))

-- A page that wants no answer makes nothing, whatever its cap is.
wants-none : stops known ((0 answers-within 4) ∷ (9 answers-within 4) ∷ []) ≡ 0 ∷ 4 ∷ []
wants-none = refl

------------------------------------------------------------------------
-- The desk

three-come : List (Line wide)
three-come = begun (makes-to 4 [] 12 cut ∷ makes-to 3 (1 ∷ []) 15 cut ∷ makes-to 2 (11 ∷ []) 17 cut ∷ [])

opaque
  unfolding more-counted more-countedᶜ from-list

  is-known : recorded 99 (after-it wide the-deep 1 8) ≡ known
  is-known = refl

  -- 23 is enough and 22 is not. The pages of 4, 3 and 2 transitions say the same.
  three-by-answers : All-pairs λ h h′ → (at-desk h (with-pages 23 3) (one-each 3) ≡ three-come) × (at-desk h (with-pages 22 3) (one-each 3) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 3 (1 ∷ []) 15 cut ∷ declined 15 14 ∷ []))
  three-by-answers = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))
  as-whole-ones : All-pairs λ h h′ → at-desk h (with-pages 23 3) (pages-for (4 ∷ 3 ∷ 2 ∷ [])) ≡ three-come
  as-whole-ones = (refl , refl) , (refl , refl)

  -- All answers are there at 17, and yet the search isn't over. The next page makes the last transition.
  not-over : All-pairs λ h h′ → at-desk h (with-pages 25 2) ((2 answers-within 10) ∷ (1 answers-within 4) ∷ []) ≡ begun (makes-to 9 (1 ∷ 11 ∷ []) 17 cut ∷ makes-to 1 [] 18 exhausted ∷ [])
  not-over = (refl , refl) , (refl , refl)

  -- The fifth page begins at the end. It needs 8 and the end, 26, and makes nothing. The caps say 32.
  to-the-end : All-pairs λ h h′ → (at-desk h (with-pages 26 5) (one-each 5) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 3 (1 ∷ []) 15 cut ∷ makes-to 2 (11 ∷ []) 17 cut ∷ makes-to 1 [] 18 exhausted ∷ makes-to 0 [] 18 exhausted ∷ []))
                                × (at-desk h (with-pages 25 5) (one-each 5) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 3 (1 ∷ []) 15 cut ∷ makes-to 2 (11 ∷ []) 17 cut ∷ makes-to 1 [] 18 exhausted ∷ declined 18 17 ∷ []))
  to-the-end = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

by-the-rules : (replay-for 8 known (one-each 5) ≡ 26) × (replay-any 8 (one-each 5) ≡ 32)
by-the-rules = refl , refl
