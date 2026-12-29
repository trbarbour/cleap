{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34M, small cases with all that is said written by hand. The search is that of CA33M.Controls: 18
-- transitions, with answers after 6, 8, 15 and 17 of them. Its text is at 8, and no page may make more than 4.
module CA34M.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (All-pairs)
open import CA27I.Controls using (wide)
open import CA29K.Room using (Line)
open import CA32M.Controls using (declined)
open import CA33M.Planning using (Needs; needs; least; lengths; pages-for)
open import CA33M.Controls using (with-pages; at-desk; begun; makes-to)
open import CA34M.Schedules

------------------------------------------------------------------------
-- The credit

-- 9 transitions in three pages: two ways with the least credit, and the third needs 3 more.
two-tie : (replay 8 (1 ∷ 4 ∷ 4 ∷ []) ≡ 21) × ((replay 8 (4 ∷ 1 ∷ 4 ∷ []) ≡ 21) × (least 8 9 4 ≡ needs 21 5 9))
two-tie = refl , (refl , refl)
one-loses : replay 8 (4 ∷ 4 ∷ 1 ∷ []) ≡ 24
one-loses = refl

-- More pages can do with the same credit, if a full one is the last.
in-six : replay 8 (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 4 ∷ []) ≡ 21
in-six = refl

-- Of the two, `early` takes the one with the long first page. With two pages there is no choice.
chosen : (early 9 4 ≡ 4 ∷ 1 ∷ 4 ∷ []) × ((lengths 9 4 ≡ 1 ∷ 4 ∷ 4 ∷ []) × (first-most 9 4 ≡ 4))
chosen = refl , (refl , refl)
of-two : (early 7 4 ≡ 3 ∷ 4 ∷ []) × (first-most 7 4 ≡ 3)
of-two = refl , refl
a-multiple : (early 12 4 ≡ 4 ∷ 4 ∷ 4 ∷ []) × ((early 8 4 ≡ 4 ∷ 4 ∷ []) × (first-most 8 4 ≡ 4))
a-multiple = refl , (refl , refl)
one-page : (early 3 4 ≡ 3 ∷ []) × ((replay 8 (3 ∷ []) ≡ 16) × (first-most 3 4 ≡ 3))
one-page = refl , (refl , refl)

-- No work needs the replay alone, though `least` says twice as much. Pages of no length make nothing.
no-work : (early 0 4 ≡ []) × ((replay 8 [] ≡ 8) × (Needs.credit (least 8 0 4) ≡ 16))
no-work = refl , (refl , refl)
no-cap : early 9 0 ≡ []
no-cap = refl

------------------------------------------------------------------------
-- The desk

in-order out-of-order : List (Line wide)
in-order     = begun (makes-to 1 [] 9 cut ∷ makes-to 4 [] 13 cut ∷ makes-to 4 (1 ∷ 11 ∷ []) 17 cut ∷ [])
out-of-order = begun (makes-to 4 [] 12 cut ∷ makes-to 1 [] 13 cut ∷ makes-to 4 (1 ∷ 11 ∷ []) 17 cut ∷ [])

opaque
  unfolding more-counted more-countedᶜ from-list

  nothing-asked : All-pairs λ h h′ → at-desk h (with-pages 8 0) (pages-for []) ≡ begun []
  nothing-asked = (refl , refl) , (refl , refl)

  both-come : All-pairs λ h h′ → (at-desk h (with-pages 21 3) (pages-for (1 ∷ 4 ∷ 4 ∷ [])) ≡ in-order) × (at-desk h (with-pages 21 3) (pages-for (4 ∷ 1 ∷ 4 ∷ [])) ≡ out-of-order)
  both-come = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  neither-comes : All-pairs λ h h′ → (at-desk h (with-pages 20 3) (pages-for (1 ∷ 4 ∷ 4 ∷ [])) ≡ begun (makes-to 1 [] 9 cut ∷ makes-to 4 [] 13 cut ∷ declined 13 12 ∷ []))
                                    × (at-desk h (with-pages 20 3) (pages-for (4 ∷ 1 ∷ 4 ∷ [])) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 1 [] 13 cut ∷ declined 13 12 ∷ []))
  neither-comes = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  third-needs-more : All-pairs λ h h′ → (at-desk h (with-pages 23 3) (pages-for (4 ∷ 4 ∷ 1 ∷ [])) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 4 (1 ∷ []) 16 cut ∷ declined 16 15 ∷ []))
                                       × (at-desk h (with-pages 24 3) (pages-for (4 ∷ 4 ∷ 1 ∷ [])) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 4 (1 ∷ []) 16 cut ∷ makes-to 1 (11 ∷ []) 17 cut ∷ []))
  third-needs-more = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- The search is over in the third of four pages. All its work needs 24. The fourth makes nothing, but it is
  -- declined with less than 26, which is 8 and the end, and not `replay`, 28.
  past-the-end : All-pairs λ h h′ → (at-desk h (with-pages 24 4) (pages-for (4 ∷ 4 ∷ 4 ∷ 4 ∷ [])) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 4 (1 ∷ []) 16 cut ∷ makes-to 2 (11 ∷ []) 18 exhausted ∷ declined 18 16 ∷ []))
                                   × (at-desk h (with-pages 26 4) (pages-for (4 ∷ 4 ∷ 4 ∷ 4 ∷ [])) ≡ begun (makes-to 4 [] 12 cut ∷ makes-to 4 (1 ∷ []) 16 cut ∷ makes-to 2 (11 ∷ []) 18 exhausted ∷ makes-to 0 [] 18 exhausted ∷ []))
  past-the-end = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

as-the-rule-says : replay 8 (4 ∷ 4 ∷ 4 ∷ 4 ∷ []) ≡ 28
as-the-rule-says = refl
