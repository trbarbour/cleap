{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29O, small cases: x + 2 y = 4 with x up to 4 and y up to 2. The answers are (4 , 0)
-- from fuel 3 on, and (2 , 1) and (0 , 2) from 5 on. The search ends at 6.
module CA29O.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA11H.Workload using (tied; result)
open import CA28K.Check using (check-reply)
open import CA29O.Page

want : (fuel start most : Nat) → Question
want fuel start most = asks 0 4 4 2 fuel start most

of-search : (fuel start most : Nat) → Page
of-search fuel start most = cut-out (want fuel start most) (result tied 4 4 2 fuel)

------------------------------------------------------------------------
-- Right pages, cut out of the generated search. Whether more rows follow and whether the
-- search has ended are independent: all four cases are there.

more-and-cut : (of-search 5 0 2 ≡ page (want 5 0 2) ((4 , 0) ∷ (2 , 1) ∷ []) 2 true cut) × (verdict (want 5 0 2) (of-search 5 0 2) ≡ nothing)
more-and-cut = refl , refl

more-and-ended : (of-search 6 0 2 ≡ page (want 6 0 2) ((4 , 0) ∷ (2 , 1) ∷ []) 2 true exhausted) × (verdict (want 6 0 2) (of-search 6 0 2) ≡ nothing)
more-and-ended = refl , refl

-- All three rows are there, and the search is cut. More fuel ends it and brings no row.
none-and-cut : (of-search 5 2 2 ≡ page (want 5 2 2) ((0 , 2) ∷ []) 3 false cut) × (verdict (want 5 2 2) (of-search 5 2 2) ≡ nothing)
none-and-cut = refl , refl

none-and-ended : (of-search 6 2 2 ≡ page (want 6 2 2) ((0 , 2) ∷ []) 3 false exhausted) × (verdict (want 6 2 2) (of-search 6 2 2) ≡ nothing)
none-and-ended = refl , refl

-- Here, too, no row is left that the fuel pays for, but with 5 there are two more.
none-yet : (of-search 4 0 2 ≡ page (want 4 0 2) ((4 , 0) ∷ []) 1 false cut) × (verdict (want 4 0 2) (of-search 4 0 2) ≡ nothing)
none-yet = refl , refl

-- No rows wanted, before and at the end, and a start behind the end
no-length : (of-search 5 1 0 ≡ page (want 5 1 0) [] 1 true cut) × ((verdict (want 5 1 0) (of-search 5 1 0) ≡ nothing)
          × ((of-search 5 3 0 ≡ page (want 5 3 0) [] 3 false cut) × (verdict (want 5 3 0) (of-search 5 3 0) ≡ nothing)))
no-length = refl , refl , refl , refl

behind-end : (of-search 5 7 2 ≡ page (want 5 7 2) [] 7 false cut) × (verdict (want 5 7 2) (of-search 5 7 2) ≡ nothing)
behind-end = refl , refl

------------------------------------------------------------------------
-- Wrong pages

missing-middle : verdict (want 5 0 2) (page (want 5 0 2) ((4 , 0) ∷ (0 , 2) ∷ []) 2 false cut) ≡ just wrong-row
missing-middle = refl

twice : verdict (want 5 0 2) (page (want 5 0 2) ((4 , 0) ∷ (4 , 0) ∷ []) 2 true cut) ≡ just wrong-row
twice = refl

one-too-many : verdict (want 5 0 2) (page (want 5 0 2) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 false cut) ≡ just too-long
one-too-many = refl

one-short : verdict (want 5 0 2) (page (want 5 0 2) ((4 , 0) ∷ []) 1 true cut) ≡ just too-short
one-short = refl

-- With no rows at all, a page can still be wrong about what follows.
false-next : verdict (want 5 1 0) (page (want 5 1 0) [] 2 true cut) ≡ just wrong-next
false-next = refl

false-more : (verdict (want 5 0 2) (page (want 5 0 2) ((4 , 0) ∷ (2 , 1) ∷ []) 2 false cut) ≡ just wrong-more)
           × (verdict (want 5 2 2) (page (want 5 2 2) ((0 , 2) ∷ []) 3 true cut) ≡ just wrong-more)
false-more = refl , refl

false-end : verdict (want 5 0 2) (page (want 5 0 2) ((4 , 0) ∷ (2 , 1) ∷ []) 2 true exhausted) ≡ just wrong-status
false-end = refl

-- Right for another question: another fuel, another length, another bound
elsewhere : (verdict (want 5 0 2) (of-search 6 0 2) ≡ just other-question) × ((verdict (want 5 0 2) (of-search 5 0 3) ≡ just other-question)
          × (verdict (want 5 0 2) (page (asks 0 4 5 2 5 0 2) ((4 , 0) ∷ (2 , 1) ∷ []) 2 true cut) ≡ just other-question))
elsewhere = refl , refl , refl

-- CA28K's check of a whole reply refuses the shortened page, as it has to.
whole-only : (check-reply 0 4 4 2 5 0 ((4 , 0) ∷ (2 , 1) ∷ []) cut ≡ false) × (check-reply 0 4 4 2 5 0 ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) cut ≡ true)
whole-only = refl , refl
