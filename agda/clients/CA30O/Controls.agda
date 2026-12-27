{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30O, small cases, with CA29O's equation: x + 2 y = 4, x up to 4 and y up to 2. The
-- answers are (4 , 0) from fuel 3 on, and (2 , 1) and (0 , 2) from 5 on. The search ends at 6.
module CA30O.Controls where

open import Kics.Base
open import Kics.Runtime using (Status ; cut ; exhausted)
open import CA29O.Page
open import CA29O.Controls using (want ; of-search)
open import CA30O.Join

-- The page behind this one, from the same search. It starts with the number that was returned.
then : (fuel : Nat) → Page → Nat → Page
then fuel (page _ _ next _ _) n = of-search fuel next n

-- Both ways to check give out this page.
gives : (fuel start m n : Nat) → Page → Set
gives fuel start m n l = (one-by-one (want fuel start m) n first (then fuel first n) ≡ right l) × (all-at-once (want fuel start m) n first (then fuel first n) ≡ right l)
  where
  first = of-search fuel start m

------------------------------------------------------------------------
-- Right pairs

-- A further row, cut and ended
more-left : gives 5 0 1 1 (page (want 5 0 2) ((4 , 0) ∷ (2 , 1) ∷ []) 2 true cut) × gives 6 0 1 1 (page (want 6 0 2) ((4 , 0) ∷ (2 , 1) ∷ []) 2 true exhausted)
more-left = (refl , refl) , (refl , refl)

-- All rows are there: the first flag says so in both cases, and only the second one tells a
-- search that was cut from one that has ended.
none-left : gives 5 0 2 2 (page (want 5 0 4) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 false cut) × gives 6 0 2 2 (page (want 6 0 4) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 false exhausted)
none-left = (refl , refl) , (refl , refl)

-- A page of length 0 first, second, and both times
no-length : gives 5 1 0 1 (page (want 5 1 1) ((2 , 1) ∷ []) 2 true cut) × (gives 5 1 1 0 (page (want 5 1 1) ((2 , 1) ∷ []) 2 true cut) × gives 5 1 0 0 (page (want 5 1 0) [] 1 true cut))
no-length = (refl , refl) , (refl , refl) , (refl , refl)

-- The first page isn't full. So the second starts at 3, and not at 0 + 4.
not-full : gives 5 0 4 2 (page (want 5 0 6) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 false cut)
not-full = refl , refl

past-end : gives 5 7 2 2 (page (want 5 7 4) [] 7 false cut) × gives 6 7 2 2 (page (want 6 7 4) [] 7 false exhausted)
past-end = (refl , refl) , (refl , refl)

------------------------------------------------------------------------
-- The same empty page, but for another fuel or another equation

all-three = of-search 5 0 3

contents : Page → List (Nat × Nat) × (Nat × (Bool × Status))
contents (page _ vs next more end) = vs , next , more , end

other-fuel : (contents (of-search 4 3 2) ≡ contents (of-search 5 3 2)) × ((join all-three (of-search 4 3 2) ≡ other-query)
           × ((one-by-one (want 5 0 3) 2 all-three (of-search 4 3 2) ≡ second-wrong other-question) × (all-at-once (want 5 0 3) 2 all-three (of-search 4 3 2) ≡ not-joined other-query)))
other-fuel = refl , refl , refl , refl

for-five : Page                     -- x + 2 y = 5
for-five = page (asks 0 5 4 2 5 3 2) [] 3 false cut

other-equation : (verdict (asks 0 5 4 2 5 3 2) for-five ≡ nothing) × ((contents for-five ≡ contents (of-search 5 3 2)) × ((join all-three for-five ≡ other-query)
               × ((one-by-one (want 5 0 3) 2 all-three for-five ≡ second-wrong other-question) × (all-at-once (want 5 0 3) 2 all-three for-five ≡ not-joined other-query))))
other-equation = refl , refl , refl , refl , refl

same-query-neighbour : gives 5 0 3 2 (page (want 5 0 5) ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) 3 false cut)
same-query-neighbour = refl , refl

------------------------------------------------------------------------
-- Pages that aren't adjacent, and what the check at once doesn't see

gap : join (of-search 5 0 1) (of-search 5 2 1) ≡ not-next
gap = refl

row-twice : join (of-search 5 0 2) (of-search 5 1 2) ≡ not-next
row-twice = refl

-- One row and then two, where two and then one were asked for. The longer page is the same.
other-split : (one-by-one (want 5 0 2) 1 (of-search 5 0 1) (of-search 5 1 2) ≡ first-wrong other-question) × (all-at-once (want 5 0 2) 1 (of-search 5 0 1) (of-search 5 1 2) ≡ right (of-search 5 0 3))
other-split = refl , refl

-- A first page with both flags wrong. They don't go into the longer page.
lying : Page
lying = page (want 5 0 2) ((4 , 0) ∷ (2 , 1) ∷ []) 2 false exhausted

false-flags : (one-by-one (want 5 0 2) 1 lying (of-search 5 2 1) ≡ first-wrong wrong-status) × (all-at-once (want 5 0 2) 1 lying (of-search 5 2 1) ≡ right (of-search 5 0 3))
false-flags = refl , refl
