{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31O, small cases, with CA29O's equation: x + 2 y = 4, x up to 4 and y up to 2. The answers are
-- (4 , 0) from fuel 3 on, and (2 , 1) and (0 , 2) from 5 on. The search ends at 6. All that is expected is
-- written by hand.
module CA31O.Controls where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import CA29O.Page
open import CA29O.Controls using (want ; of-search)
open import CA30O.Join using (joined-as ; other-query)
open import CA31O.Sequence

begun : (fuel start : Nat) → List (Nat × Page) → Opened
begun fuel start = from-start 0 4 4 2 fuel start (of-search fuel start 0)

one two three : Row
one   = 4 , 0
two   = 2 , 1
three = 0 , 2

-- What the pages say together
at : (fuel start most next : Nat) → Bool → _ → So-far
at fuel start most next more end = so-far (want fuel start most) next more end

------------------------------------------------------------------------
-- Right sequences

-- Three pages of one row, and the page that they make
by-ones : (begun 5 0 ((1 , of-search 5 0 1) ∷ (1 , of-search 5 1 1) ∷ (1 , of-search 5 2 1) ∷ [])
      ≡ opened ((one ∷ []) then ((two ∷ []) then ((three ∷ []) then ends (at 5 0 3 3 false cut)))))
  × (in-one ((one ∷ []) then ((two ∷ []) then ((three ∷ []) then ends (at 5 0 3 3 false cut)))) ≡ just (of-search 5 0 3))
by-ones = refl , refl

-- No pages. With the page of length 0 that it began with there is a next number, and it is known whether
-- there are rows: at the start, behind the last row, and past the end of a search that has ended.
empty : (begun 5 0 [] ≡ opened (ends (at 5 0 0 0 true cut))) × ((begun 5 3 [] ≡ opened (ends (at 5 3 0 3 false cut))) × (begun 6 7 [] ≡ opened (ends (at 6 7 0 7 false exhausted))))
empty = refl , refl , refl

-- The first page has to be right, too. This one says that nothing follows.
empty-wrong : from-start 0 4 4 2 5 0 (page (want 5 0 0) [] 0 false cut) [] ≡ not-opened wrong-more
empty-wrong = refl

-- The last page is short: two rows were asked for, and there is one.
short-last : begun 5 0 ((2 , of-search 5 0 2) ∷ (2 , of-search 5 2 2) ∷ []) ≡ opened ((one ∷ two ∷ []) then ((three ∷ []) then ends (at 5 0 4 3 false cut)))
short-last = refl

-- A page after the last row is empty. The next number stays 3, and isn't 2 + 2 + 2.
past-last : begun 6 0 ((2 , of-search 6 0 2) ∷ (2 , of-search 6 2 2) ∷ (2 , of-search 6 3 2) ∷ []) ≡ opened ((one ∷ two ∷ []) then ((three ∷ []) then ([] then ends (at 6 0 6 3 false exhausted))))
past-last = refl

-- A short page with rows behind it is refused.
short-middle : begun 5 0 ((2 , page (want 5 0 2) (one ∷ []) 1 true cut) ∷ (2 , of-search 5 1 2) ∷ []) ≡ opened (wrong too-short)
short-middle = refl

-- Pages of length 0 change nothing.
no-length : begun 5 0 ((1 , of-search 5 0 1) ∷ (0 , of-search 5 1 0) ∷ (0 , of-search 5 1 0) ∷ (1 , of-search 5 1 1) ∷ [])
      ≡ opened ((one ∷ []) then ([] then ([] then ((two ∷ []) then ends (at 5 0 2 2 true cut)))))
no-length = refl

------------------------------------------------------------------------
-- Another fuel, and a wrong flag, between right pages

-- The second page is for fuel 6. Its rows are right, and it is refused. The first row was given out.
other-fuel : begun 5 0 ((1 , of-search 5 0 1) ∷ (1 , of-search 6 1 1) ∷ (1 , of-search 5 2 1) ∷ []) ≡ opened ((one ∷ []) then wrong other-question)
other-fuel = refl
other-fuel-joined : all-joined (of-search 5 0 1) (of-search 6 1 1 ∷ of-search 5 2 1 ∷ []) ≡ other-query
other-fuel-joined = refl

-- The page in the middle says that nothing follows. If all pages are joined first, the long page is right,
-- and nobody notices. Someone who had read as far as this page would have stopped without the last row.
lying : Page
lying = page (want 5 1 1) (two ∷ []) 2 false cut

flag-seen : begun 5 0 ((1 , of-search 5 0 1) ∷ (1 , lying) ∷ (1 , of-search 5 2 1) ∷ []) ≡ opened ((one ∷ []) then wrong wrong-more)
flag-seen = refl
flag-hidden : (all-joined (of-search 5 0 1) (lying ∷ of-search 5 2 1 ∷ []) ≡ joined-as (of-search 5 0 3)) × (verdict (want 5 0 3) (of-search 5 0 3) ≡ nothing)
flag-hidden = refl , refl

------------------------------------------------------------------------
-- As long as there are rows

honest : Question → Page
honest (asks p t b c fuel start most) = of-search fuel start most

to-end : (pages grant : Nat) → Fetching
to-end pages grant = fetch honest pages grant (at 5 0 0 0 true cut)

-- One row each time: three pages for three rows, and none to see that there isn't a fourth.
three-pages : to-end 3 1 ≡ ((one ∷ []) then ((two ∷ []) then ((three ∷ []) then no-more-rows (at 5 0 3 3 false cut))))
three-pages = refl
two-pages : to-end 2 1 ≡ ((one ∷ []) then ((two ∷ []) then more-rows (at 5 0 2 2 true cut)))
two-pages = refl

-- With two each time the last page is short.
by-twos : to-end 9 2 ≡ ((one ∷ two ∷ []) then ((three ∷ []) then no-more-rows (at 5 0 4 3 false cut)))
by-twos = refl

-- With length 0 no page is asked for, however many are allowed. If nothing is left that is said first.
standing : (to-end 1000000 0 ≡ standing-still (at 5 0 0 0 true cut)) × (fetch honest 1000000 0 (at 5 3 0 3 false cut) ≡ no-more-rows (at 5 3 0 3 false cut))
standing = refl , refl

-- Someone who always gives the first page again is refused at the second one.
again : fetch (λ _ → of-search 5 0 1) 1000000 1 (at 5 0 0 0 true cut) ≡ ((one ∷ []) then wrong other-question)
again = refl
