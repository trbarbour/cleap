{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32O, small cases, with CA31O.Controls' equation: x + 2 y = 4, x up to 4 and y up to 2. The
-- answers are (4 , 0) from fuel 3 on, and (2 , 1) and (0 , 2) from 5 on. The search ends at 6. All that is
-- expected is written by hand.
module CA32O.Controls where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import CA29O.Page
open import CA29O.Controls using (want ; of-search)
open import CA31O.Sequence
open import CA31O.Controls using (one ; two ; three ; at ; lying ; honest)
open import CA32O.Schedule

from : (Question → Page) → (fuel start : Nat) → List Nat → Begun
from answer fuel start = from-zero answer 0 4 4 2 fuel start

-- One, then two, and one that isn't needed. The last page is full.
one-then-two : from honest 5 0 (1 ∷ 2 ∷ 7 ∷ []) ≡ begun ((one ∷ []) then ((two ∷ three ∷ []) then no-more-rows (at 5 0 3 3 false cut) (7 ∷ [])))
one-then-two = refl

-- The last page is short: seven rows were asked for, and there is one.
short-last : from honest 5 0 (2 ∷ 7 ∷ []) ≡ begun ((one ∷ two ∷ []) then ((three ∷ []) then no-more-rows (at 5 0 9 3 false cut) []))
short-last = refl

-- As many as there are rows are enough, and one less isn't.
just-enough : from honest 5 0 (1 ∷ 1 ∷ 1 ∷ []) ≡ begun ((one ∷ []) then ((two ∷ []) then ((three ∷ []) then no-more-rows (at 5 0 3 3 false cut) [])))
just-enough = refl
one-less : from honest 5 0 (1 ∷ 1 ∷ []) ≡ begun ((one ∷ []) then ((two ∷ []) then used-up (at 5 0 2 2 true cut)))
one-less = refl

------------------------------------------------------------------------
-- Grants of 0

-- Nothing else than zeros: nobody is asked, and all is as at the start. With no row left that is said first.
all-zero : (from honest 5 0 (0 ∷ 0 ∷ 0 ∷ []) ≡ begun (no-grant (at 5 0 0 0 true cut) (0 ∷ 0 ∷ [])))
         × (from honest 5 3 (0 ∷ 0 ∷ []) ≡ begun (no-more-rows (at 5 3 0 3 false cut) (0 ∷ 0 ∷ [])))
all-zero = refl , refl

-- One in the middle: it stops there. Whoever takes them out first gets all rows.
zero-between : (from honest 5 0 (1 ∷ 0 ∷ 2 ∷ []) ≡ begun ((one ∷ []) then no-grant (at 5 0 1 1 true cut) (2 ∷ [])))
             × (from honest 5 0 (positives (1 ∷ 0 ∷ 2 ∷ [])) ≡ begun ((one ∷ []) then ((two ∷ three ∷ []) then no-more-rows (at 5 0 3 3 false cut) [])))
zero-between = refl , refl

-- And it can go on from where it stopped.
goes-on : along honest (2 ∷ []) (at 5 0 1 1 true cut) ≡ ((two ∷ three ∷ []) then no-more-rows (at 5 0 3 3 false cut) [])
goes-on = refl

------------------------------------------------------------------------
-- Wrong pages

-- The page from number 1 says that nothing follows. Its row is right, and the page is refused. The row before it
-- was given out, and the reader still knows where it was, with that grant not used.
liar : Question → Page
liar (asks p t b c fuel 1 1) = lying
liar q                       = honest q

false-middle : from liar 5 0 (1 ∷ 1 ∷ 1 ∷ []) ≡ begun ((one ∷ []) then wrong wrong-more (at 5 0 1 1 true cut) (1 ∷ 1 ∷ []))
false-middle = refl
from-another : along honest (1 ∷ 1 ∷ []) (at 5 0 1 1 true cut) ≡ ((two ∷ []) then ((three ∷ []) then no-more-rows (at 5 0 3 3 false cut) []))
from-another = refl

-- A short page with rows behind it
short-middle : from (λ { (asks p t b c fuel 0 (suc (suc n))) → page (want fuel 0 (suc (suc n))) (one ∷ []) 1 true cut ; q → honest q }) 5 0 (2 ∷ 1 ∷ []) ≡ begun (wrong too-short (at 5 0 0 0 true cut) (2 ∷ 1 ∷ []))
short-middle = refl

-- The page of length 0 at the start has to be right, too.
no-start : from (λ _ → of-search 5 1 0) 5 0 (1 ∷ []) ≡ not-begun other-question
no-start = refl

------------------------------------------------------------------------
-- Another fuel

-- From fuel 5 to fuel 6 the rows stay the same. Only the search has ended.
same-rows : (rows-of (of-search 5 0 3) ≡ rows-of (of-search 6 0 3)) × (given (along honest (2 ∷ 2 ∷ []) (at 5 0 0 0 true cut)) ≡ given (along honest (2 ∷ 2 ∷ []) (at 6 0 0 0 true exhausted)))
same-rows = refl , refl

-- Even so, someone who changes to fuel 6 within a sequence is refused, and with it as a new one all is there.
changes : Question → Page
changes (asks p t b c fuel 0 n) = honest (asks p t b c fuel 0 n)
changes (asks p t b c fuel s n) = honest (asks p t b c (suc fuel) s n)

other-within : from changes 5 0 (1 ∷ 2 ∷ []) ≡ begun ((one ∷ []) then wrong other-question (at 5 0 1 1 true cut) (2 ∷ []))
other-within = refl
other-anew : from honest 6 1 (2 ∷ []) ≡ begun ((two ∷ three ∷ []) then no-more-rows (at 6 1 2 3 false exhausted) [])
other-anew = refl

-- With fuel 3 only the first row is there. So nothing is left, and with fuel 5 there is something again.
more-with-more : (from honest 3 0 (2 ∷ []) ≡ begun ((one ∷ []) then no-more-rows (at 3 0 2 1 false cut) [])) × (from honest 5 1 (2 ∷ []) ≡ begun ((two ∷ three ∷ []) then no-more-rows (at 5 1 2 3 false cut) []))
more-with-more = refl , refl
