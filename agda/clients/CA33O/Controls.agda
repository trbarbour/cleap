{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33O, small cases, with CA31O.Controls' equation: x + 2 y = 4, x up to 4 and y up to 2. The
-- answers are (4 , 0) from fuel 3 on, and (2 , 1) and (0 , 2) from 5 on. The search ends at 6. All that is
-- expected is written by hand.
module CA33O.Controls where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import CA29O.Page
open import CA29O.Controls using (of-search)
open import CA31O.Controls using (one ; two ; three ; at ; honest)
open import CA32O.Controls using (liar)
open import CA33O.Adaptive

from : Policy → Answerer → (fuel start commands : Nat) → Begun
from policy answer fuel start k = from-zero policy answer 0 4 4 2 fuel start k

always-honest : Answerer
always-honest _ = honest

------------------------------------------------------------------------
-- A grant that depends on the last page

-- One row, and then two
twice-as-many : from doubling always-honest 5 0 9 ≡ begun ((one ∷ []) for 1 then ((two ∷ three ∷ []) for 2 then no-more-rows (at 5 0 3 3 false cut) 7))
twice-as-many = refl

-- With one command there is a second page to come, and with none all is as at the start.
too-few : (from doubling always-honest 5 0 1 ≡ begun ((one ∷ []) for 1 then no-command (at 5 0 1 1 true cut) 2 (passed (of-search 5 0 1))))
        × (from doubling always-honest 5 0 0 ≡ begun (no-command (at 5 0 0 0 true cut) 1 (passed (of-search 5 0 0))))
too-few = refl , refl

-- A policy that has enough after one row. It could have looked at that row, too.
one-will-do : Policy
one-will-do (passed (page _ [] _ _ _)) = 1
one-will-do _                          = 0

zero-stops : from one-will-do always-honest 5 0 9 ≡ begun ((one ∷ []) for 1 then no-grant (at 5 0 1 1 true cut) 8 (passed (of-search 5 0 1)))
zero-stops = refl

------------------------------------------------------------------------
-- Short pages

-- Someone who never gives more than one row, and says rightly that there are more
one-at-most : Answerer
one-at-most _ q@(asks _ _ _ _ _ _ zero)              = honest q
one-at-most _ (asks p t b c fuel start most@(suc _)) = by (honest (asks p t b c fuel start 1))
  where
  by : Page → Page
  by (page _ vs next more end) = page (asks p t b c fuel start most) vs next more end

-- Four rows are too many for that, and so are two. From then on one is asked for.
finds-out : from (halving 4) one-at-most 5 0 9 ≡ begun
  (too-short to 4 again (too-short to 2 again ((one ∷ []) for 1 then ((two ∷ []) for 1 then ((three ∷ []) for 1 then no-more-rows (at 5 0 3 3 false cut) 4)))))
finds-out = refl

-- The last page may be short. It passes, nothing is left, and the policy isn't asked again.
short-last : from (halving 2) always-honest 5 0 9 ≡ begun ((one ∷ two ∷ []) for 2 then ((three ∷ []) for 2 then no-more-rows (at 5 0 4 3 false cut) 7))
short-last = refl

------------------------------------------------------------------------
-- An altered flag, and policies that ask again

-- `liar` says of the page with the second row that nothing follows. Whoever insists is refused until no
-- command is left. The first row stays.
for-ever : from (insisting 0) (λ _ → liar) 5 0 4 ≡ begun
  ((one ∷ []) for 1 then (wrong-more to 1 again (wrong-more to 1 again (wrong-more to 1 again
    no-command (at 5 0 1 1 true cut) 1 (refused wrong-more 1 (of-search 5 0 1))))))
for-ever = refl

-- If the lie is told only once, the rest comes.
once : Answerer
once 2 = liar
once _ = honest
told-once : from (insisting 0) once 5 0 4 ≡ begun ((one ∷ []) for 1 then (wrong-more to 1 again ((two ∷ []) for 1 then ((three ∷ []) for 1 then no-more-rows (at 5 0 3 3 false cut) 0))))
told-once = refl

-- Or if another question is asked: `liar` only lies about pages of one row.
other-grant : Policy
other-grant (passed _)      = 1
other-grant (refused _ n _) = suc n
asks-for-two : from other-grant (λ _ → liar) 5 0 9 ≡ begun ((one ∷ []) for 1 then (wrong-more to 1 again ((two ∷ three ∷ []) for 2 then no-more-rows (at 5 0 3 3 false cut) 6)))
asks-for-two = refl

-- And `doubling` stops there.
gives-up : from doubling (λ { _ (asks p t b c fuel 1 n) → liar (asks p t b c fuel 1 1) ; _ q → honest q }) 5 0 9
         ≡ begun ((one ∷ []) for 1 then (other-question to 2 again no-grant (at 5 0 1 1 true cut) 7 (refused other-question 2 (of-search 5 0 1))))
gives-up = refl

-- The first page has to be right.
no-start : from doubling (λ _ _ → of-search 5 1 0) 5 0 9 ≡ not-begun other-question
no-start = refl

------------------------------------------------------------------------
-- No row is left, and the search has ended

where-it-is : Begun → Maybe Standing
where-it-is (begun x)     = just (standing (reached x))
where-it-is (not-begun _) = nothing

-- With fuel 5 all three rows are there, but the search was cut. With 6 it has ended. And it can have ended
-- when rows are left.
two-things : (where-it-is (from doubling always-honest 5 0 9) ≡ just none-yet)
           × ((where-it-is (from doubling always-honest 6 0 9) ≡ just none-ever) × (where-it-is (from one-will-do always-honest 6 0 9) ≡ just (rows-left exhausted)))
two-things = refl , (refl , refl)

-- `none-yet` doesn't mean that there is no other row: with fuel 3 there is one, and with 5 there are three.
more-later : (from doubling always-honest 3 0 9 ≡ begun ((one ∷ []) for 1 then no-more-rows (at 3 0 1 1 false cut) 8))
           × (from doubling always-honest 5 1 9 ≡ begun ((two ∷ []) for 1 then ((three ∷ []) for 2 then no-more-rows (at 5 1 3 3 false cut) 7)))
more-later = refl , refl
