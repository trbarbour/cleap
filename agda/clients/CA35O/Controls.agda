{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35O, small cases, with CA31O.Controls' equation: x + 2 y = 4, x up to 4 and y up to 2. Three answers
-- from fuel 5 on, and the search ends at 6. All that is expected is written by hand.
--
-- One row with a further row behind it costs 3: the row, the end of the list, and the look-ahead.
module CA35O.Controls where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import CA29O.Page
open import CA29O.Controls using (want ; of-search)
open import CA31O.Sequence using (Row)
open import CA31O.Controls using (one ; two ; three ; at)
open import CA32O.Controls using (liar)
open import CA33O.Adaptive as Adaptive using (Answerer ; passed ; refused ; insisting)
open import CA33O.Controls using (always-honest ; once)
open import CA34O.Budgeted as Budgeted using (Budget ; budget)
open import CA35O.Meter
open import CA35O.Metered

from : Policy → Answerer → (fuel start : Nat) → Budget → (work : Nat) → Begun
from policy answer fuel start b w = from-zero policy answer 0 4 4 2 fuel start b w

one-row all-rows : Policy
one-row  = blind (Budgeted.blind (insisting 0))
all-rows = blind Budgeted.all-at-once

------------------------------------------------------------------------
-- One page

-- With each unit one look more. A right page of one row passes with the third.
unit-by-unit : (metered 0 (want 5 0 1) (of-search 5 0 1) ≡ ran-out) × ((metered 1 (want 5 0 1) (of-search 5 0 1) ≡ ran-out)
             × ((metered 2 (want 5 0 1) (of-search 5 0 1) ≡ ran-out) × (metered 3 (want 5 0 1) (of-search 5 0 1) ≡ finished nothing 0)))
unit-by-unit = refl , (refl , (refl , refl))

-- Too long: one row was asked for. Two looks show it, however many follow and whatever they are. A
-- list that is too long and wrong is too long, as in `verdict`.
overlong : (w : Row) (vs : List Row) → metered 9 (want 5 0 1) (page (want 5 0 1) (one ∷ w ∷ vs) 1 true cut) ≡ finished (just too-long) 7
overlong w vs = refl
overlong-and-wrong : (w : Row) (vs : List Row) → metered 9 (want 5 0 1) (page (want 5 0 1) (two ∷ w ∷ vs) 1 true cut) ≡ finished (just too-long) 7
overlong-and-wrong w vs = refl
-- With one unit it isn't known.
overlong-unseen : (vs : List Row) → metered 1 (want 5 0 1) (page (want 5 0 1) (one ∷ vs) 1 true cut) ≡ ran-out
overlong-unseen vs = refl

-- No look-ahead after a wrong row or a wrong status, and no look at all after another question
wrong-early : (metered 9 (want 5 0 2) (page (want 5 0 2) (two ∷ one ∷ []) 2 true cut) ≡ finished (just wrong-row) 6)
            × ((metered 9 (want 5 0 2) (page (want 5 0 2) (one ∷ two ∷ []) 2 true exhausted) ≡ finished (just wrong-status) 6)
            × ((metered 9 (want 5 0 2) (page (want 5 0 2) (one ∷ two ∷ []) 2 false cut) ≡ finished (just wrong-more) 5)
            × ((vs : List Row) → metered 0 (want 5 0 2) (page (want 5 0 1) vs 2 true cut) ≡ finished (just other-question) 0)))
wrong-early = refl , (refl , (refl , λ vs → refl))

------------------------------------------------------------------------
-- No work

-- Not even the page of length 0 at the start is known then. It takes two.
no-work-at-all : (from one-row always-honest 5 0 (budget 9 9 9) 0 ≡ not-checked) × (from one-row always-honest 5 0 (budget 9 9 9) 1 ≡ not-checked)
no-work-at-all = refl , refl
-- With two the first row can't be checked. A command is gone, and the rows and refusals are all there.
two-units : from one-row always-honest 5 0 (budget 9 9 9) 2 ≡ begun (stops (unfinished 1 2) (at 5 0 0 0 true cut) (budget 8 9 9) 0 (passed (of-search 5 0 0)))
two-units = refl
-- With three all rows come, one after the other, and the three are still there.
three-units : from one-row always-honest 5 0 (budget 9 9 9) 3 ≡ begun
  ((one ∷ []) for 1 then ((two ∷ []) for 1 then ((three ∷ []) for 1 then stops no-more-rows (at 5 0 3 3 false cut) (budget 6 6 9) 3 (passed (of-search 5 2 1)))))
three-units = refl

------------------------------------------------------------------------
-- A right last page that is shorter than its grant

short-last : from all-rows always-honest 5 0 (budget 9 8 1) 5 ≡ begun ((one ∷ two ∷ three ∷ []) for 8 then stops no-more-rows (at 5 0 8 3 false cut) (budget 8 0 1) 5 (passed (of-search 5 0 8)))
short-last = refl
-- One unit less: the look-ahead isn't paid. The three rows are not given out, though they are right.
short-last-unfinished : from all-rows always-honest 5 0 (budget 9 8 1) 4 ≡ begun (stops (unfinished 8 4) (at 5 0 0 0 true cut) (budget 8 8 1) 0 (passed (of-search 5 0 0)))
short-last-unfinished = refl
-- The same four units are enough for a policy that asks for what can be checked.
by-two : from (affordable all-rows) always-honest 5 0 (budget 9 8 1) 4 ≡ begun
  ((one ∷ two ∷ []) for 2 then ((three ∷ []) for 2 then stops no-more-rows (at 5 0 4 3 false cut) (budget 7 4 1) 4 (passed (of-search 5 2 2))))
by-two = refl

------------------------------------------------------------------------
-- One wrong final flag after the other

-- `liar` denies the rows behind the first one. Each such page costs 3, and nine units are gone after three.
again-and-again : from one-row (λ _ → liar) 5 0 (budget 9 9 9) 9 ≡ begun
  ((one ∷ []) for 1 then (wrong-more to 1 looks 3 again (wrong-more to 1 looks 3 again (wrong-more to 1 looks 3 again
    stops (no-work 1) (at 5 0 1 1 true cut) (budget 5 8 6) 0 (refused wrong-more 1 (of-search 5 0 1))))))
again-and-again = refl
-- With eight the third isn't finished, and is no refusal. The first row stays.
in-the-middle : from one-row (λ _ → liar) 5 0 (budget 9 9 9) 8 ≡ begun
  ((one ∷ []) for 1 then (wrong-more to 1 looks 3 again (wrong-more to 1 looks 3 again
    stops (unfinished 1 2) (at 5 0 1 1 true cut) (budget 5 8 7) 0 (refused wrong-more 1 (of-search 5 0 1)))))
in-the-middle = refl
-- What CA34O's reader would do from there: the same as in one go. It asks for the third page again.
from-there : resumed (Budgeted.blind (insisting 0)) (λ _ → liar) (stops (unfinished 1 2) (at 5 0 1 1 true cut) (budget 0 8 7) 0 (refused wrong-more 1 (of-search 5 0 1)))
           ≡ (wrong-more Budgeted.to 1 again Budgeted.no-command (at 5 0 1 1 true cut) (budget 0 8 6) 1 (refused wrong-more 1 (of-search 5 0 1)))
from-there = refl
-- A lie that is told once costs 3 of 6 units, and the other 3 are enough for all that is right. With 5 the
-- 2 that are left aren't.
told-once : from one-row once 5 0 (budget 4 3 2) 6 ≡ begun
  ((one ∷ []) for 1 then (wrong-more to 1 looks 3 again ((two ∷ []) for 1 then ((three ∷ []) for 1 then stops no-more-rows (at 5 0 3 3 false cut) (budget 0 0 1) 3 (passed (of-search 5 2 1))))))
told-once = refl
told-once-too-few : from one-row once 5 0 (budget 4 3 2) 5 ≡ begun
  ((one ∷ []) for 1 then (wrong-more to 1 looks 3 again stops (unfinished 1 2) (at 5 0 1 1 true cut) (budget 1 2 1) 0 (refused wrong-more 1 (of-search 5 0 1))))
told-once-too-few = refl

------------------------------------------------------------------------
-- How much is enough

-- Refusals x (rows + 2) is enough. Here, for two refusals and one row, that is 6, and with 5 it is work
-- that ends it.
six-or-five : (from one-row (λ _ → liar) 5 1 (budget 9 1 2) 6 ≡ begun (wrong-more to 1 looks 3 again (wrong-more to 1 looks 3 again
                 stops (no-refusal 1) (at 5 1 0 1 true cut) (budget 7 1 0) 0 (refused wrong-more 1 (of-search 5 1 0)))))
            × (from one-row (λ _ → liar) 5 1 (budget 9 1 2) 5 ≡ begun (wrong-more to 1 looks 3 again
                 stops (unfinished 1 2) (at 5 1 0 1 true cut) (budget 7 1 1) 0 (refused wrong-more 1 (of-search 5 1 0))))
six-or-five = refl , refl
