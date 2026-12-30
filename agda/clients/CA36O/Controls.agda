{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36O, small cases with all that is expected written by hand. No other module of the step imports this one.
-- The equation is that of CA35O.Controls: x + 2 y = 4, x up to 4 and y up to 2, with three answers under fuel 5.
-- To check a page of one row takes 3 looks: the row, the end of the list, and the look-ahead.
--
-- `slow 4 1` counts to 4 and then grants one row. That takes 15 steps, 5 of them comparisons.
module CA36O.Controls where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA29O.Controls using (of-search)
open import CA31O.Controls using (one ; two ; three ; at)
open import CA32O.Controls using (liar)
open import CA33O.Adaptive using (Answerer ; passed ; refused)
open import CA33O.Controls using (always-honest)
open import CA34O.Budgeted using (budget)
open import CA35O.Metered using (no-more-rows ; no-grant ; no-command ; no-refusal ; unfinished)
open import CA36O.Language
open import CA36O.Stepped

counting : Program
counting = slow 4 1

from : Program → Answerer → (commands rows refusals work steps : Nat) → Begun
from p answer k R F W S = from-zero p answer 0 4 4 2 5 0 (budget k R F) W S

------------------------------------------------------------------------
-- Programs alone

page-0 : Page
page-0 = of-search 5 0 0

-- The last step is the grant. With one less nothing is granted, and that isn't a grant of 0.
to-count : (call counting (budget 9 9 9) 9 (passed page-0) 15 ≡ decided 1 0 5) × ((call counting (budget 9 9 9) 9 (passed page-0) 14 ≡ undecided 5) × (call counting (budget 9 9 9) 9 (passed page-0) 20 ≡ decided 1 5 5))
to-count = refl , (refl , refl)
-- An empty program grants 0. Its only step is the end of its block.
grants-nothing : (call [] (budget 9 9 9) 9 (passed page-0) 1 ≡ decided 0 0 0) × ((call [] (budget 9 9 9) 9 (passed page-0) 0 ≡ undecided 0) × (call (always 0) (budget 9 9 9) 9 (passed page-0) 1 ≡ decided 0 0 0))
grants-nothing = refl , (refl , refl)
-- A loop for ever compares at every other step.
no-end : call for-ever (budget 9 9 9) 9 (passed page-0) 40 ≡ undecided 20
no-end = refl
-- All 9 rows, what can be checked with 6 units, and one row after a refusal
what-can-be-checked : (call checkable (budget 9 9 9) 99 (passed page-0) 9 ≡ decided 9 3 2) × ((call checkable (budget 9 9 9) 6 (passed page-0) 9 ≡ decided 4 3 2)
                    × (call checkable (budget 9 9 9) 99 (refused wrong-more 7 page-0) 9 ≡ decided 1 3 2))
what-can-be-checked = refl , (refl , refl)
-- Half of 7 costs more steps than half of 3.
half : (call halving (budget 9 9 9) 9 (passed page-0) 20 ≡ decided 9 18 1) × ((call halving (budget 9 9 9) 9 (refused wrong-more 7 page-0) 20 ≡ decided 3 3 5) × (call halving (budget 9 9 9) 9 (refused wrong-more 3 page-0) 20 ≡ decided 1 11 3))
half = refl , (refl , refl)

-- One step may double a number. 43 steps make 2 to the 10th, and one step less makes nothing. So the steps don't
-- bound the time: an operation on a large number is one step, too.
doubling : Nat → Program
doubling n = (x ≔ num 1 [ plus ] num 0) ∷ (while var y < num n do′ ((x ≔ var x [ plus ] var x) ∷ (y ≔ var y [ plus ] num 1) ∷ [])) ∷ give (var x) ∷ []
large : (call (doubling 10) (budget 9 9 9) 9 (passed page-0) 43 ≡ decided 1024 0 11) × (call (doubling 10) (budget 9 9 9) 9 (passed page-0) 42 ≡ undecided 11)
large = refl , refl

------------------------------------------------------------------------
-- An expensive policy that grants one row

-- Three rows with three calls. No row is left then, and so the program isn't called again.
three-calls : from counting always-honest 9 9 9 3 45 ≡ begun
  ((one ∷ []) for 1 after took 15 5 then ((two ∷ []) for 1 after took 15 5 then ((three ∷ []) for 1 after took 15 5 then
    stops no-more-rows (at 5 0 3 3 false cut) (budget 6 6 9) 3 (passed (of-search 5 2 1)) nothing 0)))
three-calls = refl
-- One step less. Two rows came, and they stay. Only steps are gone for the third call: the commands, rows,
-- refusals and looks are as they were before it.
one-step-less : from counting always-honest 9 9 9 3 44 ≡ begun
  ((one ∷ []) for 1 after took 15 5 then ((two ∷ []) for 1 after took 15 5 then
    undecided-after took 14 5 at (at 5 0 2 2 true cut) (budget 7 7 9) 3 (passed (of-search 5 1 1))))
one-step-less = refl
-- No step at all: the page of length 0 at the start passes, and nothing comes.
no-step : from counting always-honest 9 9 9 3 0 ≡ begun (undecided-after took 0 0 at (at 5 0 0 0 true cut) (budget 9 9 9) 3 (passed page-0))
no-step = refl

------------------------------------------------------------------------
-- The last call, for which no command is left

-- Two commands. Two calls are enough for the rows, and the third is paid all the same. Then it is known that
-- the commands are what is missing.
third-call : from counting always-honest 2 9 9 3 45 ≡ begun
  ((one ∷ []) for 1 after took 15 5 then ((two ∷ []) for 1 after took 15 5 then
    stops (no-command 1) (at 5 0 2 2 true cut) (budget 0 7 9) 3 (passed (of-search 5 1 1)) (just (took 15 5)) 0))
third-call = refl
-- With steps for two calls the same rows come, and it isn't known.
two-calls : from counting always-honest 2 9 9 3 30 ≡ begun
  ((one ∷ []) for 1 after took 15 5 then ((two ∷ []) for 1 after took 15 5 then
    undecided-after took 0 0 at (at 5 0 2 2 true cut) (budget 0 7 9) 3 (passed (of-search 5 1 1))))
two-calls = refl
-- Without any command there is still one call.
no-command-at-all : from counting always-honest 0 9 9 3 15 ≡ begun (stops (no-command 1) (at 5 0 0 0 true cut) (budget 0 9 9) 3 (passed page-0) (just (took 15 5)) 0)
no-command-at-all = refl

------------------------------------------------------------------------
-- Looks and steps are apart

-- Grant + 2 looks are `three-calls`. With grant + 1 the first page isn't finished: a command, two looks and the
-- steps of its call are gone.
grant-and-one : from counting always-honest 9 9 9 2 45 ≡ begun (stops (unfinished 1 2) (at 5 0 0 0 true cut) (budget 8 9 9) 0 (passed page-0) (just (took 15 5)) 30)
grant-and-one = refl

-- The first page is right. After it the flag for further rows is wrong, each time, and that is the last thing
-- looked at. Each such page takes its 3 looks, a refusal and a command, and 15 steps. The right page took 15 steps,
-- too, and got its looks back.
late-flag : from counting (λ _ → liar) 9 9 2 6 60 ≡ begun
  ((one ∷ []) for 1 after took 15 5 then (wrong-more to 1 looks 3 after took 15 5 again (wrong-more to 1 looks 3 after took 15 5 again
    stops (no-refusal 1) (at 5 0 1 1 true cut) (budget 6 8 0) 0 (refused wrong-more 1 (of-search 5 0 1)) (just (took 15 5)) 0)))
late-flag = refl
-- With one step less it isn't known that the refusals are all used.
late-flag-less : from counting (λ _ → liar) 9 9 2 6 59 ≡ begun
  ((one ∷ []) for 1 after took 15 5 then (wrong-more to 1 looks 3 after took 15 5 again (wrong-more to 1 looks 3 after took 15 5 again
    undecided-after took 14 5 at (at 5 0 1 1 true cut) (budget 6 8 0) 0 (refused wrong-more 1 (of-search 5 0 1)))))
late-flag-less = refl

-- CA35O's case `by-two`, with its policy as a program: 4 looks are enough for three rows.
by-two : from checkable always-honest 9 8 1 4 12 ≡ begun
  ((one ∷ two ∷ []) for 2 after took 6 2 then ((three ∷ []) for 2 after took 6 2 then stops no-more-rows (at 5 0 4 3 false cut) (budget 7 4 1) 4 (passed (of-search 5 2 2)) nothing 0))
by-two = refl

-- A policy that grants 0 has decided. One that never ends hasn't.
stops-itself : (from (always 0) always-honest 9 9 9 3 9 ≡ begun (stops no-grant (at 5 0 0 0 true cut) (budget 9 9 9) 3 (passed page-0) (just (took 1 0)) 8))
             × (from for-ever always-honest 9 9 9 3 9 ≡ begun (undecided-after took 9 5 at (at 5 0 0 0 true cut) (budget 9 9 9) 3 (passed page-0)))
stops-itself = refl , refl
