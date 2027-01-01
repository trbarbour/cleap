{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37O, small cases with all that is expected written by hand. No other module of the step imports this one.
-- The equation is that of CA36O.Controls: x + 2 y = 4 with three answers, and a page of one row takes 3 looks.
module CA37O.Controls where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA31O.Controls using (one ; two ; three ; at)
open import CA32O.Controls using (liar)
open import CA29O.Page
open import CA29O.Controls using (of-search)
open import CA33O.Adaptive using (Answerer ; passed ; refused)
open import CA33O.Controls using (always-honest)
open import CA34O.Budgeted using (budget)
open import CA35O.Metered using (no-more-rows ; no-grant ; no-command)
open import CA36O.Controls using (counting ; page-0)
open import CA36O.Language hiding (Called ; decided ; undecided ; call)
open import CA37O.Bounded
open import CA37O.Costs using (listed)
open import CA37O.Reader

-- With 9 commands, rows, refusals and looks
one-call : (M : Nat) → Program → (steps : Nat) → Called
one-call M p S = call M p (budget 9 9 9) 9 (passed page-0) S

from : (M : Nat) → Program → Answerer → (commands rows refusals work steps : Nat) → Begun
from M p answer k R F W S = from-zero M p answer 0 4 4 2 5 0 (budget k R F) W S

------------------------------------------------------------------------
-- A small input that grows

-- Four times the rows that are left. The input is 9, and 36 is made of it in two steps.
four-times : Program
four-times = (x ≔ inp the-rows [ plus ] inp the-rows) ∷ (x ≔ var x [ plus ] var x) ∷ give (var x) ∷ []

grows : (one-call 36 four-times 3 ≡ decided 36 0 (worked 4 4)) × ((one-call 35 four-times 3 ≡ too-large 1 (worked 4 3)) × (one-call 17 four-times 3 ≡ too-large 2 (worked 3 1)))
grows = refl , (refl , refl)
-- More steps don't help, and with too few it isn't known. The first refusal takes two steps.
steps-besides : (one-call 35 four-times 99 ≡ too-large 97 (worked 4 3)) × ((one-call 35 four-times 2 ≡ too-large 0 (worked 4 3))
              × ((one-call 35 four-times 1 ≡ undecided (worked 3 2)) × (one-call 36 four-times 2 ≡ undecided (worked 4 4))))
steps-besides = refl , (refl , (refl , refl))
-- What was done when 9 + 9 was refused, the last one first. Nothing is above 10, and there is no addition.
refused-sum : listed 10 four-times (budget 9 9 9) 9 (passed page-0) 3 ≡ too-large 2 (compare 1 9 ∷ subtract 10 9 ∷ compare 10 9 ∷ compare 10 9 ∷ [])
refused-sum = refl

-- One doubling in each step. After s steps 2 to the s - 1, so `never` can't ask for much less than it does.
two-to-the-fifth : Program
two-to-the-fifth = (x ≔ num 1 [ plus ] num 0) ∷ (x ≔ var x [ plus ] var x) ∷ (x ≔ var x [ plus ] var x) ∷ (x ≔ var x [ plus ] var x) ∷ (x ≔ var x [ plus ] var x) ∷ (x ≔ var x [ plus ] var x) ∷ give (var x) ∷ []
each-step : (one-call 32 two-to-the-fifth 7 ≡ decided 32 0 (worked 8 12)) × (one-call 31 two-to-the-fifth 7 ≡ too-large 1 (worked 8 11))
each-step = refl , refl

------------------------------------------------------------------------
-- A large input, and a large numeral

all-the-work : Program
all-the-work = give (inp the-work) ∷ []

-- The input is 1000. Only a program that reads it is refused.
large-input : (call 999 all-the-work (budget 9 9 9) 1000 (passed page-0) 1 ≡ too-large 0 (worked 1 0)) × ((call 1000 all-the-work (budget 9 9 9) 1000 (passed page-0) 1 ≡ decided 1000 0 (worked 1 0))
            × (call 3 (always 3) (budget 9 9 9) 1000 (passed page-0) 1 ≡ decided 3 0 (worked 1 0)))
large-input = refl , (refl , refl)
-- The same for a numeral behind the grant
large-numeral : (one-call 2 (always 3) 1 ≡ too-large 0 (worked 1 0)) × (one-call 2 (give (num 1) ∷ give (num 3) ∷ []) 1 ≡ decided 1 0 (worked 1 0))
large-numeral = refl , refl

------------------------------------------------------------------------
-- Too large, undecided, and a grant of 0

three-ends : (one-call 0 (always 0) 1 ≡ decided 0 0 (worked 1 0)) × ((one-call 1 for-ever 9 ≡ undecided (worked 15 0)) × (one-call 0 for-ever 9 ≡ too-large 8 (worked 2 0)))
three-ends = refl , (refl , refl)
-- The program of CA36O.Controls counts to 4. It takes the same 15 steps.
counts : (one-call 4 counting 15 ≡ decided 1 0 (worked 22 10)) × ((one-call 4 counting 14 ≡ undecided (worked 21 10)) × (one-call 3 counting 15 ≡ too-large 13 (worked 4 2)))
counts = refl , (refl , refl)

------------------------------------------------------------------------
-- The reader

-- Eight times the rows that were given, for nothing, and then one row. 5 steps for each call.
eight-times : Program
eight-times = (x ≔ num 9 [ minus ] inp the-rows) ∷ (x ≔ var x [ plus ] var x) ∷ (x ≔ var x [ plus ] var x) ∷ (x ≔ var x [ plus ] var x) ∷ give (num 1) ∷ []

-- The third call makes 16.
all-three : from 16 eight-times always-honest 9 9 9 3 15 ≡ begun
  ((one ∷ []) for 1 after took 5 (worked 6 7) then ((two ∷ []) for 1 after took 5 (worked 6 7) then ((three ∷ []) for 1 after took 5 (worked 6 7) then
    stops no-more-rows (at 5 0 3 3 false cut) (budget 6 6 9) 3 (passed (of-search 5 2 1)) nothing 0)))
all-three = refl
-- With 15 it is refused, at its fourth step. The two rows stay, and nothing but steps is gone for this call.
one-less : from 15 eight-times always-honest 9 9 9 3 15 ≡ begun
  ((one ∷ []) for 1 after took 5 (worked 6 7) then ((two ∷ []) for 1 after took 5 (worked 6 7) then
    too-large-after took 4 (worked 5 6) at (at 5 0 2 2 true cut) (budget 7 7 9) 3 (passed (of-search 5 1 1)) 1))
one-less = refl
-- One step less than all three calls need, and enough for the refusal: that comes first, and nothing is left.
one-step-less : (from 16 eight-times always-honest 9 9 9 3 14 ≡ begun
  ((one ∷ []) for 1 after took 5 (worked 6 7) then ((two ∷ []) for 1 after took 5 (worked 6 7) then
    undecided-after took 4 (worked 5 7) at (at 5 0 2 2 true cut) (budget 7 7 9) 3 (passed (of-search 5 1 1)))))
  × (from 15 eight-times always-honest 9 9 9 3 14 ≡ begun
  ((one ∷ []) for 1 after took 5 (worked 6 7) then ((two ∷ []) for 1 after took 5 (worked 6 7) then
    too-large-after took 4 (worked 5 6) at (at 5 0 2 2 true cut) (budget 7 7 9) 3 (passed (of-search 5 1 1)) 0)))
one-step-less = refl , refl

-- Two commands. The last call can't lead to a page, and it can be refused all the same.
last-call : (from 16 eight-times always-honest 2 9 9 3 15 ≡ begun
  ((one ∷ []) for 1 after took 5 (worked 6 7) then ((two ∷ []) for 1 after took 5 (worked 6 7) then
    stops (no-command 1) (at 5 0 2 2 true cut) (budget 0 7 9) 3 (passed (of-search 5 1 1)) (just (took 5 (worked 6 7))) 0)))
  × (from 15 eight-times always-honest 2 9 9 3 15 ≡ begun
  ((one ∷ []) for 1 after took 5 (worked 6 7) then ((two ∷ []) for 1 after took 5 (worked 6 7) then
    too-large-after took 4 (worked 5 6) at (at 5 0 2 2 true cut) (budget 0 7 9) 3 (passed (of-search 5 1 1)) 1)))
last-call = refl , refl

-- Eight times what was refused. The first page is right, and the second has a wrong flag. In the third call the
-- number is 8. With 7 as the largest one the refusal, its command and its 3 looks stay paid.
after-refusal : Program
after-refusal = (x ≔ inp the-refused [ plus ] inp the-refused) ∷ (x ≔ var x [ plus ] var x) ∷ (x ≔ var x [ plus ] var x) ∷ give (num 1) ∷ []

refusal : (from 8 after-refusal (λ _ → liar) 2 9 9 9 12 ≡ begun
  ((one ∷ []) for 1 after took 4 (worked 6 6) then (wrong-more to 1 looks 3 after took 4 (worked 6 6) again
    stops (no-command 1) (at 5 0 1 1 true cut) (budget 0 8 8) 6 (refused wrong-more 1 (of-search 5 0 1)) (just (took 4 (worked 6 6))) 0)))
  × (from 7 after-refusal (λ _ → liar) 2 9 9 9 12 ≡ begun
  ((one ∷ []) for 1 after took 4 (worked 6 6) then (wrong-more to 1 looks 3 after took 4 (worked 6 6) again
    too-large-after took 3 (worked 5 5) at (at 5 0 1 1 true cut) (budget 0 8 8) 6 (refused wrong-more 1 (of-search 5 0 1)) 1)))
refusal = refl , refl

-- A program that grants 0 has decided, also with 0 as the largest number.
stops-itself : from 0 (always 0) always-honest 9 9 9 3 9 ≡ begun (stops no-grant (at 5 0 0 0 true cut) (budget 9 9 9) 3 (passed page-0) (just (took 1 (worked 1 0))) 8)
stops-itself = refl
