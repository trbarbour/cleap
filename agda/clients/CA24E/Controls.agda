{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24E, closed cases with numbers written by hand, and a start that needs more tests.
module CA24E.Controls where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_-_; _*_; smaller; quotient)
open import CA23M.Direct
open import CA24E.Counted

work : Counted → Nat × Nat
work r = tests r , steps r

-- Three tests, on the example of the review: the start is 40 and the first paid number 38.
-- The 39 payments take 39 steps, since the last one has no twos.
tight : (work (paymentsᶜ 121 120 60 100) ≡ (3 , 39)) × ((most 120 120 60 100 ≡ 40) × (size (payments 121 120 60 100) ≡ 39))
tight = refl , refl , refl

-- The smallest request with three tests that returns a payment, and the smallest of all
small-tight : (paymentsᶜ 5 4 2 4 ≡ counted 3 1 ((4 , 0) ∷ [])) × (paymentsᶜ 5 0 2 0 ≡ counted 3 1 [])
small-tight = refl , refl

-- One test is enough from the price on.
at-the-price : paymentsᶜ 5 4 2 6 ≡ counted 1 3 ((0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ [])
at-the-price = refl

-- A target of 0 asks nothing.
nothing-owed : paymentsᶜ 0 4 2 6 ≡ counted 0 0 []
nothing-owed = refl

-- A difference that is cut off at 0: the start has no twos, and the one test refuses it.
cut-off : ((4 + 0) - (4 + 2) ≡ 0) × (paymentsᶜ 5 4 2 0 ≡ counted 1 0 [])
cut-off = refl , refl

-- The fuel pays and there are too many ones: a test and a step, and no payment.
too-many-ones : paymentsᶜ 10 4 2 6 ≡ counted 1 1 []
too-many-ones = refl

-- Two tests, with one two at the start
one-two : paymentsᶜ 3 2 1 2 ≡ counted 2 1 ((2 , 0) ∷ [])
one-two = refl

------------------------------------------------------------------------
-- Two tests aren't a bound.

two-wrong : ((t b c m : Nat) → tests (paymentsᶜ t b c m) ≤ 2) → ⊥
two-wrong h = h 5 4 2 4

-- The start without its third part, the difference. The list is the same, and the tests grow
-- with the number of twos. So the bound rests on that part, and no test of the list alone
-- could have shown this.
from-the-top : (t b c m : Nat) → Counted
from-the-top zero    b c m = counted 0 0 []
from-the-top (suc r) b c m = from-paidᶜ b c m (smaller c (quotient r 1)) (r - smaller c (quotient r 1) * 2)

same-list : list (from-the-top 121 120 60 100) ≡ payments 121 120 60 100
same-list = refl

top-tests : (tests (from-the-top 121 120 60 100) ≡ 23) × (tests (from-the-top 121 120 60 60) ≡ 61)
top-tests = refl , refl

top-wrong : ((t b c m : Nat) → tests (from-the-top t b c m) ≤ 3) → ⊥
top-wrong h = h 121 120 60 100
