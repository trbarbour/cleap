{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14D, the model: x and y coins of ONE worth that make t, with x ≤ b and y ≤ c. The
-- reference draws x, then y, and tests the sum. The price of a payment is stated beside it.
module CA14D.Model where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (Outcome; _≤_; ≤-refl)
open import CA10F.Closed using (walk)
open import CA12D.Numbers
open import CA12D.Replay using (select; positive)

Payment : Set
Payment = Nat × Nat

------------------------------------------------------------------------
-- The reference: CA12D's two draws, with the test for this equation

test : (t x y : Nat) → Outcome Payment
test t x y = select (x + y == t) (x , y)

second : (t c x fuel : Nat) → Outcome Payment
second t c x fuel = walk fuel c λ y _ → test t x y

reference : (t b c fuel : Nat) → Outcome Payment
reference t b c fuel = walk fuel b λ x left → second t c x left

------------------------------------------------------------------------
-- The payment with y coins of the second kind, when it is one, and its price with t added

Feasible : (t b c y : Nat) → Set
Feasible t b c y = (y ≤ c) × (y ≤ t) × (t ≤ b + y)

price : (t b c y : Nat) → Nat
price t b c y = (b + c) + (positive (t - y) + positive y)

-- y alone decides the price through two tests for 0. Strictly between the ends it is constant.
interior : (t b c y : Nat) → suc y ≤ t → 1 ≤ y → price t b c y ≡ (b + c) + 2
interior t b c (suc y) p _ = cong (λ s → (b + c) + (s + 1)) (left t (suc y) p)
  where
  left : (t y : Nat) → suc y ≤ t → positive (t - y) ≡ 1
  left (suc t) zero    p = refl
  left (suc t) (suc y) p = left t y p

-- Each end is one unit cheaper, and they are the same payment, two units cheaper, if t is 0.
first-end : (t b c : Nat) → price (suc t) b c 0 ≡ (b + c) + 1
first-end t b c = refl

last-end : (t b c : Nat) → price (suc t) b c (suc t) ≡ (b + c) + 1
last-end t b c = cong (λ n → (b + c) + (positive n + 1)) (none-left t t (≤-refl t))

only-end : (b c : Nat) → price 0 b c 0 ≡ b + c
only-end b c = +-zero (b + c)
