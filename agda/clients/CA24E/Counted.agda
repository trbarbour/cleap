{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24E, CA23M's direct list with its work counted. The equations are those of
-- CA23M.Direct, with two numbers beside each list: how often the search for the start asks
-- whether the fuel pays, and how often the list asks whether there are enough ones. The
-- unit is one such question, whatever the size of its numbers.
module CA24E.Counted where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import CA13D.Arithmetic using (_-_; _*_; _≤ᵇ_; +-suc)
open import CA23M.Direct

record Counted : Set where
  constructor counted
  field
    tests : Nat              -- of `paid-for`
    steps : Nat              -- of `going`
    list  : List (Nat × Nat)

open Counted public

-- One step more, with a payment in front; one test more
with-payment : Nat × Nat → Counted → Counted
with-payment v (counted n k vs) = counted n (suc k) (v ∷ vs)

one-test : Counted → Counted
one-test (counted n k vs) = counted (suc n) k vs

goingᶜ : (b y x : Nat) → Counted
goesᶜ  : (b : Nat) → Bool → (y x : Nat) → Counted
goingᶜ b y x = goesᶜ b (x ≤ᵇ b) y x
goesᶜ b false y       x = counted 0 1 []
goesᶜ b true  zero    x = counted 0 1 ((x , 0) ∷ [])
goesᶜ b true  (suc y) x = with-payment (x , suc y) (goingᶜ b y (suc (suc x)))

from-paidᶜ : (b c m y x : Nat) → Counted
triesᶜ     : (b c m : Nat) → Bool → (y x : Nat) → Counted
from-paidᶜ b c m y x = one-test (triesᶜ b c m (paid-for b c m y x) y x)
triesᶜ b c m true  y       x = goingᶜ b y x
triesᶜ b c m false zero    x = counted 0 0 []
triesᶜ b c m false (suc y) x = from-paidᶜ b c m y (suc (suc x))

paymentsᶜ : (t b c m : Nat) → Counted
paymentsᶜ zero    b c m = counted 0 0 []
paymentsᶜ (suc r) b c m = by (most r b c m)
  where
  by : Nat → Counted
  by y = from-paidᶜ b c m y (r - y * 2)

------------------------------------------------------------------------
-- Without the numbers it is CA23M's list.

private
  payment-list : (v : Nat × Nat) (r : Counted) → list (with-payment v r) ≡ v ∷ list r
  payment-list v (counted _ _ _) = refl

  payment-steps : (v : Nat × Nat) (r : Counted) → steps (with-payment v r) ≡ suc (steps r)
  payment-steps v (counted _ _ _) = refl

  payment-tests : (v : Nat × Nat) (r : Counted) → tests (with-payment v r) ≡ tests r
  payment-tests v (counted _ _ _) = refl

  test-list : (r : Counted) → list (one-test r) ≡ list r
  test-list (counted _ _ _) = refl

  test-steps : (r : Counted) → steps (one-test r) ≡ steps r
  test-steps (counted _ _ _) = refl

test-tests : (r : Counted) → tests (one-test r) ≡ suc (tests r)
test-tests (counted _ _ _) = refl

going-erased : (b y x : Nat) → list (goingᶜ b y x) ≡ going b y x
going-erased b y x = by (x ≤ᵇ b) y x
  where
  by : (d : Bool) (y x : Nat) → list (goesᶜ b d y x) ≡ goes b d y x
  by false y       x = refl
  by true  zero    x = refl
  by true  (suc y) x = trans (payment-list (x , suc y) (goingᶜ b y (suc (suc x)))) (cong ((x , suc y) ∷_) (by (suc (suc x) ≤ᵇ b) y (suc (suc x))))

from-paid-erased : (b c m y x : Nat) → list (from-paidᶜ b c m y x) ≡ from-paid b c m y x
from-paid-erased b c m y x = trans (test-list (triesᶜ b c m (paid-for b c m y x) y x)) (by (paid-for b c m y x) y x)
  where
  by : (d : Bool) (y x : Nat) → list (triesᶜ b c m d y x) ≡ tries b c m d y x
  by true  y       x = going-erased b y x
  by false zero    x = refl
  by false (suc y) x = trans (test-list (triesᶜ b c m (paid-for b c m y (suc (suc x))) y (suc (suc x)))) (by (paid-for b c m y (suc (suc x))) y (suc (suc x)))

erased : (t b c m : Nat) → list (paymentsᶜ t b c m) ≡ payments t b c m
erased zero    b c m = refl
erased (suc r) b c m = from-paid-erased b c m (most r b c m) (r - most r b c m * 2)

------------------------------------------------------------------------
-- The list itself asks for no test, and for one step for each payment and at most one more.

going-tests : (b y x : Nat) → tests (goingᶜ b y x) ≡ 0
going-tests b y x = by (x ≤ᵇ b) y x
  where
  by : (d : Bool) (y x : Nat) → tests (goesᶜ b d y x) ≡ 0
  by false y       x = refl
  by true  zero    x = refl
  by true  (suc y) x = trans (payment-tests (x , suc y) (goingᶜ b y (suc (suc x)))) (by (suc (suc x) ≤ᵇ b) y (suc (suc x)))

size : {A : Set} → List A → Nat
size []       = 0
size (v ∷ vs) = suc (size vs)

-- Either the last step returned a payment without twos, or it found too many ones.
Steps : Counted → Set
Steps r = (steps r ≡ size (list r)) ⊎ (steps r ≡ suc (size (list r)))

private
  going-steps : (b y x : Nat) → Steps (goingᶜ b y x)
  going-steps b y x = by (x ≤ᵇ b) y x
    where
    more-one : (v : Nat × Nat) (r : Counted) → Steps r → Steps (with-payment v r)
    more-one v (counted _ _ _) (inl e) = inl (cong suc e)
    more-one v (counted _ _ _) (inr e) = inr (cong suc e)
    by : (d : Bool) (y x : Nat) → Steps (goesᶜ b d y x)
    by false y       x = inr refl
    by true  zero    x = inl refl
    by true  (suc y) x = more-one (x , suc y) (goingᶜ b y (suc (suc x))) (by (suc (suc x) ≤ᵇ b) y (suc (suc x)))

  tested-steps : (r : Counted) → Steps r → Steps (one-test r)
  tested-steps (counted _ _ _) s = s

steps-bound : (t b c m : Nat) → Steps (paymentsᶜ t b c m)
steps-bound zero    b c m = inl refl
steps-bound (suc r) b c m = tested-steps (triesᶜ b c m (paid-for b c m (most r b c m) (r - most r b c m * 2)) (most r b c m) (r - most r b c m * 2)) (by (paid-for b c m (most r b c m) (r - most r b c m * 2)) (most r b c m) (r - most r b c m * 2))
  where
  by : (d : Bool) (y x : Nat) → Steps (triesᶜ b c m d y x)
  by true  y       x = going-steps b y x
  by false zero    x = inl refl
  by false (suc y) x = tested-steps (triesᶜ b c m (paid-for b c m y (suc (suc x))) y (suc (suc x))) (by (paid-for b c m y (suc (suc x))) y (suc (suc x)))
