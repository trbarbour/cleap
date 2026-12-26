{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24E: CA23M's list asks at most three times whether the fuel pays, for every
-- target, both bounds and every fuel. The argument is the one of the CA23 review: the
-- first number of twos leaves out the units for numbers that aren't 0. There are at most two
-- of them, and each step down saves one.
module CA24E.Bound where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws using (sign)
open import CA23M.Direct
open import CA24E.Counted

-- How often it is asked, from y twos and x ones on
private
  tests-of : (b c m y x : Nat) → Nat
  tests-of b c m y x = tests (from-paidᶜ b c m y x)

  one-if-paid : (b c m y x : Nat) → paid-for b c m y x ≡ true → tests-of b c m y x ≡ 1
  one-if-paid b c m y x h = trans (test-tests (triesᶜ b c m (paid-for b c m y x) y x)) (cong suc (trans (cong (λ d → tests (triesᶜ b c m d y x)) h) (going-tests b y x)))

  one-at-0 : (b c m x : Nat) → tests-of b c m 0 x ≡ 1
  one-at-0 b c m x = by (paid-for b c m 0 x)
    where
    by : (d : Bool) → tests (one-test (triesᶜ b c m d 0 x)) ≡ 1
    by true  = trans (test-tests (goingᶜ b 0 x)) (cong suc (going-tests b 0 x))
    by false = refl

  -- A step down costs one test more than what follows.
  down : (b c m y x n : Nat) → tests-of b c m y (suc (suc x)) ≤ suc n → tests-of b c m (suc y) x ≤ suc (suc n)
  down b c m y x n l = by (paid-for b c m (suc y) x)
    where
    by : (d : Bool) → tests (one-test (triesᶜ b c m d (suc y) x)) ≤ suc (suc n)
    by true  = subst (_≤ suc (suc n)) (sym (trans (test-tests (goingᶜ b (suc y) x)) (cong suc (going-tests b (suc y) x)))) tt
    by false = subst (_≤ suc (suc n)) (sym (test-tests (from-paidᶜ b c m y (suc (suc x))))) l

  sign≤1 : (n : Nat) → sign n ≤ 1
  sign≤1 zero    = tt
  sign≤1 (suc n) = tt

-- Two below a start whose twos fit into what the fuel and the target leave, it is paid.
paid-two-below : (b c m y x r : Nat) → suc (suc y) * 2 + x ≡ r → suc (suc y) ≤ (m + r) - (b + c)
               → paid-for b c m y (suc (suc (suc (suc x)))) ≡ true
paid-two-below b c m y x r e l = test-true ((b + c) + (1 + sign y)) (m + (4 + x + y))
  (≤-trans ((b + c) + (1 + sign y)) ((b + c) + 2) (m + (4 + x + y)) (+-mono (b + c) (b + c) (1 + sign y) 2 (≤-refl (b + c)) (sign≤1 y))
    (≤-cancel y ((b + c) + 2) (m + (4 + x + y)) (subst (_≤ y + (m + (4 + x + y))) (arrange (b + c ∷ y ∷ 1 ∷ []) (# 0 ⊕ (# 2 ⊕ (# 2 ⊕ # 1))) (# 1 ⊕ (# 0 ⊕ (# 2 ⊕ # 2))) refl) whole)))
  where
  -- The difference isn't cut off, since it is at least 2.
  exact : (n k y : Nat) → suc y ≤ n - k → k ≤ n
  exact n       zero    y l = tt
  exact zero    (suc k) y ()
  exact (suc n) (suc k) y l = exact n k y l
  fits : (b + c) + suc (suc y) ≤ m + r
  fits = subst ((b + c) + suc (suc y) ≤_) (restores (m + r) (b + c) (exact (m + r) (b + c) (suc y) l)) (+-mono (b + c) (b + c) (suc (suc y)) _ (≤-refl (b + c)) l)
  whole : (b + c) + suc (suc y) ≤ y + (m + (4 + x + y))
  whole = subst ((b + c) + suc (suc y) ≤_) (trans (cong (m +_) (trans (sym e) (cong (λ z → suc (suc (suc (suc z))) + x) (twice y))))
    (arrange (m ∷ y ∷ x ∷ 1 ∷ []) (# 0 ⊕ (# 3 ⊕ (# 3 ⊕ (# 3 ⊕ (# 3 ⊕ (# 1 ⊕ # 1)))) ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ (# 3 ⊕ (# 3 ⊕ (# 3 ⊕ (# 3 ⊕ # 2))) ⊕ # 1))) refl)) fits

at-most-three : (t b c m : Nat) → tests (paymentsᶜ t b c m) ≤ 3
at-most-three zero    b c m = tt
at-most-three (suc r) b c m = by (most r b c m) (r - most r b c m * 2) (restores r (most r b c m * 2) half) (snd low)
  where
  low = smaller-fits (smaller c (quotient r 1)) ((m + r) - (b + c)) (most r b c m) (≤-refl (most r b c m))
  half : most r b c m * 2 ≤ r
  half = quotient-fits r 1 (most r b c m) (snd (smaller-fits c (quotient r 1) (most r b c m) (fst low)))
  by : (y x : Nat) → y * 2 + x ≡ r → y ≤ (m + r) - (b + c) → tests-of b c m y x ≤ 3
  by zero          x e l = subst (_≤ 3) (sym (one-at-0 b c m x)) tt
  by (suc zero)    x e l = ≤-trans (tests-of b c m 1 x) 2 3 (down b c m 0 x 0 (subst (_≤ 1) (sym (one-at-0 b c m (suc (suc x)))) tt)) tt
  by (suc (suc y)) x e l = down b c m (suc y) x 1 (down b c m y (suc (suc x)) 0
    (subst (_≤ 1) (sym (one-if-paid b c m y (suc (suc (suc (suc x)))) (paid-two-below b c m y x r e l))) tt))

-- All questions together: three, one for each payment, and one that finds too many ones.
all-work : (t b c m : Nat) → tests (paymentsᶜ t b c m) + steps (paymentsᶜ t b c m) ≤ 4 + size (payments t b c m)
all-work t b c m = subst (λ vs → tests r + steps r ≤ 4 + size vs) (erased t b c m)
  (+-mono (tests r) 3 (steps r) (suc (size (list r))) (at-most-three t b c m) (by (steps-bound t b c m)))
  where
  r = paymentsᶜ t b c m
  by : Steps r → steps r ≤ suc (size (list r))
  by (inl e) = subst (_≤ suc (size (list r))) (sym e) (more 1 (size (list r)))
  by (inr e) = subst (_≤ suc (size (list r))) (sym e) (≤-refl (suc (size (list r))))
