{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26S, the two costs, kept apart. The first search makes at most 2 m + 1 tests for a
-- second coin worth m + 1. After it a count takes at most 44 operations, for every fuel. One
-- operation is one +, -, *, quotient, comparison or test for 0, whatever the size of the
-- numbers, as in CA13D.Cost, whose record and notation are used.
module CA26S.Work where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Cost using (Ticked; _after_; ticks; return; tick; _>>=_) renaming (result to outcome)
open import CA13D.Draws using (sign)
open import CA13D.General using (size)
open import CA25L.Enumerate using (module Coins)
open import CA26S.Line

------------------------------------------------------------------------
-- The first search

module _ (e m : Nat) where
  open Coins e m

  -- The tests that `least-from` makes
  step-tests : (n k : Nat) → Nat
  step-tests zero    k = 0
  step-tests (suc n) k = suc (choose (exact (suc k)) 0 (step-tests n (suc k)))

  step-tests-few : (n k : Nat) → step-tests n k ≤ n
  step-tests-few zero    k = tt
  step-tests-few (suc n) k = by (exact (suc k))
    where
    by : (d : Bool) → choose d 0 (step-tests n (suc k)) ≤ n
    by true  = tt
    by false = step-tests-few n (suc k)

  period-few : (n k : Nat) → least-from n k ≤ k + n
  period-few zero    k = reflexive (sym (+-zero k))
  period-few (suc n) k = by (exact (suc k))
    where
    by : (d : Bool) → choose d k (least-from n (suc k)) ≤ k + suc n
    by true  = subst (k ≤_) (+-comm (suc n) k) (more (suc n) k)
    by false = subst (least-from n (suc k) ≤_) (sym (+-suc k n)) (period-few n (suc k))

  module _ (t b c : Nat) where
    open Target t b c

    -- The tests that `look` makes
    look-tests further : (n u : Nat) → Nat
    look-tests n u = suc (choose (makes u) 0 (further n u))
    further zero    u       = 0
    further (suc n) zero    = 0
    further (suc n) (suc u) = look-tests n u

    look-tests-few : (n u : Nat) → look-tests n u ≤ suc n
    look-tests-few n u = by (makes u)
      where
      few : (n u : Nat) → further n u ≤ n
      few zero    u       = tt
      few (suc n) zero    = tt
      few (suc n) (suc u) = look-tests-few n u
      by : (d : Bool) → choose d 0 (further n u) ≤ n
      by true  = tt
      by false = few n u

    search-tests : Nat
    search-tests = step-tests m 0 + look-tests period top

    search-few : search-tests ≤ m + suc m
    search-few = +-mono (step-tests m 0) m (look-tests period top) (suc m) (step-tests-few m 0)
      (≤-trans (look-tests period top) (suc period) (suc m) (look-tests-few period top) (period-few m 0))

------------------------------------------------------------------------
-- A count, from the five numbers

private
  passesᵗ : (b c fuel : Nat) → Nat × Nat → Ticked Bool
  passesᵗ b c fuel (u , v) = do
    p ← tick (b - u)
    q ← tick (sign u)
    r ← tick (p + q)
    p′ ← tick (c - v)
    q′ ← tick (sign v)
    r′ ← tick (p′ + q′)
    s ← tick (r + r′)
    tick (s ≤ᵇ fuel)

  pointᵗ : (x y k j i : Nat) → Ticked (Nat × Nat)
  pointᵗ x y k j i = do
    k′ ← tick (1 + k)
    p ← tick (i * k′)
    u ← tick (x - p)
    j′ ← tick (1 + j)
    q ← tick (i * j′)
    v ← tick (y + q)
    return (u , v)

  -- 1 if the point passes
  endᵗ : (b c fuel x y k j i : Nat) → Ticked Nat
  endᵗ b c fuel x y k j i = do
    v ← pointᵗ x y k j i
    d ← passesᵗ b c fuel v
    return (choose d 1 0)

  slopeᵗ : (k j : Nat) → Ticked Which
  slopeᵗ k j = do
    d ← tick (k ≤ᵇ j)
    choose d
      (do d′ ← tick (j ≤ᵇ k)
          choose d′ (return (level 0)) (do k′ ← tick (1 + k) ; r ← tick (j - k′) ; return (falling r)))
      (do j′ ← tick (1 + j) ; r ← tick (k - j′) ; return (rising r))

  innerᵗ : Which → (need have n : Nat) → Ticked Nat
  innerᵗ (rising d) need have n = do
    r ← tick (have - need)
    q ← tick (quotient r d)
    tick (smaller n q)
  innerᵗ (falling d) need have n = do
    r ← tick (need - have)
    s ← tick (r + d)
    q ← tick (quotient s d)
    q′ ← tick q
    tick (snd (from-number n q′))
  innerᵗ (level _) need have n = do
    d ← tick (need ≤ᵇ have)
    return (choose d n 0)

countedᵗ : (b c fuel : Nat) → Found → Ticked Nat
countedᵗ b c fuel none                    = return 0
countedᵗ b c fuel (found x y k j zero)    = endᵗ b c fuel x y k j 0 >>= λ p → tick (p + 0)
countedᵗ b c fuel (found x y k j (suc n)) = do
  p ← endᵗ b c fuel x y k j 0
  w ← slopeᵗ k j
  s ← tick (b + c)
  need ← tick (2 + s)
  z ← tick (x + y)
  have ← tick (fuel + z)
  q ← innerᵗ w need have n
  l ← tick (1 + n)
  r ← endᵗ b c fuel x y k j l
  o ← tick (q + r)
  tick (p + o)

private
  choice : {A : Set} (d : Bool) (m n : Ticked A) → outcome (choose d m n) ≡ choose d (outcome m) (outcome n)
  choice true  m n = refl
  choice false m n = refl

  most : {A : Set} (d : Bool) (m n : Ticked A) (k : Nat) → ticks m ≤ k → ticks n ≤ k → ticks (choose d m n) ≤ k
  most true  m n k p q = p
  most false m n k p q = q

  one-size : (d : Bool) (v : Nat × Nat) → choose d 1 0 ≡ size (one-if d v)
  one-size true  v = refl
  one-size false v = refl

  same-slope : (k j : Nat) → outcome (slopeᵗ k j) ≡ slope k j
  same-slope k j = trans (choice (k ≤ᵇ j) _ _) (cong (λ w → choose (k ≤ᵇ j) w (rising (k - suc j))) (choice (j ≤ᵇ k) _ _))

  same-inner : (w : Which) (need have n : Nat) → outcome (innerᵗ w need have n) ≡ snd (inner w need have n)
  same-inner (rising d)  need have n = refl
  same-inner (falling d) need have n = refl
  same-inner (level d)   need have n = refl

  slope-cost : (k j : Nat) → ticks (slopeᵗ k j) ≤ 4
  slope-cost k j = most (k ≤ᵇ j) _ _ 3 (most (j ≤ᵇ k) _ _ 2 tt tt) tt

  inner-cost : (w : Which) (need have n : Nat) → ticks (innerᵗ w need have n) ≤ 5
  inner-cost (rising d)  need have n = tt
  inner-cost (falling d) need have n = tt
  inner-cost (level d)   need have n = tt

  both : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  both {a′ = a′} {b = b} p q = trans (cong (_+ b) p) (cong (a′ +_) q)

-- It is the same count
counted-same : (b c fuel : Nat) (f : Found) → outcome (countedᵗ b c fuel f) ≡ counted b c fuel f
counted-same b c fuel none                    = refl
counted-same b c fuel (found x y k j zero)    = cong (_+ 0) (one-size (passes b c fuel (point x y k j 0)) (point x y k j 0))
counted-same b c fuel (found x y k j (suc n)) = both (one-size (passes b c fuel (point x y k j 0)) (point x y k j 0))
  (both (trans (same-inner (outcome (slopeᵗ k j)) need have n) (cong (λ w → snd (inner w need have n)) (same-slope k j)))
    (one-size (passes b c fuel (point x y k j (suc n))) (point x y k j (suc n))))
  where
  need have : Nat
  need = 2 + (b + c)
  have = fuel + (x + y)

counted-cost : (b c fuel : Nat) (f : Found) → ticks (countedᵗ b c fuel f) ≤ 44
counted-cost b c fuel none                    = tt
counted-cost b c fuel (found x y k j zero)    = tt
counted-cost b c fuel (found x y k j (suc n)) = +-mono (ticks (slopeᵗ k j)) 4 _ 26 (slope-cost k j)
  (+-mono (ticks (innerᵗ (outcome (slopeᵗ k j)) (2 + (b + c)) (fuel + (x + y)) n)) 5 17 17 (inner-cost (outcome (slopeᵗ k j)) (2 + (b + c)) (fuel + (x + y)) n) (≤-refl 17))
