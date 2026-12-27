{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28K, the cost: at most 22 operations for one row, whatever the numbers are. One
-- operation is one +, -, *, quotient, comparison or test for 0, as in CA13D.Cost, whose
-- record and notation are used.
module CA28K.Work where

open import Kics.Base
open import Kics.Bag using (trans; cong)
open import Kics.Runtime using (_≤_; ≤-refl)
open import CA13D.Arithmetic
open import CA13D.Cost using (Ticked; _after_; ticks; return; tick; _>>=_) renaming (result to outcome)
open import CA13D.Draws using (sign)
open import CA24G.Price using (price)
open import CA28K.Check

private
  equalᵗ : Nat → Nat → Ticked Bool
  equalᵗ m n = do
    d ← tick (m ≤ᵇ n)
    e ← tick (n ≤ᵇ m)
    return (d && e)

  dearᵗ : (b c fuel x y : Nat) → Ticked Bool
  dearᵗ b c fuel x y = do
    p ← tick (b - x)
    q ← tick (sign x)
    r ← tick (p + q)
    p′ ← tick (c - y)
    q′ ← tick (sign y)
    r′ ← tick (p′ + q′)
    s ← tick (r + r′)
    tick (s ≤ᵇ fuel)

  -- The next test only if this one passed
  only-if : Bool → Ticked Bool → Ticked Bool
  only-if d n = choose d n (return false)

checkᵗ : (p t b c fuel i : Nat) → Nat × Nat → Ticked Bool
checkᵗ p t b c fuel i (x , y) = do
  m    ← tick (1 + p)
  need ← tick (t - b)
  up   ← tick (need + m)
  low  ← tick (quotient up m)
  here ← tick (low + i)
  d₁   ← equalᵗ y here
  only-if d₁ (do
    q   ← tick (1 + m)
    w   ← tick (y * q)
    s   ← tick (x + w)
    d₂  ← equalᵗ s t
    only-if d₂ (do
      l  ← tick (x ≤ᵇ b)
      k  ← tick (y ≤ᵇ c)
      only-if (l && k) (dearᵗ b c fuel x y)))

private
  decided : (d : Bool) (n : Ticked Bool) → outcome (only-if d n) ≡ (d && outcome n)
  decided true  n = refl
  decided false n = refl

  within : (d : Bool) (n : Ticked Bool) (k : Nat) → ticks n ≤ k → ticks (only-if d n) ≤ k
  within true  n k l = l
  within false n k l = tt

-- It is the same check
check-same : (p t b c fuel i : Nat) (v : Nat × Nat) → outcome (checkᵗ p t b c fuel i v) ≡ check p t b c fuel i v
check-same p t b c fuel i (x , y) = trans (decided d₁ _) (cong (d₁ &&_) (trans (decided d₂ _) (cong (d₂ &&_) (decided ((x ≤ᵇ b) && (y ≤ᵇ c)) _))))
  where
  d₁ d₂ : Bool
  d₁ = equal y (coins-at p t b c fuel i)
  d₂ = equal (x + y * suc (suc p)) t

check-cost : (p t b c fuel i : Nat) (v : Nat × Nat) → ticks (checkᵗ p t b c fuel i v) ≤ 22
check-cost p t b c fuel i (x , y) = within d₁ _ 15 (within d₂ _ 10 (within ((x ≤ᵇ b) && (y ≤ᵇ c)) (dearᵗ b c fuel x y) 8 tt))
  where
  d₁ d₂ : Bool
  d₁ = equal y (coins-at p t b c fuel i)
  d₂ = equal (x + y * suc (suc p)) t
