{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25M, the price of one update apart from its rows: at most 49 operations on numbers,
-- counted as CA13D.Cost counts them, however many answers were received before. The rows
-- are counted by CA25M.Right.news-size.
module CA25M.Work where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Status; _≤_; ≤-refl)
open import CA13D.Arithmetic
open import CA13D.Draws using (ended)
open import CA13D.Threshold using (Span; none; span; affordable)
open import CA13D.General using (steps)
open import CA13D.Cost
open import CA25M.Updates using (new-coins)

new-coinsᵗ : Nat → Span → Ticked (List Nat)
new-coinsᵗ h none         = return []
new-coinsᵗ h (span a _ n) = do
  first ← tick (a + h)
  many  ← tick (n - h)
  return (steps first many)

-- The rows are not made yet: `steps` is a list that is made as it is read.
updateᵗ : (p t b c h fuel : Nat) → Ticked (List Nat × Status)
updateᵗ p t b c h fuel = do
  s     ← affordableᵗ p t b c fuel
  ys    ← new-coinsᵗ h s
  whole ← tick (b + c)
  last  ← tick (whole ≤ᵇ fuel)
  return (ys , ended last)

private
  coins-same : (h : Nat) (s : Span) → result (new-coinsᵗ h s) ≡ new-coins h s
  coins-same h none         = refl
  coins-same h (span a l n) = refl

  coins-cost : (h : Nat) (s : Span) → ticks (new-coinsᵗ h s) ≤ 2
  coins-cost h none         = tt
  coins-cost h (span a l n) = tt

update-same : (p t b c h fuel : Nat) → result (updateᵗ p t b c h fuel) ≡ (new-coins h (affordable p t b c fuel) , ended ((b + c) ≤ᵇ fuel))
update-same p t b c h fuel = cong (_, ended ((b + c) ≤ᵇ fuel)) (trans (coins-same h (result (affordableᵗ p t b c fuel))) (cong (new-coins h) (same p t b c fuel)))

update-cost : (p t b c h fuel : Nat) → ticks (updateᵗ p t b c h fuel) ≤ 49
update-cost p t b c h fuel = +-mono (ticks (affordableᵗ p t b c fuel)) 45 _ 4 (cost p t b c fuel)
  (+-mono (ticks (new-coinsᵗ h (result (affordableᵗ p t b c fuel)))) 2 2 2 (coins-cost h (result (affordableᵗ p t b c fuel))) tt)
