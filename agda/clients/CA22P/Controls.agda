{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22P, closed pages with results written by hand. There are at most four ones and two
-- twos, so the price is six. A payment (x , y) pays y + (y + 1) + x. After them, what goes
-- wrong if the rule is used for a guard that doesn't ask for both draws.
module CA22P.Controls where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; Outcome; outcome)
open import CA18B.Fee using (fee)
open import CA18B.Syntax using (Guard)
open import CA20M.Client using (settled)
open import CA20M.Outside using (partial-guard; partial-of)
open import CA21M.Client using (Reply; reply)
open import CA21O.Exact using (paying)
open import CA22P.Client

-- Five units: the most twos come first. The number of twos is used twice in the sum and
-- drawn once, and it is paid for once.
three : payments (Guard.sum fee) 5 4 2 99 6 ≡ (0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ []
three = refl

none : with-fee 0 0 5 4 2 99 6 ≡ reply [] exhausted
none = refl

first : with-fee 0 1 5 4 2 99 6 ≡ reply ((0 , 2) ∷ []) exhausted
first = refl

middle : with-fee 1 1 5 4 2 99 6 ≡ reply ((2 , 1) ∷ []) exhausted
middle = refl

all : with-fee 0 99 5 4 2 99 6 ≡ reply (paying 5 4 2) exhausted
all = refl

-- One unit short. Nothing is missing here, and the status can't know.
one-short : with-fee 0 99 5 4 2 99 5 ≡ reply ((0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ []) cut
one-short = refl

-- For four units the last unit of fuel buys a payment, which was the first.
first-changes : (with-fee 0 1 4 4 2 99 6 ≡ reply ((1 , 1) ∷ []) exhausted) × (with-fee 0 1 4 4 2 99 5 ≡ reply ((3 , 0) ∷ []) cut)
first-changes = refl , refl

-- The fee is more than the target.
below-the-fee : (with-fee 0 99 0 4 2 99 6 ≡ reply [] exhausted) × (with-fee 0 99 0 4 2 99 5 ≡ reply [] cut)
below-the-fee = refl , refl

-- The target is more than every coin and the fee.
above-all : (with-fee 0 99 9 4 2 99 6 ≡ reply ((4 , 2) ∷ []) exhausted) × (with-fee 0 99 10 4 2 99 6 ≡ reply [] exhausted)
above-all = refl , refl

------------------------------------------------------------------------
-- A guard that asks for the ones alone: t = 1 + x. The client falls back to the settled
-- walk. Its search is complete with two units, and the rule would ask for four.

partly : (i n t b c k m : Nat) → Reply
partly = some (Guard.sum partial-guard)

fallback : (partly 0 9 9 2 2 99 2 ≡ reply [] exhausted) × (partial-of 9 2 2 2 ≡ outcome [] exhausted)
fallback = refl , refl

fallback-page : (partly 1 1 1 2 2 99 4 ≡ reply ((0 , 1) ∷ []) exhausted) × (partly 0 1 1 2 2 99 3 ≡ reply ((0 , 2) ∷ []) cut)
fallback-page = refl , refl

-- The faulty client uses the rule without asking. The type admits it, and the reply is wrong.
no-fallback : answered true (Guard.sum partial-guard) 0 9 9 2 2 99 2 ≡ reply [] cut
no-fallback = refl

no-fallback-wrong : ((g : _) (i n t b c k m : Nat) → answered true g i n t b c k m ≡ some g i n t b c k m) → ⊥
no-fallback-wrong h = apart (h (Guard.sum partial-guard) 0 9 9 2 2 99 2)
  where
  apart : reply [] cut ≡ reply [] exhausted → ⊥
  apart ()
