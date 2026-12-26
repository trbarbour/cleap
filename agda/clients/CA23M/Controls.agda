{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23M, closed cases with results written by hand, and three faulty enumerators. There
-- are at most four ones and two twos, so the price is six. A payment (x , y) pays
-- (y + (y + 1)) + x.
module CA23M.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans)
open import Kics.Runtime
open import CA13D.Arithmetic using (_-_; _*_)
open import CA21O.Exact using (Pays; paying)
open import CA21O.Source using () renaming (result to outcome-of)
open import CA23M.Direct
open import CA23M.Right using (payments-right)

-- No payment: below the fee, and above every coin
none : (direct 0 4 2 6 ≡ outcome [] exhausted) × (direct 10 4 2 6 ≡ outcome [] exhausted)
none = refl , refl

-- One payment: the fee alone, and everything
one-only : (direct 1 4 2 6 ≡ outcome ((0 , 0) ∷ []) exhausted) × (direct 9 4 2 6 ≡ outcome ((4 , 2) ∷ []) exhausted)
one-only = refl , refl

-- Many, with the most twos first
many : (direct 5 4 2 6 ≡ outcome ((0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ []) exhausted) × (paying 5 4 2 ≡ (0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ [])
many = refl , refl

-- Too few ones for the smaller numbers of twos: the list ends before no twos.
few-ones : direct 7 3 5 8 ≡ outcome ((0 , 3) ∷ (2 , 2) ∷ []) exhausted
few-ones = refl

-- With less fuel the payments with the most twos go first. The generated search agrees.
less-fuel : (direct 5 4 2 5 ≡ outcome ((0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ []) cut)
          × ((direct 5 4 2 4 ≡ outcome ((4 , 0) ∷ []) cut)
          × ((direct 5 4 2 3 ≡ outcome ((4 , 0) ∷ []) cut)
          × (direct 5 4 2 2 ≡ outcome [] cut)))
less-fuel = refl , refl , refl , refl

search-agrees : (outcome-of 5 4 2 4 ≡ outcome ((4 , 0) ∷ []) cut) × ((outcome-of 5 4 2 3 ≡ outcome ((4 , 0) ∷ []) cut) × (outcome-of 5 4 2 2 ≡ outcome [] cut))
search-agrees = refl , refl , refl

-- Far too large to search here
large : (direct 241 120 60 180 ≡ outcome ((120 , 60) ∷ []) exhausted) × (direct 242 120 60 180 ≡ outcome [] exhausted)
large = refl , refl

------------------------------------------------------------------------
-- 1. The most ones first. The members are right, each once, and only the order is wrong. So
-- no statement about membership refutes it.

turned : List (Nat × Nat) → List (Nat × Nat)
turned []       = []
turned (v ∷ vs) = turned vs ++ (v ∷ [])

ones-first : (t b c m : Nat) → List (Nat × Nat)
ones-first t b c m = turned (payments t b c m)

same-members : (v : Nat × Nat) → (v ∈ ones-first 5 4 2 6 → v ∈ payments 5 4 2 6) × (v ∈ payments 5 4 2 6 → v ∈ ones-first 5 4 2 6)
same-members v = back , back
  where
  back : {u w z : Nat × Nat} → v ∈ (u ∷ w ∷ z ∷ []) → v ∈ (z ∷ w ∷ u ∷ [])
  back (inl e)             = inr (inr (inl e))
  back (inr (inl e))       = inr (inl e)
  back (inr (inr (inl e))) = inl e

ones-first-wrong : ((t b c m : Nat) → ones-first t b c m ≡ answers (outcome-of t b c m)) → ⊥
ones-first-wrong h = apart (trans (h 5 4 2 6) (sym (payments-right 5 4 2 6)))
  where
  apart : ones-first 5 4 2 6 ≡ payments 5 4 2 6 → ⊥
  apart ()

------------------------------------------------------------------------
-- 2. The equation without the fee, y + y + x = t. Its order is right, and its members pay
-- one unit too much.

fee-free : (t b c m : Nat) → List (Nat × Nat)
fee-free t b c m = payments (suc t) b c m

fee-free-wrong : ((t b c m x y : Nat) → (x , y) ∈ fee-free t b c m → Pays t b c x y) → ⊥
fee-free-wrong h = apart (snd (snd (h 4 4 2 6 0 2 (inl refl))))
  where
  apart : 5 ≡ 4 → ⊥
  apart ()

------------------------------------------------------------------------
-- 3. The fuel left out of the start. It's right from the price on, and also one unit below it
-- in this case. With less it returns payments that the search doesn't reach.

no-limit : (t b c m : Nat) → List (Nat × Nat)
no-limit t b c m = payments t b c (b + c)

no-limit-wrong : (no-limit 5 4 2 6 ≡ answers (outcome-of 5 4 2 6)) × (no-limit 5 4 2 4 ≡ answers (outcome-of 5 4 2 4) → ⊥)
no-limit-wrong = refl , apart
  where
  apart : (0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ [] ≡ (4 , 0) ∷ [] → ⊥
  apart ()
