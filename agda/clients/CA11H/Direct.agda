{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11H, the cost baseline: the same pairs by ordinary nested loops over the two
-- bounds, without a choice, a tree, a store or fuel. It is ANOTHER algorithm, compiled
-- for comparison. CA11H.Exact proves that a finished search returns this list.
module CA11H.Direct where

open import Kics.Base
open import Kics.Bag using (each; one)
open import Agda.Builtin.Nat using (_==_)

downwards : Nat → List Nat
downwards zero    = zero ∷ []
downwards (suc m) = suc m ∷ downwards m

when : {A : Set} → Bool → List A → List A
when true  xs = xs
when false _  = []

direct : (t b c : Nat) → List (Nat × Nat)
direct t b c = each (downwards b) λ x → each (downwards c) λ y → when (t == (x + (y + y))) (one (x , y))
