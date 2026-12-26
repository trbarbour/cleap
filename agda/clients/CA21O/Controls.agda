{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21O, closed cases with results written by hand, and two programs that are not the
-- query: one without the fee, and the query itself with its two bounds exchanged.
module CA21O.Controls where

open import Kics.Base
open import Kics.Bag using (to; from)
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Kics.Types using (observePair)
open import Link.Certify
open import Meaning.Demand using (_yields_; nat; _⊗_)
open import Search.Certificate using (Translation)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled; coin-links)
open import CA18B.Fee using (tree-of)
open import CA21O.Source
open import CA21O.Closed using (expected)
open import CA21O.Exact

Fee : (t b c : Nat) → Nat × Nat → Set
Fee t b c = _yields_ {nat ⊗ nat} (source-of t b c)

------------------------------------------------------------------------
-- The search, with at most four ones and two twos

target-zero : (result 0 4 2 6 ≡ outcome [] exhausted) × (paying 0 4 2 ≡ [])
target-zero = refl , refl

-- The least payment is the fee, with no coin.
least : (result 1 4 2 6 ≡ outcome ((0 , 0) ∷ []) exhausted) × Fee 1 4 2 (0 , 0)
least = refl , from (fee-yields 1 4 2 0 0) (tt , tt , refl)

greatest : (result 9 4 2 6 ≡ outcome ((4 , 2) ∷ []) exhausted) × Fee 9 4 2 (4 , 2)
greatest = refl , highest 4 2

one-beyond : (result 10 4 2 6 ≡ outcome [] exhausted) × ((x y : Nat) → Fee 10 4 2 (x , y) → ⊥)
one-beyond = refl , λ x y → too-high 10 4 2 x y tt

-- Several payments. The search returns the most twos first, as the guard asks for them
-- first, and CA11H's query would return the most ones first.
several : (result 5 4 2 6 ≡ outcome ((0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ []) exhausted) × (paying 5 4 2 ≡ (0 , 2) ∷ (2 , 1) ∷ (4 , 0) ∷ [])
several = refl , refl

-- The number of twos is used three times and drawn once. With a draw for each use, one two
-- and no two would also pay 2. The source has no such answer.
one-draw : (result 2 0 1 1 ≡ outcome [] exhausted) × ((x y : Nat) → Fee 2 0 1 (x , y) → ⊥)
one-draw = refl , λ x y d → absurd x y (to (fee-yields 2 0 1 x y) d)
  where
  absurd : (x y : Nat) → Pays 2 0 1 x y → ⊥
  absurd zero zero          (_ , _ , ())
  absurd zero (suc zero)    (_ , _ , ())
  absurd zero (suc (suc _)) (_ , () , _)

-- With little fuel the answers are still payments, and the status says that some may lack.
short : (result 5 4 2 3 ≡ outcome ((4 , 0) ∷ []) cut) × ((x y : Nat) → (x , y) ∈ answers (result 5 4 2 3) → Pays 5 4 2 x y)
short = refl , pays 5 4 2 3

------------------------------------------------------------------------
-- 1. The fee left out. The program is generated from its own declaration, and it is no
-- translation of the query's source, with any bounds.

feeless : Nat → Nat → Nat → Pair
feeless t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t ((y + y) + x)) (pair x y))

unquoteDecl feelessᴸ feelessᴱ R-feeless = certify coin-links (quote feeless) feelessᴸ feelessᴱ R-feeless

feeless-tree : (t b c : Nat) → Tree (Nat × Nat)
feeless-tree t b c = observePair (feelessᴸ (left []) (numᴸ t) (numᴸ b) (numᴸ c))

feeless-pays-nothing : search 3 [] (feeless-tree 0 2 1) ≡ outcome ((0 , 0) ∷ []) exhausted
feeless-pays-nothing = refl

no-fee-refuted : Translation {nat ⊗ nat} (source-of 0 2 1) (feeless-tree 0 2 1) → ⊥
no-fee-refuted h = below-the-fee 2 1 0 0 (from (h (0 , 0)) (sound 3 [] (feeless-tree 0 2 1) (inl refl)))

------------------------------------------------------------------------
-- 2. Two arguments exchanged. Both are bounds and have one type, so no type notices it.

exchanged : search 1 [] (tree-of 2 0 1) ≡ outcome [] exhausted
exchanged = refl

swap-refuted : Translation {nat ⊗ nat} (source-of 2 1 0) (tree-of 2 0 1) → ⊥
swap-refuted h = snd one-draw 1 0 (from (translation-of 2 0 1 (1 , 0)) (to (h (1 , 0)) (highest 1 0)))
