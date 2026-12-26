{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24N, pairs of trees to share searches in. Two come from generated programs. The others are made
-- so that every success of the first tree has the same fuel left, or each one more than the last.
module CA24N.Shapes where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Search.Programs using (numᴸ)
open import CA10F.Workload using (triangleᴸ)
open import CA21N.Programs using (capturedᴸ)

private
  fields : Pairᴸ → Tree Nat × Tree Nat
  fields (pairᴸ a b)     = observeNat a , observeNat b
  fields (choiceᴾ i l r) = fail , fail
  fields failᴾ           = fail , fail

-- Both fields read one number that the caller has drawn. Each has draws of its own besides.
captured : Nat → Tree Nat × Tree Nat
captured p = fields (capturedᴸ (left []) (numᴸ p))

-- The second field reads the whole first number.
triangle : Nat → Tree Nat × Tree Nat
triangle p = fields (triangleᴸ (left []) (numᴸ p))

------------------------------------------------------------------------
-- A tree with one key at each depth, whose answers are the binary numbers

digits : List ID → Nat → Tree Nat
digits []       v = ret v
digits (i ∷ is) v = choice i (digits is (v + v)) (digits is (suc (v + v)))

region : ID → Nat → List ID
region e zero    = []
region e (suc j) = down j ∷ region e j
  where
  down : Nat → ID
  down zero    = e
  down (suc j) = false ∷ down j

common first-own second-own : Nat → List ID
common     = region (true ∷ false ∷ true ∷ [])
first-own  = region (true ∷ false ∷ false ∷ true ∷ [])
second-own = region (true ∷ false ∷ false ∷ false ∷ true ∷ [])

-- The first tree reads the common keys at the start, or at the end.
common-first common-last : Nat → Tree Nat × Tree Nat
common-first p = digits (common p ++ first-own p) 0 , digits (common p ++ second-own p) 0
common-last  p = digits (first-own p ++ common p) 0 , digits (common p ++ second-own p) 0

-- No common key. The first success is the deepest one, so each has more fuel left than those before.
falling : List ID → Nat → Tree Nat
falling []       v = ret v
falling (i ∷ is) v = choice i (falling is (suc v)) (ret v)

more-each-time : Nat → Tree Nat × Tree Nat
more-each-time p = falling (first-own p) 0 , digits (second-own p) 0
