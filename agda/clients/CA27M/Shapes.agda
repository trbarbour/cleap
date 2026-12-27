{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27M, a pair of trees whose records lie in each other and are all alive at once. On each level
-- of the first tree there is an answer before the next common key and one after all that lies below it.
module CA27M.Shapes where

open import Kics.Base
open import Kics.Runtime
open import CA24N.Shapes using (common ; second-own ; region ; digits)

private
  before-keys after-keys : Nat → List ID
  before-keys = region (true ∷ false ∷ false ∷ true ∷ [])
  after-keys  = region (true ∷ true ∷ true ∷ false ∷ true ∷ [])

-- A level: the answer `v`, then the common key with the next level on its left and an answer on its
-- right, and then `v` again.
levels : List ID → List ID → List ID → Nat → Tree Nat
levels (a ∷ as) (b ∷ bs) (c ∷ cs) v = choice a (choice b (ret v) (choice c (levels as bs cs (suc v)) (ret v))) (ret v)
levels _        _        _        v = ret v

-- One answer group for each of these keys on which the way goes right for the first time, and one if
-- it never does. After j keys on the left, a record has the groups that are left over.
chain : List ID → List ID → Nat → Tree Nat
chain []       ends v = digits ends v
chain (c ∷ cs) ends v = choice c (chain cs ends (suc v)) (digits ends v)

nested : Nat → Tree Nat × Tree Nat
nested p = levels (after-keys p) (before-keys p) (common p) 0 , chain (common p) (second-own 3) 0
