{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27N, pairs of trees in which the same decisions come in another order, pairs in which the
-- second tree doesn't look at all common keys, and pairs in which a success hasn't decided them.
module CA27N.Shapes where

open import Kics.Base
open import Kics.Runtime
open import CA24N.Shapes using (digits ; common ; first-own ; second-own)

private
  turned : List ID → List ID
  turned []       = []
  turned (i ∷ is) = is ++ (i ∷ [])

-- Each key on which the way goes left for the first time stands for another order of the common keys.
orders : List ID → List ID → Tree Nat
orders []       cs = digits cs 0
orders (i ∷ is) cs = choice i (digits cs 0) (orders is (turned cs))

in-turn : Nat → Tree Nat × Tree Nat
in-turn p = orders (first-own p) (common p) , digits (common p ++ second-own p) 0

-- A common key is asked only after all the earlier ones were `false`.
up-to-first : List ID → List ID → Nat → Tree Nat
up-to-first []       ends v = digits ends v
up-to-first (c ∷ cs) ends v = choice c (up-to-first cs ends (suc v)) (digits ends v)

not-all-read : Nat → Tree Nat × Tree Nat
not-all-read p = digits (common p) 0 , up-to-first (common p) (second-own p) 0

-- The first success has decided none of the common keys, and all later ones have.
none-then-all : Nat → Tree Nat × Tree Nat
none-then-all p = choice (left (left [])) (ret 0) (digits (common p) 0) , digits (common p ++ second-own p) 0
