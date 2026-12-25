{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14G, two families of trees that show what a limit gains and what it loses. All
-- choices are fresh. They are written by hand; the measured program also has generated ones.
module CA14G.Workloads where

open import Kics.Base
open import Kics.Runtime

-- A complete tree of height h in which every leaf fails.
bushy : Nat → ID → Tree Nat
bushy zero    i = fail
bushy (suc h) i = choice i (bushy h (false ∷ i)) (bushy h (true ∷ i))

-- One answer, of price p. To its left there are p trees that only fail, each of height h.
-- With h = 0 it is a chain.
hidden : Nat → Nat → ID → Tree Nat
hidden zero    h i = ret 0
hidden (suc p) h i = choice i (bushy h (false ∷ i)) (hidden p h (true ∷ i))

-- A complete tree of height h in which every leaf is an answer, so all have price h.
flood : Nat → ID → Tree Nat
flood zero    i = ret 1
flood (suc h) i = choice i (flood h (false ∷ i)) (flood h (true ∷ i))
