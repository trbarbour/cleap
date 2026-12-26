{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, the first client: the coin queries of CA11H, whose programs are generated.
module Saved.Coins where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import CA11H.Workload using (tied; loose) renaming (tree to coin-tree)
open import Saved.Opening
open import Saved.Print using (print-it)

-- The payments of t with at most b ones and c twos; and the same with a mistake.
data Coins : Set where
  payment redrawn : (t b c : Nat) → Coins

coin-numbers : Coins → List Nat
coin-numbers (payment t b c) = 1 ∷ t ∷ b ∷ c ∷ []
coin-numbers (redrawn t b c) = 2 ∷ t ∷ b ∷ c ∷ []

coins-of : List Nat → Maybe Coins
coins-of (1 ∷ t ∷ b ∷ c ∷ []) = just (payment t b c)
coins-of (2 ∷ t ∷ b ∷ c ∷ []) = just (redrawn t b c)
coins-of _                     = nothing

coins-back : (q : Coins) → coins-of (coin-numbers q) ≡ just q
coins-back (payment t b c) = refl
coins-back (redrawn t b c) = refl

search-of : Coins → Tree (Nat × Nat)
search-of (payment t b c) = coin-tree tied t b c
search-of (redrawn t b c) = coin-tree loose t b c

coins : Queries
coins = record { Query = Coins ; Answer = Nat × Nat ; numbers = coin-numbers ; query = coins-of ; back = coins-back ; tree = search-of ; print = print-it }
