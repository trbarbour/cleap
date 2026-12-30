{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34I, a user of Saved.Driver beside the coins: the connector problem of the guide. A run of t from
-- at most b pieces of length one and c of length three, with connectors. CA31A.Stock has its
-- generated programs. The first two parts are those of the guide's StockSaved.
module CA34I.Connector where

open import Kics.Base
open import Kics.Runtime using (Tree; left)
open import Kics.Types using (observePair)
open import Search.Programs using (numᴸ)
open import CA31A.Stock using (joinedᴸ)
open import Saved.Opening using (Queries)
open import Saved.Print using (print-it)
open import Saved.Driver using (Client; pair)

data Fill : Set where
  fill : (t b c : Nat) → Fill

numbers-of : Fill → List Nat
numbers-of (fill t b c) = t ∷ b ∷ c ∷ []

fill-of : List Nat → Maybe Fill
fill-of (t ∷ b ∷ c ∷ []) = just (fill t b c)
fill-of _                = nothing

there-and-back : (q : Fill) → fill-of (numbers-of q) ≡ just q
there-and-back (fill t b c) = refl

tree-of : Fill → Tree (Nat × Nat)
tree-of (fill t b c) = observePair (joinedᴸ (left []) (numᴸ t) (numᴸ b) (numᴸ c))

fills : Queries
fills = record { Query = Fill ; Answer = Nat × Nat ; numbers = numbers-of ; query = fill-of ; back = there-and-back ; tree = tree-of ; print = print-it }

fill-client : Client
fill-client = record { queries = fills ; width = 3 ; fits = λ { (fill _ _ _) → refl } ; parts = pair }
