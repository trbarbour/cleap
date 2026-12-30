{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35I, a third kind of query for Saved.Driver: CA19F's `bundle`. x is at most b, y at
-- most x, z at most c, and x + 2 y + 1 + 3 z has to be t. An answer is (x + y , z). This is the
-- whole description of the queries. CA35I.Program adds three lines and is what a user runs.
--
-- The print is taken from `numbers-of` and `tree-of`, and from all code that they reach. So
-- `tree-of` names the generated program, and not CA19F's offer, whose guard no saved search uses.
-- CA35I.Right proves that the tree is the one that CA19F.Client searches.
module CA35I.Bundles where

open import Kics.Base
open import Kics.Runtime using (Tree; left)
open import Kics.Types using (observePair)
open import Search.Programs using (numᴸ)
open import CA19F.Queries using (bundleᴸ)
open import Saved.Opening using (Queries)
open import Saved.Print using (print-it)

data Bundle : Set where
  bundle : (b t c : Nat) → Bundle

numbers-of : Bundle → List Nat
numbers-of (bundle b t c) = b ∷ t ∷ c ∷ []

bundle-of : List Nat → Maybe Bundle
bundle-of (b ∷ t ∷ c ∷ []) = just (bundle b t c)
bundle-of _                = nothing

there-and-back : (q : Bundle) → bundle-of (numbers-of q) ≡ just q
there-and-back (bundle b t c) = refl

tree-of : Bundle → Tree (Nat × Nat)
tree-of (bundle b t c) = observePair (bundleᴸ (left []) (numᴸ b) (numᴸ t) (numᴸ c))

bundles : Queries
bundles = record { Query = Bundle ; Answer = Nat × Nat ; numbers = numbers-of ; query = bundle-of ; back = there-and-back ; tree = tree-of ; print = print-it }
