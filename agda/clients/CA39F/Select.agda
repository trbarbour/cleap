{-# OPTIONS --safe --cubical-compatible #-}

module CA39F.Select where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family ; at)
open import CA32E.Apart using (Marks ; marks)

private variable
  j n : Nat

record Item (j : Nat) : Set where
  constructor item
  field
    source : Block j
    bits : Marks j
    agrees : bits ≡ marks source
open Item public

prepare : Family (Block j) n → List (Item j)
prepare {n = zero} _ = []
prepare {n = suc n} (xs , x) = item x (marks x) refl ∷ prepare xs

older : List (Var j) → List (Var (suc j))
older [] = []
older (i ∷ is′) = inr i ∷ older is′

positions : (j : Nat) → List (Var j)
positions zero = []
positions (suc j) = inl tt ∷ older (positions j)

Sides : Nat → Set
Sides j = List (Block j) × List (Block j)

put : Block j → Maybe Bool → Maybe (Sides j) → Maybe (Sides j)
put x nothing _ = nothing
put x (just b) nothing = nothing
put x (just false) (just (ls , rs)) = just ((x ∷ ls) , rs)
put x (just true) (just (ls , rs)) = just (ls , x ∷ rs)

divide : Var j → List (Item j) → Maybe (Sides j)
divide i [] = just ([] , [])
divide i (x ∷ xs) = put (source x) (at (bits x) i) (divide i xs)

find : List (Var j) → List (Item j) → Maybe (Var j × Sides j)
find [] xs = nothing
find (i ∷ rest) xs with divide i xs
... | just (l@(x ∷ _) , r@(y ∷ _)) = just (i , l , r)
... | _ = find rest xs

select : Family (Block j) n → Maybe (Var j × Sides j)
select {j} as = find (positions j) (prepare as)
