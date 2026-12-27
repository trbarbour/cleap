{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27F, the part that runs: how many different tuples two blocks show together. A block
-- is CA24K's: conditions on names of its own, and j selected names. The j positions, in their
-- order, are the interface that the two blocks share. The tuples that both show are those of
-- one more block: the names of the two side by side, all conditions of both, and one equation
-- for each position. So three numbers of CA24K's are enough. No tuple is listed, and no proof
-- is here.
module CA27F.Union where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Var ; _≐_ ; Problem)
open import CA15D.Rows using (map)
open import CA18C.Regions using (top-var)
open import CA19D.Spec using (rename ; skip)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (free-classes)

record Block (j : Nat) : Set where
  constructor block
  field
    names    : Nat
    selected : Selection names j
    says     : Problem names
open Block public

-- The names of the second block are the newer ones. `older` and `newer` have no name in common.
older : (w₁ w₂ : Nat) → Var w₁ → Var (w₂ + w₁)
older w₁ w₂ = skip w₂

newer : (w₁ w₂ : Nat) → Var w₂ → Var (w₂ + w₁)
newer w₁ w₂ = top-var w₁ w₂

moved : {w w′ : Nat} → (Var w → Var w′) → (j : Nat) → Selection w j → Selection w′ j
moved f zero    s       = tt
moved f (suc j) (s , x) = moved f j s , f x

equations : (w j : Nat) → (s t : Selection w j) → Problem w
equations w zero    s       t       = []
equations w (suc j) (s , x) (t , y) = (x ≐ y) ∷ equations w j s t

-- What both blocks say, about names kept apart, and that their tuples are the same
joint : {j : Nat} → Block j → Block j → Block j
joint {j} (block w₁ s₁ ds₁) (block w₂ s₂ ds₂) = block (w₂ + w₁) left
  (equations (w₂ + w₁) j left (moved (newer w₁ w₂) j s₂) ++ (map (rename (older w₁ w₂)) ds₁ ++ map (rename (newer w₁ w₂)) ds₂))
  where left = moved (older w₁ w₂) j s₁

-- CA24K's `power`, with each half computed once. Its own definition makes 2^c in 2^c steps
-- where equal calls aren't shared, as in Agda's checker.
power-of : Nat → Nat
power-of zero    = 1
power-of (suc c) = double (power-of c)
  where
  double : Nat → Nat
  double n = n + n

power-or-none : Maybe Nat → Nat
power-or-none nothing  = 0
power-or-none (just c) = power-of c

-- How many tuples: of one block, of both at once, and of at least one
tuples : {j : Nat} → Block j → Nat
tuples {j} (block w s ds) = power-or-none (free-classes w j s ds)

in-both : {j : Nat} → Block j → Block j → Nat
in-both a b = tuples (joint a b)

in-either : {j : Nat} → Block j → Block j → Nat
in-either a b = (tuples a + tuples b) - in-both a b
