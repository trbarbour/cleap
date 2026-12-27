{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27E, closed cases with rows written by hand, and what goes wrong. The names are CA24K's
-- a, b and c, of which c is the newest. A row is written with a first.
module CA27E.Controls where

open import Kics.Base
open import CA13H.Language using (Val ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA13H.Store using (Store ; start)
open import CA15C.Finite using (size)
open import CA21J.Tuples using (Selection ; picked)
open import CA24K.Classes using (as-row ; free-classes ; classes)
open import CA24K.Controls using (a ; b ; c ; ⟪_,_⟫)
open import CA27E.Exact
open import CA27E.Extend

row : Bool → Bool → Bool → Val 3
row p q r = ((tt , p) , q) , r

one : Bool → Val 1
one p = tt , p

only-a only-b : Selection 3 1
only-a = tt , a
only-b = tt , b

------------------------------------------------------------------------
-- 1. The rows of a tuple

-- A NEGATIVE SIGN: b is selected and a is its opposite. c is hidden.
negative : (rows-with 3 1 only-b (a ≢ b ∷ []) (one true) ≡ row false true false ∷ row false true true ∷ [])
         × (rows-with 3 1 only-b (a ≢ b ∷ []) (one false) ≡ row true false false ∷ row true false true ∷ [])
negative = refl , refl

-- Two signs on the way from a to c
two-signs : rows-with 3 2 ⟪ a , c ⟫ (a ≢ b ∷ b ≢ c ∷ []) ((tt , true) , true) ≡ row true false true ∷ []
two-signs = refl

-- A REPEATED SELECTION: two names are hidden, and the tuple has one bit twice.
repeated : rows-with 3 2 ⟪ b , b ⟫ [] ((tt , true) , true) ≡ row false true false ∷ row false true true ∷ row true true false ∷ row true true true ∷ []
repeated = refl

-- NOTHING IS SELECTED: all rows belong to the empty tuple.
nothing-selected : (rows-with 3 0 tt (a ≐ b ∷ []) tt ≡ row false false false ∷ row false false true ∷ row true true false ∷ row true true true ∷ [])
                 × (size (rows-with 3 0 tt [] tt) ≡ 8)
nothing-selected = refl , refl

-- CONFLICTING LITERALS, of one name and through a chain of signs: no row, and no number of hidden names
conflicting : (rows-with 3 1 only-b (a is true ∷ a is false ∷ []) (one true) ≡ []) × (hidden-classes 3 1 only-b (a is true ∷ a is false ∷ []) ≡ nothing)
            × (hidden-classes 3 1 only-b (a ≢ b ∷ b ≢ c ∷ a ≢ c ∷ []) ≡ nothing) × (hidden-classes 3 1 only-b (a ≢ b ∷ b ≢ c ∷ []) ≡ just 0)
conflicting = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. A tuple that no row shows. Its extensions are rows of the store, and they show another tuple.

free : Store 3
free = start 3

extend : {j : Nat} (s : Selection 3 j) → Val j → Val (hidden 3 j free (as-row 3 j s)) → Val 3
extend {j} s v = extension 3 j free (as-row 3 j s) v

not-shown : picked 3 2 ⟪ b , b ⟫ (extend ⟪ b , b ⟫ ((tt , true) , false) ((tt , true) , true)) ≡ ((tt , false) , false)
not-shown = refl
shown-once : picked 3 2 ⟪ b , b ⟫ (extend ⟪ b , b ⟫ ((tt , true) , true) ((tt , true) , true)) ≡ ((tt , true) , true)
shown-once = refl

------------------------------------------------------------------------
-- 3. Tuples and rows for each tuple, two numbers

numbers : {j : Nat} → Selection 3 j → Problem 3 → Maybe Nat × Maybe Nat
numbers {j} s ds = free-classes 3 j s ds , hidden-classes 3 j s ds

two-numbers : (numbers only-a [] ≡ (just 1 , just 2)) × (numbers ⟪ a , c ⟫ [] ≡ (just 2 , just 1)) × (numbers ⟪ a , a ⟫ [] ≡ (just 1 , just 2))
            × (numbers ⟪ a , c ⟫ (a ≐ b ∷ []) ≡ (just 2 , just 0)) × (numbers ⟪ a , c ⟫ (a ≐ b ∷ b ≐ c ∷ []) ≡ (just 1 , just 0))
            × (numbers {0} tt [] ≡ (just 0 , just 3)) × (numbers only-a (a is true ∷ []) ≡ (just 0 , just 2))
two-numbers = refl , refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 4. WEIGHTS. One fair bit for each hidden name gives each row of the tuple the same chance.
-- That is right for the weights only if these rows weigh the same.

Fair : (Val 3 → Nat) → Val 1 → Set
Fair weight v = (x y : Val 2) → weight (extend only-a v x) ≡ weight (extend only-a v y)

if-then : Bool → Nat → Nat → Nat
if-then true  m n = m
if-then false m n = n

constant by-hidden by-shown : Val 3 → Nat
constant  θ                   = 5
by-hidden (((_ , p) , q) , r) = if-then r 3 1
by-shown  (((_ , p) , q) , r) = if-then p 3 1

weighs : (Val 3 → Nat) → Val 1 → Nat
weighs = weight-of 3 1 free (as-row 3 1 only-a)

constant-fair : (v : Val 1) → Fair constant v
constant-fair v x y = refl
by-shown-fair : (v : Val 1) → Fair by-shown v
by-shown-fair (tt , true)  (_ , _) (_ , _) = refl
by-shown-fair (tt , false) (_ , _) (_ , _) = refl

-- By a hidden name: the two tuples weigh the same, but the four rows of one don't.
by-hidden-unfair : (v : Val 1) → Fair by-hidden v → ⊥
by-hidden-unfair v f with f ((tt , true) , true) ((tt , true) , false)
... | ()

-- By a selected name: the rows of one tuple weigh the same, but the two tuples don't.
weights : (weighs constant (one false) ≡ 20) × (weighs constant (one true) ≡ 20)
        × (weighs by-hidden (one false) ≡ 8) × (weighs by-hidden (one true) ≡ 8)
        × (weighs by-shown (one false) ≡ 4) × (weighs by-shown (one true) ≡ 12)
weights = refl , refl , refl , refl , refl , refl
