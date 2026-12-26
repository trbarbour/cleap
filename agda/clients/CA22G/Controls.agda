{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22G, closed cases with results written by hand, and wrong selectors refuted.
module CA22G.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; answers ; search ; decided)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA14C.Project using (size)
open import CA19B.Plan using (tree)
open import CA20C.Ends using (ends)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; three ; sevens ; mixed ; again)
open import CA20C.Order using (by-path)
open import CA22G.Success
open import CA22G.Exact

private variable
  A : Set

first : Nat → List Nat
first n = go n 0
  where
  go : Nat → Nat → List Nat
  go zero    k = []
  go (suc n) k = k ∷ go n (suc k)

------------------------------------------------------------------------
-- 1. Unequal branches. Of the rows with x true, two succeed at once and one of the other two
-- after a guard. The rows with x false all fail.

mixed-at : Nat → Nat → Maybe (Success 3 Nat)
mixed-at f = selected 3 xyz f [] (tree mixed)

mixed-three : map (mixed-at 3) (first 4)
  ≡ just (row true false false , (x , true) ∷ (y , false) ∷ [] , 0 , 2) ∷ just (row true false true , (x , true) ∷ (y , false) ∷ [] , 0 , 2)
  ∷ just (row true true true , (x , true) ∷ (y , true) ∷ (z , true) ∷ [] , 1 , 3) ∷ nothing ∷ []
mixed-three = refl

mixed-ranks : map (ranked 3 xyz 3 [] (tree mixed)) (row true false false ∷ row true false true ∷ row true true true ∷ row true true false ∷ row false false false ∷ [])
            ≡ just 0 ∷ just 1 ∷ just 2 ∷ nothing ∷ nothing ∷ []
mixed-ranks = refl

-- A halted row has no number yet, and with less fuel nothing succeeds.
stopped : (map (mixed-at 2) (first 3) ≡ just (row true false false , (x , true) ∷ (y , false) ∷ [] , 0 , 2) ∷ just (row true false true , (x , true) ∷ (y , false) ∷ [] , 0 , 2) ∷ nothing ∷ [])
        × (map (mixed-at 1) (first 2) ≡ nothing ∷ nothing ∷ []) × (ranked 3 xyz 2 [] (tree mixed) (row true true true) ≡ nothing)
stopped = refl , refl , refl

none-wins : (selected 3 xyz 2 [] (choice x fail (choice y fail (fail {A = Nat}))) 0 ≡ nothing) × (selected 3 xyz 0 [] (tree three) 0 ≡ nothing)
none-wins = refl , refl

------------------------------------------------------------------------
-- 2. Equal answers. Four answers 7, each with its own number, route and two rows

sevens-at : Nat → Maybe (Nat × Nat)
sevens-at k = mapped (λ s → snd (snd s)) (selected 3 xyz 2 [] (tree sevens) k)

four-sevens : map sevens-at (first 9) ≡ just (0 , 7) ∷ just (0 , 7) ∷ just (1 , 7) ∷ just (1 , 7) ∷ just (2 , 7) ∷ just (2 , 7) ∷ just (3 , 7) ∷ just (3 , 7) ∷ nothing ∷ []
four-sevens = refl

------------------------------------------------------------------------
-- 3. Repeated, decided and unused keys

rows-of : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → List (Maybe (Bits m))
rows-of m ws f δ t n = map (λ k → mapped fst (selected m ws f δ t k)) (first n)

repeated : (rows-of 2 (x , x , tt) 1 [] (tree again) 3 ≡ just (false , false , tt) ∷ just (true , true , tt) ∷ nothing ∷ [])
         × (ranked 2 (x , x , tt) 1 [] (tree again) (false , true , tt) ≡ nothing)
repeated = refl , refl

preset : rows-of 3 xyz 2 ((x , true) ∷ []) (tree mixed) 4 ≡ just (row true false false) ∷ just (row true false true) ∷ just (row true true true) ∷ nothing ∷ []
preset = refl

unused : rows-of 2 (z , x , tt) 1 [] (tree again) 5 ≡ just (false , false , tt) ∷ just (true , false , tt) ∷ just (false , true , tt) ∷ just (true , true , tt) ∷ nothing ∷ []
unused = refl

------------------------------------------------------------------------
-- 4. Wrong selectors

-- The two sides of a split are taken to have half of the successes each. The number of all
-- successes is right.
half : Nat → Nat
half (suc (suc n)) = suc (half n)
half _             = 0

by-halves  : (m : Nat) → Keys m → Nat → Decisions → Tree A → (count k : Nat) → Maybe (Bits m)
by-halvesC : Maybe Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → (count k : Nat) → Maybe (Bits m)
to-side    : Bool → (m : Nat) → Keys m → Nat → Decisions → ID → Tree A → Tree A → (count k : Nat) → Maybe (Bits m)
by-halves m ws f δ (ret _)        s k = mapped fst (selected m ws f δ (ret tt) k)
by-halves m ws f δ fail           s k = nothing
by-halves m ws f δ (choice i l r) s k = by-halvesC (decided i δ) m ws f δ i l r s k
by-halvesC (just false) m ws f       δ i l r s k = by-halves m ws f δ l s k
by-halvesC (just true)  m ws f       δ i l r s k = by-halves m ws f δ r s k
by-halvesC nothing      m ws zero    δ i l r s k = nothing
by-halvesC nothing      m ws (suc f) δ i l r s k = to-side (k < half s) m ws f δ i l r s k
to-side true  m ws f δ i l r s k = by-halves m ws f ((i , false) ∷ δ) l (half s) k
to-side false m ws f δ i l r s k = by-halves m ws f ((i , true) ∷ δ) r (half s) (k - half s)

Halves-right : Set
Halves-right = (t : Tree Nat) (k : Nat) → by-halves 3 xyz 3 [] t (size (successes 3 xyz [] 0 (ends 3 [] t))) k ≡ mapped fst (selected 3 xyz 3 [] t k)
not-halves : Halves-right → ⊥
not-halves h with h (tree mixed) 0
... | ()

-- Where the sides are equal it is right.
halves-neighbour : map (by-halves 3 xyz 2 [] (tree sevens) 8) (first 8) ≡ rows-of 3 xyz 2 [] (tree sevens) 8
halves-neighbour = refl

-- The number in the list of all rows, failures included, is another one.
Failures-counted : Set
Failures-counted = (k : Nat) → by-path 3 xyz [] (ends 3 [] (tree mixed)) ! k ≡ mapped fst (mixed-at 3 k)
not-failures : Failures-counted → ⊥
not-failures h with h 0
... | ()

------------------------------------------------------------------------
-- 5. Without coverage. The request leaves y out, so each row succeeds on two paths. It is
-- still served at each number of the list, and its rank is the first of them.

beside : Tree Nat
beside = choice y (ret 1) (ret 2)

uncovered : (rows-of 1 (x , tt) 1 [] beside 5 ≡ just (false , tt) ∷ just (true , tt) ∷ just (false , tt) ∷ just (true , tt) ∷ nothing ∷ [])
          × (map (ranked 1 (x , tt) 1 [] beside) ((false , tt) ∷ (true , tt) ∷ []) ≡ just 0 ∷ just 1 ∷ [])
uncovered = refl , refl
