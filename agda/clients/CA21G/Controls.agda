{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21G, closed cases with results written by hand, and a wrong selector refuted.
module CA21G.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA19B.Plan using (tree)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA20C.Order using (by-path)
open import CA20C.Controls using (x ; y ; z ; row ; xyz ; three ; mixed ; again)
open import CA21G.Position
open import CA21G.Exact

private variable
  A B : Set

fst-of : Maybe (A × B) → Maybe A
fst-of (just (a , _)) = just a
fst-of nothing        = nothing

first : Nat → List Nat
first n = go n 0
  where
  go : Nat → Nat → List Nat
  go zero    k = []
  go (suc n) k = k ∷ go n (suc k)

------------------------------------------------------------------------
-- 1. The review's three bits: each position, with route and fate, and one past the end

three-at : Nat → Maybe (Place 3 Nat)
three-at = selected 3 xyz 2 [] (tree three)

three-places : map three-at (first 9)
  ≡ just (row false false false , (x , false) ∷ (y , false) ∷ [] , won 0) ∷ just (row false false true , (x , false) ∷ (y , false) ∷ [] , won 0)
  ∷ just (row false true false , (x , false) ∷ (y , true) ∷ [] , won 1) ∷ just (row false true true , (x , false) ∷ (y , true) ∷ [] , won 1)
  ∷ just (row true false false , (x , true) ∷ (z , false) ∷ [] , won 2) ∷ just (row true true false , (x , true) ∷ (z , false) ∷ [] , won 2)
  ∷ just (row true false true , (x , true) ∷ (z , true) ∷ [] , won 3) ∷ just (row true true true , (x , true) ∷ (z , true) ∷ [] , won 3)
  ∷ nothing ∷ []
three-places = refl

three-rank : Bits 3 → Maybe Nat
three-rank = ranked 3 xyz 2 [] (tree three)

-- The rows in lexicographic order. Two of them exchange their places.
three-ranks : map three-rank (row false false false ∷ row false false true ∷ row false true false ∷ row false true true
                            ∷ row true false false ∷ row true false true ∷ row true true false ∷ row true true true ∷ [])
            ≡ just 0 ∷ just 1 ∷ just 2 ∷ just 3 ∷ just 4 ∷ just 6 ∷ just 5 ∷ just 7 ∷ []
three-ranks = refl

-- Wrong: the row at that position of the lexicographic table. It never looks at the tree.
lexicographic-at : (m : Nat) → Keys m → Decisions → Nat → Maybe (Bits m)
lexicographic-at m ws δ k = only-if (k < block m δ ws) (row-at m δ ws k)

Lexicographic-right : Set
Lexicographic-right = (t : Tree Nat) (k : Nat) → lexicographic-at 3 xyz [] k ≡ by-path 3 xyz [] (ends 2 [] t) ! k
not-lexicographic : Lexicographic-right → ⊥
not-lexicographic h with h (tree three) 5
... | ()

-- It is right at the first five positions and at the last.
lexicographic-neighbours : (map (lexicographic-at 3 xyz []) (first 5) ≡ map (λ k → by-path 3 xyz [] (ends 2 [] (tree three)) ! k) (first 5))
                         × (lexicographic-at 3 xyz [] 7 ≡ by-path 3 xyz [] (ends 2 [] (tree three)) ! 7)
lexicographic-neighbours = refl , refl

------------------------------------------------------------------------
-- 2. Repeated, decided and unused keys

rows-of : (m : Nat) → Keys m → Nat → Decisions → Tree A → Nat → List (Maybe (Bits m))
rows-of m ws f δ t n = map (λ k → fst-of (selected m ws f δ t k)) (first n)

-- The request names x twice, so there are two rows. A row with two different bits has no rank.
repeated : (rows-of 2 (x , x , tt) 1 [] (tree again) 3 ≡ just (false , false , tt) ∷ just (true , true , tt) ∷ nothing ∷ [])
         × (map (ranked 2 (x , x , tt) 1 [] (tree again)) ((false , false , tt) ∷ (true , true , tt) ∷ (false , true , tt) ∷ []) ≡ just 0 ∷ just 1 ∷ nothing ∷ [])
repeated = refl , refl

-- x was decided. A row against that decision has no rank.
preset : (rows-of 3 xyz 1 ((x , true) ∷ []) (tree three) 5 ≡ just (row true false false) ∷ just (row true true false) ∷ just (row true false true) ∷ just (row true true true) ∷ nothing ∷ [])
       × (map (ranked 3 xyz 1 ((x , true) ∷ []) (tree three)) (row true false true ∷ row false false true ∷ []) ≡ just 2 ∷ nothing ∷ [])
preset = refl , refl

-- z is never drawn, and comes first in the request.
unused : rows-of 2 (z , x , tt) 1 [] (tree again) 5 ≡ just (false , false , tt) ∷ just (true , false , tt) ∷ just (false , true , tt) ∷ just (true , true , tt) ∷ nothing ∷ []
unused = refl

------------------------------------------------------------------------
-- 3. Failures and halts have positions, too

mixed-places : map (selected 3 xyz 2 [] (tree mixed)) (first 9)
  ≡ just (row false false false , (x , false) ∷ [] , lost) ∷ just (row false false true , (x , false) ∷ [] , lost)
  ∷ just (row false true false , (x , false) ∷ [] , lost) ∷ just (row false true true , (x , false) ∷ [] , lost)
  ∷ just (row true false false , (x , true) ∷ (y , false) ∷ [] , won 2) ∷ just (row true false true , (x , true) ∷ (y , false) ∷ [] , won 2)
  ∷ just (row true true false , (x , true) ∷ (y , true) ∷ [] , halted) ∷ just (row true true true , (x , true) ∷ (y , true) ∷ [] , halted)
  ∷ nothing ∷ []
mixed-places = refl

-- With no fuel the order is the table's. The halted split isn't looked at.
no-fuel : map (λ k → fst-of (selected 3 xyz 0 [] (tree three) k)) (first 8) ≡ map (lexicographic-at 3 xyz []) (first 8)
no-fuel = refl

------------------------------------------------------------------------
-- 4. Without coverage the sizes are wrong: the request leaves y out. The list has four rows,
-- and the selector serves two.

uncovered : (by-path 1 (x , tt) [] (ends 2 [] (choice y (ret 1) (ret 2))) ≡ (false , tt) ∷ (true , tt) ∷ (false , tt) ∷ (true , tt) ∷ [])
          × (rows-of 1 (x , tt) 2 [] (choice y (ret 1) (ret 2)) 4 ≡ just (false , tt) ∷ just (true , tt) ∷ nothing ∷ nothing ∷ [])
uncovered = refl , refl

------------------------------------------------------------------------
-- 5. A request of 64 keys, computed inside Agda: the first position and the last

private
  next : ID → ID
  next []          = false ∷ []
  next (false ∷ i) = true ∷ i
  next (true ∷ i)  = false ∷ next i

binary : Nat → ID
binary zero    = []
binary (suc n) = next (binary n)

wide : (n : Nat) → Nat → Keys n
wide zero    k = tt
wide (suc n) k = binary k , wide n (suc k)

drawn : Tree Nat
drawn = choice (binary 5) (ret 1) (choice (binary 40) fail (ret 2))

wide-at : Nat → Maybe (End Nat)
wide-at k = go (selected 64 (wide 64 0) 2 [] drawn k)
  where
  go : Maybe (Place 64 Nat) → Maybe (End Nat)
  go (just (_ , e)) = just e
  go nothing        = nothing

wide-ends : (wide-at 0 ≡ just ((binary 5 , false) ∷ [] , won 1))
          × (wide-at 9223372036854775807 ≡ just ((binary 5 , false) ∷ [] , won 1))
          × (wide-at 9223372036854775808 ≡ just ((binary 5 , true) ∷ (binary 40 , false) ∷ [] , lost))
          × (wide-at 18446744073709551615 ≡ just ((binary 5 , true) ∷ (binary 40 , true) ∷ [] , won 2))
          × (wide-at 18446744073709551616 ≡ nothing)
wide-ends = refl , refl , refl , refl , refl
