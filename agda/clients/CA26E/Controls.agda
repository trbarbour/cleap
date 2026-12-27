{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26E, closed cases with numbers written by hand, and what goes wrong without the links.
module CA26E.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA14C.Program using (Keys ; Bits ; Guards ; Var ; var ; bit ; _≐_ ; _≠_)
open import CA15A.Solve using (by-store)
open import CA15C.Finite using (size)
open import CA18D.Word using (need)
open import CA26E.Pairs using (told ; told-bits ; solved-by-pairs)
open import CA20C.Controls using (x ; y ; z)
open import CA26E.Linked

------------------------------------------------------------------------
-- 1. Six positions. How many conditions CA19B told and how many are told here; how many keys are
-- compared here, where it compared 15 pairs; and the price.

p₀ : {n : Nat} → Var (suc n)
p₁ : {n : Nat} → Var (suc (suc n))
p₂ : {n : Nat} → Var (suc (suc (suc n)))
p₃ : {n : Nat} → Var (suc (suc (suc (suc n))))
p₀ = inl tt
p₁ = inr p₀
p₂ = inr p₁
p₃ = inr p₂

numbers : (n : Nat) → Decisions → Keys n → Nat × (Nat × (Nat × Nat))
numbers n δ ks = size (told n δ ks) , (size (linked n δ ks) , (compared n δ ks , need n δ ks))

k₃ k₄ k₅ : ID
k₃ = true ∷ true ∷ []
k₄ = false ∷ true ∷ []
k₅ = true ∷ false ∷ []

one-key different-keys in-turns grouped : Keys 6
one-key        = x , x , x , x , x , x , tt
different-keys = x , y , z , k₃ , k₄ , k₅ , tt
in-turns    = x , y , z , x , y , z , tt
grouped        = x , x , y , y , z , z , tt

six : (numbers 6 [] one-key ≡ (15 , 5 , 5 , 1)) × (numbers 6 [] different-keys ≡ (0 , 0 , 15 , 6))
    × (numbers 6 [] in-turns ≡ (3 , 3 , 3 + (3 + 2 + 1) , 3)) × (numbers 6 [] grouped ≡ (3 , 3 , 1 + 1 + 1 + 2 + 1 , 3))
    × (pairs 6 ≡ 15)
six = refl , refl , refl , refl , refl

-- Three places of two keys each: 3 pairs each before, 2 links each now.
threes : (numbers 6 [] (x , y , x , y , x , y , tt) ≡ (6 , 4 , 1 + 2 + 1 + 2 + 1 , 2)) × (numbers 0 [] tt ≡ (0 , 0 , 0 , 0))
threes = refl , refl

-- A link goes to the first position, and not to the one before.
star : linked 4 [] (x , y , x , x , tt) ≡ var p₀ ≐ var p₂ ∷ var p₀ ≐ var p₃ ∷ []
star = refl

------------------------------------------------------------------------
-- 2. Decided keys. Each position gets the bit itself and no link, and no key is compared for it.

preset : (linked 3 ((x , true) ∷ []) (x , y , x , tt) ≡ bit true ≐ var p₀ ∷ bit true ≐ var p₂ ∷ [])
       × (numbers 3 ((x , true) ∷ []) (x , y , x , tt) ≡ (3 , 2 , 0 , 1))
       × (numbers 6 ((x , true) ∷ []) one-key ≡ (21 , 6 , 0 , 0)) × (numbers 6 ((x , true) ∷ []) in-turns ≡ (5 , 4 , 1 + 2 + 1 , 2))
preset = refl , refl , refl , refl

-- The decision that was made last counts, as in the runtime.
latest : linked 1 ((x , false) ∷ (x , true) ∷ []) (x , tt) ≡ bit false ≐ var p₀ ∷ []
latest = refl

------------------------------------------------------------------------
-- 3. The rows, by hand

xyx : Keys 3
xyx = x , y , x , tt

row : Bool → Bool → Bool → Bits 3
row a b c = a , b , c , tt

rows-by-hand : (solved-by-links 3 [] xyx [] ≡ row false false false ∷ row false true false ∷ row true false true ∷ row true true true ∷ [])
             × (solved-by-links 3 [] xyx (var p₀ ≐ var p₁ ∷ []) ≡ row false false false ∷ row true true true ∷ [])
             × (solved-by-links 3 [] xyx (var p₀ ≠ var p₂ ∷ []) ≡ [])
             × (solved-by-links 3 ((x , true) ∷ []) xyx [] ≡ row true false true ∷ row true true true ∷ [])
             × (solved-by-links 3 ((x , true) ∷ []) xyx (var p₂ ≐ bit false ∷ []) ≡ [])
rows-by-hand = refl , refl , refl , refl , refl

as-before : (solved-by-pairs 3 [] xyx [] ≡ solved-by-links 3 [] xyx []) × (solved-by-pairs 6 [] one-key [] ≡ solved-by-links 6 [] one-key [])
as-before = refl , refl

------------------------------------------------------------------------
-- 4. What goes wrong

-- No condition for repeated keys: only the presets are told.
without-links : (n : Nat) → Decisions → Keys n → Guards n → List (Bits n)
without-links n δ ks gs = by-store n (told-bits n δ ks ++ gs)

-- Four rows more, and a contradiction isn't seen.
links-needed : (size (without-links 3 [] xyx []) ≡ 8) × (size (solved-by-links 3 [] xyx []) ≡ 4)
             × (size (without-links 3 [] xyx (var p₀ ≠ var p₂ ∷ [])) ≡ 4) × (size (solved-by-links 3 [] xyx (var p₀ ≠ var p₂ ∷ [])) ≡ 0)
links-needed = refl , refl , refl , refl

-- They can be left out where every repeated key was decided.
decided-anyway : without-links 3 ((x , true) ∷ []) xyx [] ≡ solved-by-links 3 ((x , true) ∷ []) xyx []
decided-anyway = refl

-- Links alone, without the presets
without-presets : (n : Nat) → Keys n → Guards n → List (Bits n)
without-presets n ks gs = by-store n (linked n [] ks ++ gs)

presets-needed : (size (without-presets 3 xyx []) ≡ 4) × (size (solved-by-links 3 ((x , true) ∷ []) xyx []) ≡ 2)
presets-needed = refl , refl
