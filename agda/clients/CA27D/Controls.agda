{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27D, closed cases with numbers written by hand, and what goes wrong without a part of it.
module CA27D.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions)
open import CA11C.Compressed using (at ; leaf ; put)
open import CA11C.Size using (nodes ; bits)
open import CA13A.Trees using (next-name)
open import CA14C.Program using (Keys ; Bits ; Guards ; Var ; var ; bit ; _≐_ ; _≠_)
open import CA15A.Solve using (by-store)
open import CA18D.Word using (length ; need)
open import CA19B.Told using (solved)
open import CA26E.Pairs using (told)
open import CA20C.Controls using (x ; y ; z)
open import CA27D.Cost
open import CA27D.Exact using (first-in)
open import CA27D.Index

p₀ : {n : Nat} → Var (suc n)
p₁ : {n : Nat} → Var (suc (suc n))
p₂ : {n : Nat} → Var (suc (suc (suc n)))
p₃ : {n : Nat} → Var (suc (suc (suc (suc n))))
p₀ = inl tt
p₁ = inr p₀
p₂ = inr p₁
p₃ = inr p₂

------------------------------------------------------------------------
-- 1. The conditions. Positions of an open key are bound to its first one, and those of a decided
-- key to its bit, each time that it comes.

xyxx : Keys 4
xyxx = x , y , x , x , tt

by-hand : (indexed 4 [] xyxx ≡ var p₀ ≐ var p₂ ∷ var p₀ ≐ var p₃ ∷ [])
        × (indexed 4 ((x , true) ∷ []) xyxx ≡ bit true ≐ var p₀ ∷ bit true ≐ var p₂ ∷ bit true ≐ var p₃ ∷ [])
        × (indexed 4 ((y , false) ∷ []) xyxx ≡ bit false ≐ var p₁ ∷ var p₀ ≐ var p₂ ∷ var p₀ ≐ var p₃ ∷ [])
        × (indexed 0 ((y , false) ∷ []) tt ≡ [])
by-hand = refl , refl , refl , refl

-- The newest decision counts, as in the runtime.
newest-first : indexed 1 ((x , false) ∷ (x , true) ∷ []) (x , tt) ≡ bit false ≐ var p₀ ∷ []
newest-first = refl

------------------------------------------------------------------------
-- 2. The index at each prefix, for three keys: x was decided

xyx : Keys 3
xyx = x , y , x , tt

δ₁ : Decisions
δ₁ = (x , true) ∷ []

at-each-prefix : (at (prefix 0 3 δ₁ xyx) x ≡ just (bit true)) × (at (prefix 0 3 δ₁ xyx) y ≡ nothing)
               × (at (prefix 1 3 δ₁ xyx) y ≡ nothing) × (at (prefix 2 3 δ₁ xyx) y ≡ just (var p₁))
               × (at (prefix 3 3 δ₁ xyx) x ≡ just (bit true)) × (at (prefix 3 3 δ₁ xyx) z ≡ nothing)
               × (at (prefix 1 3 [] xyx) x ≡ just (var p₀)) × (at (prefix 3 3 [] xyx) x ≡ just (var p₀))
at-each-prefix = refl , refl , refl , refl , refl , refl , refl , refl

questions : (preset-of (at (index 3 δ₁ xyx) x) ≡ just true) × (first-of (at (index 3 δ₁ xyx) x) ≡ nothing)
          × (preset-of (at (index 3 δ₁ xyx) y) ≡ nothing) × (first-of (at (index 3 δ₁ xyx) y) ≡ just p₁)
questions = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. The rows

row : Bool → Bool → Bool → Bits 3
row a b c = a , b , c , tt

rows-by-hand : (solved-by-index 3 [] xyx [] ≡ row false false false ∷ row false true false ∷ row true false true ∷ row true true true ∷ [])
             × (solved-by-index 3 δ₁ xyx [] ≡ row true false true ∷ row true true true ∷ [])
             × (solved-by-index 3 [] xyx (var p₀ ≠ var p₂ ∷ []) ≡ [])
rows-by-hand = refl , refl , refl

------------------------------------------------------------------------
-- 4. Counts: conditions, writes, bits compared by the questions, nodes and bits kept

record Counts : Set where
  constructor counts
  field
    told-now writes-now asked-bits kept-nodes kept-bits : Nat

counted : (n : Nat) → Decisions → Keys n → Counts
counted n δ ks = counts (length (indexed n δ ks)) (writes n δ ks) (asking n δ ks) (nodes (index n δ ks)) (bits (index n δ ks))

-- The names 1, 2, 3, … in binary, lowest bit first
from : (n : Nat) → ID → Keys n
from zero    i = tt
from (suc n) i = i , from n (next-name i)

copies : (n : Nat) → ID → Keys n
copies zero    i = tt
copies (suc n) i = i , copies n i

one-bit : ID
one-bit = true ∷ []

zeros : Nat → ID → ID
zeros zero    i = i
zeros (suc n) i = false ∷ zeros n i

-- Eight positions. With all pairs, as CA19B told them before CA28A, there are 28 conditions for one key, and 0 if all keys differ.
eight : (counted 8 [] (from 8 one-bit) ≡ counts 0 8 16 11 2) × (counted 8 [] (copies 8 one-bit) ≡ counts 7 1 14 1 1)
      × (length (told 8 [] (from 8 one-bit)) ≡ 0) × (length (told 8 [] (copies 8 one-bit)) ≡ 28)
eight = refl , refl , refl , refl

-- WIDELY SPACED NAMES: 2^20, 2^21, 2^22 and 2^23. Four names
-- of 90 bits together make seven nodes with 21 bits. A table up to the largest name would have 8,388,609 places.
spaced : Keys 4
spaced = zeros 20 one-bit , zeros 21 one-bit , zeros 22 one-bit , zeros 23 one-bit , tt

far-apart : counted 4 [] spaced ≡ counts 0 4 66 7 21
far-apart = refl

-- With 2^20 decided, the open key 2^21 parts from it at bit 21. The question compares 21 bits. The write does so again,
-- and goes through them once more to copy the 20 that they share.
parted : (asking 1 ((zeros 20 one-bit , false) ∷ []) (zeros 21 one-bit , tt) ≡ 21) × (writing 1 ((zeros 20 one-bit , false) ∷ []) (zeros 21 one-bit , tt) ≡ 42)
parted = refl , refl

------------------------------------------------------------------------
-- 5. What goes wrong

-- An index that forgets the decisions
without-presets : (n : Nat) → Decisions → Keys n → Guards n
without-presets n δ ks = indexed n [] ks

presets-needed : (length (by-store 3 (without-presets 3 δ₁ xyx)) ≡ 4) × (length (by-store 3 (indexed 3 δ₁ xyx)) ≡ 2)
presets-needed = refl , refl

-- One condition for each key instead of one for each position: the second position of a decided key is then free.
told-once : Guards 3
told-once = bit true ≐ var p₀ ∷ []

each-place-needed : (length (by-store 3 told-once) ≡ 4) × (length (by-store 3 (indexed 3 δ₁ xyx)) ≡ 2) × (indexed 3 δ₁ (x , y , z , tt) ≡ told-once)
each-place-needed = refl , refl , refl
