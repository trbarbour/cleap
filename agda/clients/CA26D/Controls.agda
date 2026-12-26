{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26D, closed cases with numbers written by hand, and wrong ways to count refuted.
module CA26D.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions ; answers ; status ; search ; exhausted ; cut)
open import CA14C.Program using (Keys ; Guards ; Term ; var ; bit ; _≐_ ; _≠_ ; program)
open import CA15A.Solve using (store)
open import CA15B.Count using (twice^)
open import CA15C.Finite using (size)
open import CA18D.Word using (need)
open import CA19B.Plan using (block)
open import CA20C.Controls using (x ; y ; z ; xyz)
open import CA20C.Partition using (Asks-only)
open import CA23F.Truth using (final)
open import CA26D.Count
open import CA26D.Listed using (all-shown ; different)
open import CA26D.Exact using (answered)

------------------------------------------------------------------------
-- 1. Three positions with three keys

a b c : Term 3
a = var (inl tt)
b = var (inr (inl tt))
c = var (inr (inr (inl tt)))

only-a : Chosen 3 1
only-a = tt , inl tt

a-and-c a-twice : Chosen 3 2
a-and-c = only-a , inr (inr (inl tt))
a-twice = only-a , inl tt

-- What the walk says: tuples, solutions, and the assignments of a caller that asks for the keys
-- `ws`. Then the same three from lists: the different tuples, all of them, and CA23F's table.
walked by-lists : (m : Nat) → Keys m → (n j : Nat) → Chosen n j → Decisions → Keys n → Guards n → Nat × (Nat × Nat)
walked   m ws n j s δ ks gs = let k = counted m ws n j s δ ks gs in tuples k , (solutions k , assignments k)
by-lists m ws n j s δ ks gs = size (different n j s δ ks gs) , (size (all-shown n j s δ ks gs) , final m ws δ (block n ks gs λ _ → 1))

Both : (m : Nat) → Keys m → (n j : Nat) → Chosen n j → Decisions → Keys n → Guards n → Nat × (Nat × Nat) → Set
Both m ws n j s δ ks gs k = (walked m ws n j s δ ks gs ≡ k) × (by-lists m ws n j s δ ks gs ≡ k)

-- A free position that isn't chosen adds solutions and no tuple.
unselected : Both 3 xyz 3 1 only-a [] xyz [] (2 , 8 , 8) × Both 3 xyz 3 2 a-and-c [] xyz [] (4 , 8 , 8)
unselected = (refl , refl) , (refl , refl)

-- a = b and b = c make a and c equal, and b isn't chosen.
through-hidden : Both 3 xyz 3 2 a-and-c [] xyz (a ≐ b ∷ []) (4 , 4 , 4) × Both 3 xyz 3 2 a-and-c [] xyz (a ≐ b ∷ b ≐ c ∷ []) (2 , 2 , 2)
through-hidden = (refl , refl) , (refl , refl)

-- A bit and its complement are one class.
complement : Both 3 xyz 3 2 a-and-c [] xyz (a ≠ c ∷ []) (2 , 4 , 4)
complement = refl , refl

same-place : Both 3 xyz 3 2 a-twice [] xyz [] (2 , 8 , 8)
same-place = refl , refl

-- No position chosen: one tuple if a row passes, and none in a contradiction.
nothing-chosen : Both 3 xyz 3 0 tt [] xyz [] (1 , 8 , 8) × Both 3 xyz 3 0 tt [] xyz (a ≐ b ∷ a ≠ b ∷ []) (0 , 0 , 0)
nothing-chosen = (refl , refl) , (refl , refl)

contradiction : Both 3 xyz 3 2 a-and-c [] xyz (a ≐ b ∷ b ≐ c ∷ a ≠ c ∷ []) (0 , 0 , 0) × Both 3 xyz 3 1 only-a [] xyz (a ≐ bit true ∷ []) (1 , 4 , 4)
contradiction = (refl , refl) , (refl , refl)

no-position : Both 0 tt 0 0 tt [] tt [] (1 , 1 , 1) × Both 0 tt 0 0 tt [] tt (bit true ≐ bit false ∷ []) (0 , 0 , 0)
no-position = (refl , refl) , (refl , refl)

------------------------------------------------------------------------
-- 2. Repeated and decided keys. The positions 0 and 2 have one key.

xyx : Keys 3
xyx = x , y , x , tt

repeated : Both 3 xyz 3 2 a-and-c [] xyx [] (2 , 4 , 8) × Both 3 xyz 3 2 a-and-c [] xyx (a ≠ c ∷ []) (0 , 0 , 0)
repeated = (refl , refl) , (refl , refl)

decided-key : Both 3 xyz 3 2 a-and-c ((x , true) ∷ []) xyz [] (2 , 4 , 4) × Both 3 xyz 3 2 a-and-c ((x , true) ∷ []) xyz (a ≠ c ∷ []) (1 , 2 , 2)
            × Both 3 xyz 3 2 a-and-c ((x , true) ∷ []) xyx (a ≐ bit false ∷ []) (0 , 0 , 0)
decided-key = (refl , refl) , (refl , refl) , (refl , refl)

------------------------------------------------------------------------
-- 3. More keys of the caller: more assignments, and the same tuples

w : Keys 4
w = x , y , z , (true ∷ true ∷ []) , tt

outside-keys : Both 3 xyz 3 2 a-and-c [] xyz (a ≐ b ∷ []) (4 , 4 , 4) × Both 4 w 3 2 a-and-c [] xyz (a ≐ b ∷ []) (4 , 4 , 8)
outside-keys = (refl , refl) , (refl , refl)

-- Without z the request doesn't name an open key of the block, and the last number is wrong. The other two are right.
short-request : (walked 2 (x , y , tt) 3 1 only-a [] xyz [] ≡ (2 , 8 , 8)) × (by-lists 2 (x , y , tt) 3 1 only-a [] xyz [] ≡ (2 , 8 , 4))
short-request = refl , refl

not-asked : Asks-only 2 (x , y , tt) [] (block 3 xyz [] λ _ → 1) → ⊥
not-asked h with h (inr (inr (inl tt)))
... | inl (inl tt , ())
... | inl (inr (inl tt) , ())
... | inr ()

-- Large numbers are no trouble, since no row is made.
large : (tuples (just (factors 64 6 1)) ≡ 18446744073709551616) × (solutions (just (factors 64 6 1)) ≡ 1180591620717411303424)
large = refl , refl

------------------------------------------------------------------------
-- 4. The search pays for all three keys, though one position is chosen.

at : Nat → Nat × _
at f = size (answered 3 1 only-a [] xyz [] f) , status (search f [] (program 3 xyz [] (shown 3 1 only-a)))

searched : (need 3 [] xyz ≡ 3) × (at 2 ≡ (0 , cut)) × (at 3 ≡ (2 , exhausted)) × (size (answers (search 3 [] (program 3 xyz [] (shown 3 1 only-a)))) ≡ 8)
searched = refl , refl , refl , refl

------------------------------------------------------------------------
-- 5. Wrong ways to count

-- One factor for each coordinate
by-coordinates : Nat → Nat
by-coordinates j = twice^ j

not-coordinates : by-coordinates 2 ≡ different-tuples 3 2 a-and-c [] xyz (a ≠ c ∷ []) → ⊥
not-coordinates ()

-- The solver isn't told about keys. Then the two places of x are free from each other.
without-keys : (n j : Nat) → Chosen n j → Guards n → Nat
without-keys n j s gs = tuples (factors-in 0 tt n j s [] (names n) (store n gs))
  where
  names : (n : Nat) → Keys n
  names zero    = tt
  names (suc n) = x , names n

keys-matter : (without-keys 3 2 a-and-c [] ≡ 4) × (different-tuples 3 2 a-and-c [] xyx [] ≡ 2) × (without-keys 3 2 a-and-c [] ≡ different-tuples 3 2 a-and-c [] xyz [])
keys-matter = refl , refl , refl

-- A contradiction as "no class" would leave one tuple.
no-class : Nat → Nat
no-class j = twice^ 0

not-one : no-class 2 ≡ different-tuples 3 2 a-and-c [] xyx (a ≠ c ∷ []) → ⊥
not-one ()
