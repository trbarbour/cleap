{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21E, closed cases with numbers written by hand, and wrong ways to count.
module CA21E.Controls where

open import Kics.Base
open import Kics.Runtime using (ID ; Tree ; ret ; fail ; choice ; search ; answers ; status ; exhausted ; cut)
open import CA14C.Program using (Keys)
open import CA14C.Project using (size)
open import CA19B.Plan using (tree)
open import CA18D.Word using (need)
open import CA20C.Ends using (ends)
open import CA20C.Partition using (Covers)
open import CA20C.Order using (assignments)
open import CA20C.Controls using (x ; y ; z ; xyz ; three ; sevens ; mixed ; again)
open import CA21E.Fates
open import CA21E.Exact

------------------------------------------------------------------------
-- 1. All three fates at once. `mixed` fails if x is false, succeeds if y is false, and
-- otherwise draws z, whose guard wants `true`.

mixed-fates : (count 3 xyz 0 [] (tree mixed) ≡ fates 0 0 8) × (count 3 xyz 1 [] (tree mixed) ≡ fates 0 4 4)
            × (count 3 xyz 2 [] (tree mixed) ≡ fates 2 4 2) × (count 3 xyz 3 [] (tree mixed) ≡ fates 3 5 0)
mixed-fates = refl , refl , refl , refl

mixed-status : (status (search 2 [] (tree mixed)) ≡ cut) × (status (search 3 [] (tree mixed)) ≡ exhausted)
mixed-status = refl , refl

mixed-covered : Covers 3 xyz [] (tree mixed)
mixed-covered = (inl tt , refl) , tt , (inr (inl tt) , refl) , tt , (inr (inr (inl tt)) , refl) , tt , tt

-- The guard on z is rejected for one of the two rows at fuel 3. The listed table agrees.
mixed-listed : (size (with-fate 3 xyz [] (tree mixed) mixed-covered 3 wins) ≡ 3) × (size (with-fate 3 xyz [] (tree mixed) mixed-covered 3 loses) ≡ 5)
  × (size (with-fate 3 xyz [] (tree mixed) mixed-covered 2 halts) ≡ 2)
mixed-listed = refl , refl , refl

-- Wrong: counting ends. There are four, and eight rows.
ends-counted : size (ends 3 [] (tree mixed)) ≡ 4
ends-counted = refl

------------------------------------------------------------------------
-- 2. Presets, repeated keys, keys that are never drawn

-- x was decided: half of the table is gone.
preset : (count 3 xyz 2 ((x , true) ∷ []) (tree mixed) ≡ fates 3 1 0) × (count 3 xyz 0 ((x , false) ∷ []) (tree mixed) ≡ fates 0 4 0)
preset = refl , refl

-- The request names x twice. Two assignments, not four.
repeated : (count 2 (x , x , tt) 1 [] (tree again) ≡ fates 2 0 0) × (count 3 (x , y , x , tt) 1 [] (tree again) ≡ fates 4 0 0)
repeated = refl , refl

-- The plan draws x twice under two names (`again`), and y is never drawn.
unused : (count 2 (x , y , tt) 1 [] (tree again) ≡ fates 4 0 0) × (answers (search 1 [] (tree again)) ≡ (false , false) ∷ (true , true) ∷ [])
unused = refl , refl

------------------------------------------------------------------------
-- 3. A constant result: eight assignments, four answers, one value

constant : (count 3 xyz 2 [] (tree sevens) ≡ fates 8 0 0) × (answers (search 2 [] (tree sevens)) ≡ 7 ∷ 7 ∷ 7 ∷ 7 ∷ [])
constant = refl , refl

-- Wrong: the number of answers is the number of assignments that succeed.
Answers-suffice : Set
Answers-suffice = (f : Nat) (t : Tree Nat) → winning (count 3 xyz f [] t) ≡ size (answers (search f [] t))
not-answers : Answers-suffice → ⊥
not-answers h with h 2 (tree sevens)
... | ()

------------------------------------------------------------------------
-- 4. A request that leaves out a drawn key: the numbers add up to too much, because one
-- row completes two ends. So coverage is needed.

uncovered : (count 1 (x , tt) 2 [] (tree three) ≡ fates 4 0 0) × (size (assignments 1 (x , tt) []) ≡ 2)
uncovered = refl , refl

-- The status needs no coverage.
status-anyway : count 0 tt 1 [] (tree three) ≡ fates 0 0 2
status-anyway = refl

------------------------------------------------------------------------
-- 5. A wide request with few ends: 64 keys, two of them drawn

binary : Nat → ID
binary zero    = []
binary (suc n) = next (binary n)
  where
  next : ID → ID
  next []          = false ∷ []
  next (false ∷ i) = true ∷ i
  next (true ∷ i)  = false ∷ next i

wide : (n : Nat) → Nat → Keys n
wide zero    k = tt
wide (suc n) k = binary k , wide n (suc k)

drawn : Tree Nat
drawn = choice (binary 5) fail (choice (binary 40) (ret 1) (ret 2))

wide-fates : (count 64 (wide 64 0) 1 [] drawn ≡ fates 0 9223372036854775808 9223372036854775808)
           × (count 64 (wide 64 0) 2 [] drawn ≡ fates 9223372036854775808 9223372036854775808 0)
           × (size (ends 2 [] drawn) ≡ 3)
wide-fates = refl , refl , refl
