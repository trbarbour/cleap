{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28P, closed cases with numbers written by hand, small triples of blocks against tables
-- of all rows, and wrong ways to count.
module CA28P.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13H.Language using (Val ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA18H.Lists using (total)
open import CA24K.Controls using (same-number)
open import CA27F.Controls using (x ; h ; one-of ; two-of ; atoms ; table ; different ; all-names)
open import CA27F.Union
open import CA28P.Three

private variable
  j : Nat

-- The three blocks, the pairs 12, 13 and 23, the triple, and the union
seen : Block j → Block j → Block j → Numbers × Nat
seen a b c = numbers-of a b c , in-any a b c

------------------------------------------------------------------------
-- 1. By hand. x is the older name of a block, h the newer one.

-- Three different blocks with the same image: 0 and 1
coincident : seen (one-of []) (one-of (x ≢ h ∷ [])) (block 3 (tt , inr (inr (inl tt))) []) ≡ (numbers 2 2 2 2 2 2 2 , 2)
coincident = refl

-- x is 1; h is 1; x and h differ. Each two blocks share one tuple, 11, 10 and 01, and no tuple is in all three.
pairwise : seen (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≢ h ∷ [])) ≡ (numbers 2 2 2 1 1 1 0 , 3)
pairwise = refl

-- With "x and h are equal" instead, all three share 11.
all-share : seen (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≐ h ∷ [])) ≡ (numbers 2 2 2 1 1 1 1 , 4)
all-share = refl

-- The hidden bit must be 1, 0, and different from the visible one. All three show 0 and 1.
hidden-collision : seen (one-of (h is true ∷ [])) (one-of (h is false ∷ [])) (one-of (h ≢ x ∷ [])) ≡ (numbers 2 2 2 2 2 2 2 , 2)
hidden-collision = refl

-- One block apart from the other two; one block with no tuple; and all three apart
partly : seen (one-of (x is true ∷ [])) (one-of (x is true ∷ [])) (one-of (x is false ∷ [])) ≡ (numbers 1 1 1 1 0 0 0 , 2)
partly = refl

one-empty : seen (one-of (h is true ∷ h is false ∷ [])) (one-of []) (one-of (x is true ∷ [])) ≡ (numbers 0 2 1 0 0 1 0 , 2)
one-empty = refl

apart : seen (two-of (x is true ∷ h is true ∷ [])) (two-of (x is true ∷ h is false ∷ [])) (two-of (x is false ∷ h is false ∷ [])) ≡ (numbers 1 1 1 0 0 0 0 , 3)
apart = refl

nothing-shown : (seen (block 1 tt []) (block 0 tt []) (block 1 tt []) ≡ (numbers 1 1 1 1 1 1 1 , 1))
              × (seen (block 1 tt (inl tt ≢ inl tt ∷ [])) (block 1 tt (inl tt ≢ inl tt ∷ [])) (block 1 tt (inl tt ≢ inl tt ∷ [])) ≡ (numbers 0 0 0 0 0 0 0 , 0))
nothing-shown = refl , refl

-- 16 selected names on each side, and each block fixes one of them: 2^15 tuples each
wide : seen (block 16 (all-names 16) (inl tt is true ∷ [])) (block 16 (all-names 16) (inr (inl tt) is true ∷ [])) (block 16 (all-names 16) (inr (inr (inl tt)) is true ∷ []))
     ≡ (numbers 32768 32768 32768 16384 16384 16384 8192 , 57344)
wide = refl

-- The sizes of what is solved: names, and conditions
extents : (extent (joint (two-of (x is true ∷ [])) (two-of (h is true ∷ []))) ≡ (4 , 4)) × (extent (triple (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≢ h ∷ []))) ≡ (6 , 7))
extents = refl , refl

------------------------------------------------------------------------
-- 2. All triples of these thirteen blocks, 2,197, against the rows of the three blocks. The table knows no classes.

small : List (Block 1)
small = one-of [] ∷ go atoms
  where
  go : Problem 2 → List (Block 1)
  go []       = []
  go (c ∷ cs) = one-of (c ∷ []) ∷ go cs

by-table : Block j → Block j → Block j → Nat
by-table {j} a b c = different j (table j a ++ (table j b ++ table j c))

wrong-at : (f g : Block 1 → Block 1 → Block 1 → Nat) → Nat
wrong-at f g = total (λ a → total (λ b → total (λ c → one (same-number (f a b c) (g a b c))) small) small) small
  where
  one : Bool → Nat
  one true  = 0
  one false = 1

all-small : (size small ≡ 13) × (wrong-at in-any by-table ≡ 0)
all-small = refl , refl

------------------------------------------------------------------------
-- 3. Wrong on purpose

-- The triple is forgotten: the pairs are taken off, and that is all.
without-triple : Block j → Block j → Block j → Nat
without-triple a b c = alone n - pairs n
  where n = numbers-of a b c

not-without-triple : without-triple (one-of []) (one-of []) (one-of []) ≡ in-any (one-of []) (one-of []) (one-of []) → ⊥
not-without-triple ()

without-triple-neighbour : without-triple (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≢ h ∷ [])) ≡ in-any (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≢ h ∷ []))
without-triple-neighbour = refl

-- The triple is guessed from the pairs: the smallest of the three numbers.
smaller : Nat → Nat → Nat
smaller zero    n       = 0
smaller (suc m) zero    = 0
smaller (suc m) (suc n) = suc (smaller m n)

guessed : Block j → Block j → Block j → Nat
guessed a b c = smaller (in-both a b) (smaller (in-both a c) (in-both b c))

not-guessed : guessed (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≢ h ∷ [])) ≡ tuples (triple (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≢ h ∷ []))) → ⊥
not-guessed ()

guessed-neighbour : guessed (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≐ h ∷ [])) ≡ tuples (triple (two-of (x is true ∷ [])) (two-of (h is true ∷ [])) (two-of (x ≐ h ∷ [])))
guessed-neighbour = refl
