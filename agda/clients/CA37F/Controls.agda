{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37F, closed cases with numbers written by hand. The ledger is what CA36R's step leaves when nothing else counts before it.
module CA37F.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to ; fresh)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA33D.Classes using (all-singles)
open import CA33D.Controls using (known-with)
open import CA35E.Controls using (three ; x ; y ; z)
open import CA36E.Controls using (five-points)
open import CA36E.Quads using (Five ; five)
open import CA36F.Batch using (by-frequency)
open import CA36R.Client using (State ; Stand ; settled ; too-many ; ledger ; answers ; limits ; stand ; module Turns)
open import CA36R.Controls using (from-nothing)
open import CA37F.Anchor

private variable
  j n : Nat

private
  q₁ q₂ q₃ q₄ q₅ : Var 5
  q₅ = inl tt
  q₄ = inr (inl tt)
  q₃ = inr (inr (inl tt))
  q₂ = inr (inr (inr (inl tt)))
  q₁ = inr (inr (inr (inr (inl tt))))

-- With all pairs and triples, and so many fours
looked : Family (Block j) n → Nat → Extent → List Nat → Maybe (Found n)
looked as b₄ x rs = search (each tuples as) (ledger s) (answers s) x rs
  where s = from-nothing as ((100 , b₄) ∷ [])

-- An anchor isn't among its others, and each choice comes once.
two-of-three : choices 2 (q₁ ∷ q₂ ∷ q₃ ∷ []) [] ≡ (q₂ ∷ q₁ ∷ [] , q₃ ∷ []) ∷ (q₃ ∷ q₁ ∷ [] , q₂ ∷ []) ∷ (q₃ ∷ q₂ ∷ [] , q₁ ∷ []) ∷ []
two-of-three = refl

------------------------------------------------------------------------
-- 1. Five blocks that share 000. An anchor of one, two or three blocks sees it.

private
  -- x is 0, y is 0, z is 0, x = y, and one more
  with-last : Problem 3 → Family (Block 3) 5
  with-last cs = ((((tt , three (x is false ∷ [])) , three (y is false ∷ [])) , three (z is false ∷ [])) , three (x ≐ y ∷ [])) , three cs

one-is-enough two-are-enough three-are-needed : Family (Block 3) 5
one-is-enough    = with-last (x is false ∷ y is false ∷ [])
two-are-enough   = with-last (x is false ∷ z is false ∷ [])
three-are-needed = with-last (y ≐ z ∷ [])

-- The last block has 2 tuples. It shares 2, 2, 1 and 2 with the others, so 7 against 3·2.
by-one : looked one-is-enough 0 first-one (1 ∷ []) ≡ just (found (five q₁ q₂ q₄ q₃ q₅) 0)
by-one = refl

-- Here one block isn't enough. The last two share one tuple, and each of the others has it: 3 against 2·1.
by-two : (looked two-are-enough 0 first-one (1 ∷ []) ≡ nothing) × (looked two-are-enough 0 first-one (2 ∷ []) ≡ just (found (five q₁ q₂ q₃ q₄ q₅) 0))
by-two = refl , refl

-- For two blocks it is equality at best. The last three share one tuple, and both others have it: 2 against 1.
by-three : (looked three-are-needed 0 first-one (1 ∷ 2 ∷ []) ≡ nothing) × (looked three-are-needed 100 first-one (3 ∷ []) ≡ just (found (five q₁ q₂ q₃ q₄ q₅) 0))
by-three = refl , refl

------------------------------------------------------------------------
-- 2. Equality says nothing. On four bits x is 0, x = y, y = z, z = w, and w is b. If b is 0, all five share 0000, and otherwise nothing. All
-- smaller choices share as many in both. For each three of them it is 1 + 1 against 2. So the first family has a tuple in all five, and it isn't seen.

chain : Bool → Family (Block 4) 5
chain b = ((((tt , showing (v₁ is false ∷ [])) , showing (v₁ ≐ v₂ ∷ [])) , showing (v₂ ≐ v₃ ∷ [])) , showing (v₃ ≐ v₄ ∷ [])) , showing (v₄ is b ∷ [])
  where
  v₁ v₂ v₃ v₄ : Var 4
  v₁ = inr (inr (inr (inl tt)))
  v₂ = inr (inr (inl tt))
  v₃ = inr (inl tt)
  v₄ = inl tt
  showing : Problem 4 → Block 4
  showing = block 4 ((((tt , v₁) , v₂) , v₃) , v₄)

all-five : Family (Block j) 5 → Nat
all-five ((((( _ , a) , b) , c) , e) , o) = tuples (joint (joint (joint (joint a b) c) e) o)

missed : (looked (chain false) 100 widest (1 ∷ 2 ∷ 3 ∷ []) ≡ nothing) × (all-five (chain false) ≡ 1)
missed = refl , refl

rightly-none : (looked (chain true) 100 widest (1 ∷ 2 ∷ 3 ∷ []) ≡ nothing) × (all-five (chain true) ≡ 0)
rightly-none = refl , refl

------------------------------------------------------------------------
-- 3. Equal blocks at different places are different members. For one tuple five times it is 4 against 3.

five-times-the-same : looked five-points 0 first-one (1 ∷ []) ≡ just (found (five q₁ q₂ q₃ q₄ q₅) 0)
five-times-the-same = refl

------------------------------------------------------------------------
-- 4. With one pair unknown, 3 against 3, nothing is claimed.

private
  all-but-the-last : List (Question 5)
  all-but-the-last = pair q₁ q₂ ∷ pair q₁ q₃ ∷ pair q₁ q₄ ∷ pair q₂ q₃ ∷ pair q₂ q₄ ∷ pair q₂ q₅ ∷ pair q₃ q₄ ∷ pair q₃ q₅ ∷ pair q₄ q₅ ∷ []

  alone : Family (Block j) n → List (Question n) → List Nat → Maybe (Found n)
  alone as qs rs = search (each tuples as) (known-with as qs) [] first-one rs

not-from-nothing : alone five-points [] (1 ∷ 2 ∷ 3 ∷ []) ≡ nothing
not-from-nothing = refl

-- The first member lacks its pair with the last one. The second member has all four.
another-anchor : (with-anchor (each tuples five-points) (known-with five-points all-but-the-last) [] (q₁ ∷ []) 4 (q₂ ∷ q₃ ∷ q₄ ∷ q₅ ∷ []) ≡ nothing) × (alone five-points all-but-the-last (1 ∷ []) ≡ just (found (five q₅ q₁ q₂ q₃ q₄) 0))
another-anchor = refl , refl

------------------------------------------------------------------------
-- 5. CA36R's turn with the look before the fours: no four is paid. CA36R pays five, and names the same five blocks.

private
  start : (as : Family (Block j) n) → State n
  start as = from-nothing as []

  stops : (as : Family (Block j) n) → State n × Maybe (Found n)
  stops as = Stops.turn-unless by-frequency as (each tuples as) (1 ∷ 2 ∷ []) (100 , 100) (start as)

saved : (size (answers (fst (stops two-are-enough))) ≡ 0) × ((size (answers (from-nothing two-are-enough ((100 , 100) ∷ []))) ≡ 5) × (stand (from-nothing two-are-enough ((100 , 100) ∷ [])) ≡ too-many (five q₁ q₂ q₃ q₄ q₅)))
saved = refl , refl , refl

-- Nothing is found, so all fours are paid, and the lower limit is one below the number.
not-saved : (size (answers (fst (stops three-are-needed))) ≡ 5) × (snd (stops three-are-needed) ≡ nothing)
not-saved = refl , refl
