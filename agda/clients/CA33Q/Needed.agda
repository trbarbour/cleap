{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33Q: why the translation is needed, and what it needs to know. The runs are of 4 from up
-- to 4 short pieces and 2 long ones, with the pairs (4 , 0) and (0 , 1), as in CA33A.Order.
module CA33Q.Needed where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Link.States using (decided-other)
open import CA10F.Closed using (Open)
open import CA10F.Exact using (≤-trans)
open import CA31A.Stock using (yes; no)
open import CA33A.Order using (backwards; not-four)
open import CA33Q.Names
open import CA33Q.Mapped

private
  asked : Supply → Decisions → Outcome (Nat × Nat)
  asked s δ = search 6 δ (tree-at s 4 4 2)

not-4 : List Said
not-4 = said short 4 no ∷ []

------------------------------------------------------------------------
-- 1. The wrong supply. CA33A's preset is the name of "is it 4?" at the guide's supply. Taken to
-- another one it does nothing, and an answer that was ruled out comes back.

the-same-preset : names-at [] 4 2 not-4 ≡ not-four
the-same-preset = refl

wrong-supply : (asked [] not-four ≡ outcome ((0 , 1) ∷ []) exhausted) × (asked (right []) not-four ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted)
wrong-supply = refl , refl

-- Translated for that supply, it does what it says.
right-names : asked (right []) (names-at (right []) 4 2 not-4) ≡ outcome ((0 , 1) ∷ []) exhausted
right-names = refl

------------------------------------------------------------------------
-- 2. No list of names does for all supplies, whichever it is: there is always one where nobody
-- asks for any of them.

private
  size : List Bool → Nat
  size []      = 0
  size (_ ∷ i) = suc (size i)

  steps : Nat → Supply
  steps zero    = []
  steps (suc n) = left (steps n)

  plus-zero : (m n : Nat) → n ≤ (m + n)
  plus-zero zero    n = ≤-refl n
  plus-zero (suc m) n = ≤-suc n (m + n) (plus-zero m n)

  long-names : (n : Nat) (i : ID) → Below (steps n) i → n ≤ size i
  long-names n i (p , e) = subst (n ≤_) (trans (sym (sizes p)) (cong size (sym e))) (plus-zero (size p) n)
    where
    of-steps : (n : Nat) → size (steps n) ≡ n
    of-steps zero    = refl
    of-steps (suc n) = cong suc (of-steps n)
    sizes : (p : List Bool) → size (p ++ steps n) ≡ (size p + n)
    sizes []      = of-steps n
    sizes (_ ∷ p) = cong suc (sizes p)

  -- All names of the list are shorter than n.
  Shorter : Decisions → Nat → Set
  Shorter []            n = ⊤
  Shorter ((j , _) ∷ δ) n = (suc (size j) ≤ n) × Shorter δ n

  longer : (δ : Decisions) (m n : Nat) → Shorter δ n → Shorter δ (m + n)
  longer []            m n h       = tt
  longer ((j , _) ∷ δ) m n (a , h) = up m (suc (size j)) n a , longer δ m n h
    where
    up : (m k n : Nat) → k ≤ n → k ≤ (m + n)
    up zero    k n p = p
    up (suc m) k n p = ≤-suc k (m + n) (up m k n p)

  enough : Decisions → Nat
  enough []            = 0
  enough ((j , _) ∷ δ) = suc (size j) + enough δ

  are-shorter : (δ : Decisions) → Shorter δ (enough δ)
  are-shorter []            = tt
  are-shorter ((j , _) ∷ δ) = first (size j) (enough δ) , longer δ (suc (size j)) (enough δ) (are-shorter δ)
    where
    first : (m n : Nat) → m ≤ (m + n)
    first zero    n = tt
    first (suc m) n = first m n

  too-large : (m : Nat) → suc m ≤ m → ⊥
  too-large (suc m) p = too-large m p

  not-in : (δ : Decisions) (n : Nat) → Shorter δ n → Open (steps n) δ
  not-in []            n h       i b = refl
  not-in ((j , c) ∷ δ) n (a , h) i b = trans (decided-other i j c δ λ e → too-large (size j) (both-ways (subst (λ k → n ≤ size k) e (long-names n i b)))) (not-in δ n h i b)
    where
    both-ways : n ≤ size j → suc (size j) ≤ size j
    both-ways = ≤-trans (suc (size j)) n (size j) a

no-list-for-all : (δ : Decisions) → ((s : Supply) → asked s δ ≡ asked s (names-at s 4 2 not-4)) → ⊥
no-list-for-all δ h = two-or-one (trans (sym (unasked-here [] 4 4 2 6 δ s (not-in δ (enough δ) (are-shorter δ)))) (trans (h s) (mapped not-4 4 4 2 6 s)))
  where
  s = steps (enough δ)
  two-or-one : outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted ≡ outcome ((0 , 1) ∷ []) exhausted → ⊥
  two-or-one ()

------------------------------------------------------------------------
-- 3. The name of a question depends on the bound too. "Is it 3?" is the second question of a draw
-- up to 4, and the first of a draw up to 3.

bounds-matter : (name (short-at []) 4 3 ≡ just (left (right (short-at [])))) × (name (short-at []) 3 3 ≡ just (short-at []))
bounds-matter = refl , refl

-- With the name for the wrong bound, "not 3" rules out 4, and a right pair is lost.
wrong-bound : (asked [] (names-at [] 4 2 (said short 3 no ∷ [])) ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted) × (asked [] (names-at [] 3 2 (said short 3 no ∷ [])) ≡ outcome ((0 , 1) ∷ []) exhausted)
wrong-bound = refl , refl

-- An answer about a number above the bound, or about 0, has no name. It changes nothing.
unasked-numbers : names-at [] 4 2 (said short 5 yes ∷ said long 0 no ∷ []) ≡ []
unasked-numbers = refl

------------------------------------------------------------------------
-- 4. And the tree has to come from the translation. CA33A's hand-written tree is linked to the
-- same declaration, but it has one question, which isn't any of these. So the names say nothing
-- there, and the link alone doesn't make a preset meaningful.

not-this-tree : search 1 (names-at [] 4 2 not-4) backwards ≡ outcome ((0 , 1) ∷ (4 , 0) ∷ []) exhausted
not-this-tree = refl

-- Two answers to one question: the first counts, in both languages.
first-counts : (asked [] (names-at [] 4 2 (said short 4 no ∷ said short 4 yes ∷ [])) ≡ outcome ((0 , 1) ∷ []) exhausted)
             × (asked [] (names-at [] 4 2 (said short 4 yes ∷ said short 4 no ∷ [])) ≡ outcome ((4 , 0) ∷ []) exhausted)
first-counts = refl , refl
