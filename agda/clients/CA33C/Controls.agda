{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33C, closed cases with results written by hand: a run of 6 from up to 6 short pieces
-- and one long one, which takes 3 + q. So the long one alone fits for q = 3.
module CA33C.Controls where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong)
open import Kics.Runtime
open import CA19F.Certified using (tree)
open import CA31A.Stock using (start; numbers)
open import CA32B.Dispatch using (for-x; for-y; keys; variable-tree; ask-any)
open import CA33C.Written

private
  asked : (q fuel : Nat) → Outcome (Nat × Nat)
  asked = ask-own 9 6 6 1

  after : (q fuel : Nat) → Decisions → Outcome (Nat × Nat)
  after = ask-own-after 9 6 6 1

-- The charges of CA32B, where the short pieces make up the rest
known : (asked 0 7 ≡ outcome ((6 , 0) ∷ (3 , 1) ∷ []) exhausted) × (asked 1 7 ≡ outcome ((6 , 0) ∷ (2 , 1) ∷ []) exhausted) × (asked 2 7 ≡ outcome ((6 , 0) ∷ (1 , 1) ∷ []) exhausted)
known = refl , refl , refl

-- A new one, which CA32B's dispatch leaves to the ordinary search, and one that costs too much
new : (asked 3 7 ≡ outcome ((6 , 0) ∷ (0 , 1) ∷ []) exhausted) × (asked 4 7 ≡ outcome ((6 , 0) ∷ []) exhausted)
new = refl , refl

-- One question too few, and none
less-fuel : (asked 3 6 ≡ outcome ((6 , 0) ∷ []) cut) × (asked 3 0 ≡ outcome [] cut)
less-fuel = refl , refl

private
  six five : ID
  six  = for-x
  five = left (right for-x)

-- Decisions first: x isn't 6. Then with y decided too. Then two decisions about one question.
preset : (after 3 6 ((six , true) ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted) × (after 3 0 ((six , false) ∷ (for-y , true) ∷ []) ≡ outcome ((6 , 0) ∷ []) exhausted)
       × (after 3 6 ((six , true) ∷ (six , false) ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted) × (after 3 6 ((five , true) ∷ []) ≡ outcome ((6 , 0) ∷ (0 , 1) ∷ []) exhausted)
preset = refl , refl , refl , refl

-- A sum with 103 terms, and a charge of a million that never becomes a sum
large : (asked 100 7 ≡ outcome ((6 , 0) ∷ []) exhausted) × (ask-up-to 8 9 6 6 1 1000000 7 ≡ outcome ((6 , 0) ∷ []) exhausted)
large = refl , refl

-- At the limit and one above it. The limit is part of neither outcome.
at-the-limit : (ask-up-to 3 9 6 6 1 3 7 ≡ asked 3 7) × (ask-up-to 2 9 6 6 1 3 7 ≡ asked 3 7)
at-the-limit = refl , refl

------------------------------------------------------------------------
-- Why the generator can't hand this over: the tree of the sum isn't the tree of the product, and
-- a package has to give the very tree. A search sees no difference (`Right.own-search`), because
-- it asks for each key once. The tree has it once for each use.

choices : {A : Set} → Tree A → Nat
choices (choice _ l r) = suc (choices l + choices r)
choices _              = 0

more-uses : (choices (tree (own-offer 2) start (numbers 1 0 1)) ≡ 36) × (choices (variable-tree 1 0 1 2) ≡ 18)
more-uses = refl , refl

not-one-tree : tree (own-offer 2) start (numbers 1 0 1) ≡ variable-tree 1 0 1 2 → ⊥
not-one-tree e = they-differ (trans (sym (fst more-uses)) (trans (cong choices e) (snd more-uses)))
  where
  they-differ : 36 ≡ 18 → ⊥
  they-differ ()
