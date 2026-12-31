{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37L, small closed cases, written by hand. Four members, the oldest is 0, each with two tuples. What is known of the pairs is written into the ledger.
module CA37L.Controls where

open import Kics.Base
open import Kics.Bag using (trans)
open import CA13H.Language using (Var ; _is_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; cell ; change-cell ; fresh ; pair-solved)
open import CA30R.Spend using (pair ; module Solve)
open import CA36D.Controls using (places)
open import CA36D.Regions using (regions)
open import CA37L.Answers using (even-both ; even-fresh ; even-pair ; empty-pair)
open import CA37L.NewZero using (one-of-two)
open import CA37L.Paths

private variable
  n : Nat

shown : List (List (Var n)) → List (List Nat)
shown []       = []
shown (g ∷ gs) = places g ∷ shown gs

m₀ m₁ m₂ m₃ : Var 4
m₀ = inr (inr (inr (inl tt)))
m₁ = inr (inr (inl tt))
m₂ = inr (inl tt)
m₃ = inl tt

twos : Family Nat 4
twos = (((tt , 2) , 2) , 2) , 2

-- These pairs are known to be empty.
without : List (Var 4 × Var 4) → Ledger 4
without []             = fresh twos
without ((a , b) ∷ ps) = pair-solved (without ps) a b 0

------------------------------------------------------------------------
-- 1. Unknown pairs

-- Nobody has asked anything. All are linked, and there is one region.
nothing-known : shown (regions (without [])) ≡ (3 ∷ 2 ∷ 1 ∷ 0 ∷ []) ∷ []
nothing-known = refl

-- What is left is a chain: 0 and 1, 1 and 2, 2 and 3. It hangs together, though 0 and 3 are known to share nothing.
chain : List (Var 4 × Var 4)
chain = (m₀ , m₂) ∷ (m₀ , m₃) ∷ (m₁ , m₃) ∷ []

one-region : shown (regions (without chain)) ≡ (3 ∷ 2 ∷ 1 ∷ 0 ∷ []) ∷ []
one-region = refl

from-end-to-end : Path (without chain) m₀ m₃
from-end-to-end = here over linked {b = m₁} refl refl over linked {b = m₂} refl refl over linked refl refl

-- A positive answer changes nothing: 1 and 2 share a tuple.
one-tuple : shown (regions (pair-solved (without chain) m₁ m₂ 1)) ≡ (3 ∷ 2 ∷ 1 ∷ 0 ∷ []) ∷ []
one-tuple = refl

------------------------------------------------------------------------
-- 2. One more empty pair

-- In the middle of the chain it makes two regions.
in-the-middle : shown (regions (without ((m₁ , m₂) ∷ chain))) ≡ (3 ∷ 2 ∷ []) ∷ (1 ∷ 0 ∷ []) ∷ []
in-the-middle = refl

-- At its end it leaves a member alone.
at-the-end : shown (regions (without ((m₀ , m₁) ∷ chain))) ≡ (3 ∷ 2 ∷ 1 ∷ []) ∷ (0 ∷ []) ∷ []
at-the-end = refl

-- In a ring there is a way round. All stay together.
ring : List (Var 4 × Var 4)
ring = (m₀ , m₂) ∷ (m₁ , m₃) ∷ []

way-round : shown (regions (without ((m₁ , m₂) ∷ ring))) ≡ (3 ∷ 1 ∷ 0 ∷ 2 ∷ []) ∷ []
way-round = refl

-- With two regions, the one that doesn't have the pair stays as it is.
only-one-splits : shown (regions (without ((m₂ , m₃) ∷ (m₁ , m₂) ∷ chain))) ≡ (3 ∷ []) ∷ (2 ∷ []) ∷ (1 ∷ 0 ∷ []) ∷ []
only-one-splits = refl

all-alone : shown (regions (without ((m₀ , m₁) ∷ (m₂ , m₃) ∷ (m₁ , m₂) ∷ chain))) ≡ (3 ∷ []) ∷ (2 ∷ []) ∷ (1 ∷ []) ∷ (0 ∷ []) ∷ []
all-alone = refl

-- The theorem on this split: which of the two ends 3 goes with
goes-with : one-of-two (empty-pair (without chain) m₁ m₂) (here over linked {b = m₂} refl refl over linked {b = m₃} refl refl) ≡ inr (here over linked refl refl)
goes-with = refl

------------------------------------------------------------------------
-- 3. No member, and the same block at several places

no-member : regions {0} tt ≡ []
no-member = refl

-- The same block twice is two members. If it shows something, they are linked from the start. If it shows nothing, each is alone from the start.
twice : (shown (regions (fresh {2} ((tt , 3) , 3))) ≡ (1 ∷ 0 ∷ []) ∷ []) × (shown (regions (fresh {2} ((tt , 0) , 0))) ≡ (1 ∷ []) ∷ (0 ∷ []) ∷ [])
twice = refl , refl

------------------------------------------------------------------------
-- 4. A link isn't a shared tuple. On one bit: 0, any, and 1. All pairs are solved. The first and the last one share nothing, and all are one region.

private
  bit : Var 1
  bit = inl tt

three : Family (Block 1) 3
three = ((tt , block 1 (tt , bit) (bit is false ∷ [])) , block 1 (tt , bit) []) , block 1 (tt , bit) (bit is true ∷ [])

all-solved : Ledger 3
all-solved = solved (solved (solved (fresh (each tuples three)) (pair (inr (inr (inl tt))) (inr (inl tt)))) (pair (inr (inl tt)) (inl tt))) (pair (inr (inr (inl tt))) (inl tt))
  where
  open Solve joint tuples three (each tuples three) using (solved)

in-one-region : shown (regions all-solved) ≡ (2 ∷ 1 ∷ 0 ∷ []) ∷ []
in-one-region = refl

but-not-linked : Link all-solved (inr (inr (inl tt))) (inl tt) → ⊥
but-not-linked (linked () _)

------------------------------------------------------------------------
-- 5. Why both cells have to say the same. This ledger says it in one cell only, that of the newer member and the older one. The regions read the other one. So the two are
-- one region, and no path connects them. No client writes such a ledger.

one-sided : Ledger 2
one-sided = change-cell (λ _ → cell 0 0 []) (fresh ((tt , 2) , 2)) (inl tt) (inr (inl tt))

still-one-region : shown (regions one-sided) ≡ (1 ∷ 0 ∷ []) ∷ []
still-one-region = refl

no-link : (a b : Var 2) → Link one-sided a b → a ≡ b
no-link (inl _)       (inl _)       _            = refl
no-link (inl _)       (inr (inl _)) (linked () _)
no-link (inr (inl _)) (inl _)       (linked _ ())
no-link (inr (inl _)) (inr (inl _)) _            = refl

no-path : Path one-sided (inl tt) (inr (inl tt)) → ⊥
no-path p = by (only-here p)
  where
  only-here : {a b : Var 2} → Path one-sided a b → a ≡ b
  only-here here       = refl
  only-here (p over l) = trans (only-here p) (no-link _ _ l)
  by : inl tt ≡ inr (inl tt) → ⊥
  by ()

-- All ledgers of this file that `pair-solved` has written are even.
chain-even : Both-ways (without chain)
chain-even = even-both (without chain) (even-pair _ m₀ m₂ 0 (even-pair _ m₀ m₃ 0 (even-pair _ m₁ m₃ 0 (even-fresh twos))))
