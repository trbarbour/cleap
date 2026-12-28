{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30R, closed cases with numbers written by hand, small families with every allowance,
-- and wrong ways to use a pair or a triple that isn't solved.
module CA30R.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import CA13H.Language using (Var ; _is_)
open import CA18H.Lists using (total)
open import CA27F.Union using (Block ; block ; tuples)
open import CA28P.Controls using (small)
open import CA29D.Controls using (three ; none ; x-true ; h-true ; unlike ; by-table)
open import CA29D.Forest using (Family)
open import CA30E.Controls using (only-0 ; only-1 ; either)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend

private variable
  j n : Nat

-- With these numbers of solves, one after the other
seen : List Nat → Family (Block j) n → List Limits
seen []       as = []
seen (k ∷ ks) as = Blocks.bounded k as ∷ seen ks as

------------------------------------------------------------------------
-- 1. By hand. The first number is the one before any pair is solved.

no-blocks : (seen {j = 2} (0 ∷ 1 ∷ []) tt ≡ from-to 0 0 ∷ from-to 0 0 ∷ []) × (seen (0 ∷ 1 ∷ []) (tt , x-true) ≡ from-to 2 2 ∷ from-to 2 2 ∷ [])
no-blocks = refl , refl

-- The images {0}, {1} and {0 , 1}. Two pairs give the number, 2.
hub : seen (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) (three only-0 only-1 either) ≡ from-to 2 4 ∷ from-to 2 3 ∷ from-to 2 2 ∷ from-to 2 2 ∷ []
hub = refl

-- Nothing is solved, and a block is empty: no pair with it is asked for.
one-empty : seen (0 ∷ 1 ∷ []) (three x-true none h-true) ≡ from-to 2 4 ∷ from-to 3 3 ∷ []
one-empty = refl

-- Each two share one tuple, and no tuple is in all three. One pair brings the lower limit to the
-- number, and the upper one stays above it.
triangle : seen (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) (three x-true h-true unlike) ≡ from-to 2 6 ∷ from-to 3 5 ∷ from-to 3 4 ∷ from-to 3 4 ∷ from-to 3 4 ∷ []
triangle = refl

-- Of three bits, each block says that one is 1. The pairs share 2 tuples each, which needn't say
-- anything of the triple. When it is solved, with 1, the lower limit is the number.
one : Var 3 → Block 3
one i = block 3 (((tt , inr (inr (inl tt))) , inr (inl tt)) , inl tt) (i is true ∷ [])

bits : seen (0 ∷ 2 ∷ 3 ∷ 4 ∷ []) (three (one (inr (inr (inl tt)))) (one (inr (inl tt))) (one (inl tt))) ≡ from-to 4 12 ∷ from-to 6 8 ∷ from-to 6 8 ∷ from-to 7 8 ∷ []
bits = refl

------------------------------------------------------------------------
-- 2. All 2,197 triples of CA28P's thirteen blocks, with 0 to 4 solves: the number is always
-- between the limits.

outside : List Nat → Family (Block j) n → Nat
outside ks as = by ks (by-table as)
  where
  wrong : Nat → Limits → Nat
  wrong u (from-to l m) with u < l | m < u
  ... | false | false = 0
  ... | _     | _     = 1
  by : List Nat → Nat → Nat
  by []       u = 0
  by (k ∷ ks) u = wrong u (Blocks.bounded k as) + by ks u

all-small : total (λ a → total (λ b → total (λ c → outside (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []) (three a b c)) small) small) small ≡ 0
all-small = refl

------------------------------------------------------------------------
-- 3. Wrong on purpose

numbers-of : Family (Block j) n → Family Nat n
numbers-of = each tuples

-- A ledger that says of each pair what `f` makes of its cell
told : (Cell n → Cell n) → Family (Block j) n → Limits
told f as = limits (numbers-of as) (each (each f) (fresh (numbers-of as)))

-- Pairs that aren't solved count as empty for the lower limit. Two equal blocks then give 4, and
-- the number is 2.
as-empty as-shared kept : Cell n → Cell n
as-empty (cell l m ts)  = cell l 0 ts
-- They count with their estimate for the upper limit: x and h share one tuple, not two.
as-shared (cell l m ts) = cell m m ts
kept c = c

empty-fails : (told as-empty ((tt , x-true) , x-true) ≡ from-to 4 4) × (by-table ((tt , x-true) , x-true) ≡ 2) × (told kept ((tt , x-true) , x-true) ≡ from-to 2 4)
empty-fails = refl , refl , refl

shared-fails : (told as-shared ((tt , x-true) , h-true) ≡ from-to 2 2) × (by-table ((tt , x-true) , h-true) ≡ 3) × (told kept ((tt , x-true) , h-true) ≡ from-to 2 4)
shared-fails = refl , refl , refl

-- A triple is guessed from its pairs, which have one tuple each. The triangle has none in all
-- three, and with the guess the lower limit is above the number, 3.
triangle-with : Nat → Limits
triangle-with v = limits ns (triple-solved t c b a v)
  where
  as = three x-true h-true unlike
  ns = numbers-of as
  a b c : Var 3
  a = inr (inr (inl tt))
  b = inr (inl tt)
  c = inl tt
  t = pair-solved (pair-solved (pair-solved (fresh ns) a b 1) a c 1) b c 1

guess-fails : (triangle-with 1 ≡ from-to 4 4) × (triangle-with 0 ≡ from-to 3 4)
guess-fails = refl , refl
