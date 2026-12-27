{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29D, closed cases with numbers written by hand, small families against tables of all
-- rows, and wrong ways to limit the number.
module CA29D.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA13H.Language using (Var ; Val ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA18H.Lists using (total)
open import CA27F.Controls using (x ; h ; one-of ; two-of ; table ; different)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA28P.Controls using (small)
open import CA29D.Forest
open Blocks

private variable
  j n : Nat

three : {X : Set} → X → X → X → Family X 3
three a b c = ((tt , a) , b) , c

-- Forests over three blocks: no edge, the second below the first and the third below the second, and both below the first
no-edge chain star : Forest 3
no-edge = ((tt , nothing) , nothing) , nothing
chain   = ((tt , nothing) , just (inl tt)) , just (inl tt)
star    = ((tt , nothing) , just (inl tt)) , just (inr (inl tt))

by-table : Family (Block j) n → Nat
by-table {j} as = different j (rows as)
  where
  rows : {n : Nat} → Family (Block j) n → List (Val j)
  rows {zero}  _        = []
  rows {suc n} (as , a) = rows as ++ table j a

record Seen : Set where
  constructor seen-as
  field
    lowest union highest : Nat

seen : Forest n → Family (Block j) n → Seen
seen F as = seen-as (at-least as) (by-table as) (at-most F as)

------------------------------------------------------------------------
-- 1. By hand

-- x is the older name of a block, h the newer one.
none x-true h-true unlike alike : Block 2
none   = two-of (h ≢ h ∷ [])
x-true = two-of (x is true ∷ [])
h-true = two-of (h is true ∷ [])
unlike = two-of (x ≢ h ∷ [])
alike  = two-of (x ≐ h ∷ [])

-- No block, and one
fewest : (seen {j = 2} tt tt ≡ seen-as 0 0 0) × (seen (tt , nothing) (tt , x-true) ≡ seen-as 2 2 2)
fewest = refl , refl

-- Empty images: all of them, and one in the middle of a chain, which then links nothing
empty-images : (seen chain (three none none none) ≡ seen-as 0 0 0) × (seen chain (three x-true none x-true) ≡ seen-as 2 2 4) × (seen star (three x-true none x-true) ≡ seen-as 2 2 2)
empty-images = refl , refl , refl

-- Three times the same image: every tree gives the number, and the pairs take off too much.
identical-images : (seen chain (three x-true x-true x-true) ≡ seen-as 0 2 2) × (seen star (three x-true x-true x-true) ≡ seen-as 0 2 2) × (seen no-edge (three x-true x-true x-true) ≡ seen-as 0 2 6)
identical-images = refl , refl , refl

-- Each two blocks share one tuple, 11, 10 and 01, and no tuple is in all three: the lower limit is the number.
triangle : (seen chain (three x-true h-true unlike) ≡ seen-as 3 3 4) × (seen star (three x-true h-true unlike) ≡ seen-as 3 3 4)
triangle = refl , refl

-- With 11 in all three, a tree gives the number.
one-in-all : seen chain (three x-true h-true alike) ≡ seen-as 3 4 4
one-in-all = refl

-- Neither limit is the number: 01 is in the first and the last of the chain only, and 11 is in three blocks.
both-strict : seen ((((tt , nothing) , just (inl tt)) , just (inl tt)) , just (inl tt)) ((three x-true h-true x-true) , two-of (h is true ∷ [])) ≡ seen-as 0 3 5
both-strict = refl

------------------------------------------------------------------------
-- 2. All triples of CA28P's thirteen blocks, 2,197, with a chain

wrong-at : Forest 3 → Nat
wrong-at F = total (λ a → total (λ b → total (λ c → one (seen F (three a b c)) (exactly (three a b c))) small) small) small
  where
  if_then_else_ : {A : Set} → Bool → A → A → A
  if true  then p else q = p
  if false then p else q = q
  one : Seen → Nat → Nat
  one (seen-as l u m) e = if u < l then 1 else if m < u then 1 else if u < e then 1 else if e < u then 1 else 0

all-small : wrong-at chain ≡ 0
all-small = refl

------------------------------------------------------------------------
-- 3. Wrong on purpose

-- One edge more than the forest has, so that a cycle is closed
with-cycle : Forest n → Var n × Var n → Family (Block j) n → Nat
with-cycle F (i , k) as = singles as - (edges F as + tuples (joint (at as i) (at as k)))

ends : Var 3 × Var 3
ends = inr (inr (inl tt)) , inl tt

-- Two tuples in all three blocks, and all three edges of the triangle: 0 is no upper limit.
cycle-fails : (with-cycle chain ends (three x-true x-true x-true) ≡ 0) × (by-table (three x-true x-true x-true) ≡ 2)
cycle-fails = refl , refl

cycle-neighbour : with-cycle chain ends (three x-true h-true unlike) ≡ by-table (three x-true h-true unlike)
cycle-neighbour = refl

-- A pair that wasn't measured is left out of the pairs: 4 is no lower limit.
pair-forgotten : Family (Block j) 3 → Nat
pair-forgotten as = singles as - edges chain as

forgotten-fails : (pair-forgotten (three x-true h-true unlike) ≡ 4) × (by-table (three x-true h-true unlike) ≡ 3)
forgotten-fails = refl , refl

forgotten-neighbour : pair-forgotten (three x-true h-true (two-of (x is false ∷ h is true ∷ []))) ≡ by-table (three x-true h-true (two-of (x is false ∷ h is true ∷ [])))
forgotten-neighbour = refl
