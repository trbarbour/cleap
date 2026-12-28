{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E, closed cases with numbers written by hand, all triples of CA28P's thirteen
-- blocks, and wrong ways to choose a forest.
module CA30E.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA18H.Lists using (total)
open import CA27F.Controls using (x ; h ; one-of ; two-of)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA28P.Controls using (small)
open import CA29D.Controls using (three ; chain ; star ; by-table ; x-true ; h-true ; unlike ; none)
open import CA29D.Forest using (Family ; module Sums)
open import CA30E.Best
open import CA30E.Grow
open import CA30E.Plan

private variable
  j n : Nat

-- The three members of a family, in the order given
first second third : Var 3
first  = inr (inr (inl tt))
second = inr (inl tt)
third  = inl tt

at-most-with : Plan 0 n → Family (Block j) n → Nat
at-most-with P as = Sums.at-most joint tuples (forest-of P) (in-order P as)

planned : Nat → Family (Block j) n → Grown 0 n n
planned allowed as = Blocks.chosen allowed (each tuples as) as

record Seen : Set where
  constructor seen-as
  field
    union highest : Nat
    tested        : Bool

seen : Nat → Family (Block j) n → Seen
seen allowed as = seen-as (by-table as) (Blocks.limit allowed as) (heaviest (planned allowed as))

------------------------------------------------------------------------
-- 1. By hand

-- The images {0}, {1} and {0 , 1}. Both others share a tuple with the last one only. In the
-- order given a block can't have a later parent, so no forest gives less than 3.
only-0 only-1 either : Block 1
only-0 = one-of (x is false ∷ [])
only-1 = one-of (x is true ∷ [])
either = one-of []

late-hub : (Sums.at-most joint tuples chain (three only-0 only-1 either) ≡ 3) × ((Sums.at-most joint tuples star (three only-0 only-1 either) ≡ 3) × (seen 3 (three only-0 only-1 either) ≡ seen-as 2 2 true))
late-hub = refl , refl , refl

-- The same forest, given as edges in any direction, and put into order
hub-edges : List (Var 3 × Var 3)
hub-edges = (first , third) ∷ (third , second) ∷ []

put-into-order : Maybe (Plan 0 3) → Nat
put-into-order nothing  = 0
put-into-order (just P) = at-most-with P (three only-0 only-1 either)

hub-ordered : put-into-order (oriented hub-edges) ≡ 2
hub-ordered = refl

-- An edge that closes a cycle is left over, and there is no such plan.
cycle-refused : oriented ((first , second) ∷ hub-edges) ≡ nothing
cycle-refused = refl

-- Nothing in common: no edge, and the sum is the number.
apart : (seen 3 (three only-0 only-1 (one-of (x is true ∷ x is false ∷ []))) ≡ seen-as 2 2 true) × (parts (weights (planned 3 (three only-0 only-1 (one-of (x is true ∷ x is false ∷ []))))) ≡ 0)
apart = refl , refl

-- Two groups that have nothing in common, given in turn
two-groups : seen 6 ((three x-true (two-of (x is false ∷ [])) x-true) , two-of (x is false ∷ [])) ≡ seen-as 4 4 true
two-groups = refl

fewest : (seen {j = 2} {n = 0} 0 tt ≡ seen-as 0 0 true) × (seen {n = 1} 0 (tt , x-true) ≡ seen-as 2 2 true)
fewest = refl , refl

-- Each two share one tuple, and no tuple is in all three. The best forest isn't enough.
triangle : seen 3 (three x-true h-true unlike) ≡ seen-as 3 4 true
triangle = refl

------------------------------------------------------------------------
-- 2. Few solved pairs

-- With the same image everywhere two pairs are enough, and the test says so. With one or none
-- the limit is safe, and the test says that it may not be the lowest.
same-images : (seen 2 (three x-true x-true x-true) ≡ seen-as 2 2 true) × ((seen 1 (three x-true x-true x-true) ≡ seen-as 2 4 false) × (seen 0 (three x-true x-true x-true) ≡ seen-as 2 6 false))
same-images = refl , refl , refl

-- An empty block is never solved with another one.
empty-blocks : seen 0 (three none x-true none) ≡ seen-as 2 2 true
empty-blocks = refl

------------------------------------------------------------------------
-- 3. The test says yes for all triples of the thirteen blocks, 2,197.

not-tested : Nat
not-tested = total (λ a → total (λ b → total (λ c → if-not (heaviest (planned 3 (three a b c)))) small) small) small
  where
  if-not : Bool → Nat
  if-not true  = 0
  if-not false = 1

all-tested : not-tested ≡ 0
all-tested = refl

------------------------------------------------------------------------
-- 4. Wrong on purpose

-- An estimate that is too low. Then the test says yes to a plan that isn't the best.
guessed : (Var 3 → Var 3 → Nat) → Family (Block j) 3 → Grown 0 3 3
guessed estimate as = start (Blocks.shared as) 3 (between estimate (named 3))

too-low : (heaviest (guessed (λ _ _ → 0) (three only-0 only-1 either)) ≡ true) × (parts (weights (guessed (λ _ _ → 0) (three only-0 only-1 either))) ≡ 0)
too-low = refl , refl

high-enough : (heaviest (guessed (λ _ _ → 2) (three only-0 only-1 either)) ≡ true) × (parts (weights (guessed (λ _ _ → 2) (three only-0 only-1 either))) ≡ 2)
high-enough = refl , refl
