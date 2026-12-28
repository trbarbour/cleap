{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32E, closed cases with numbers written by hand: a path in two orders, a condition on a
-- hidden name, intervals that touch, and what goes wrong with a test that takes too much.

module CA32E.Controls where

open import Kics.Base
open import CA13D.Arithmetic using (choose ; _≤ᵇ_)
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (three ; by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair)
open import CA31P.Controls using (p ; q ; r ; path ; other-path ; a ; b ; c ; in-order)
open import CA31P.Hints using (Hints ; adjacent)
open import CA31R.Tight using (Step ; three-first ; bounds)
open import CA32E.Apart
open import CA32E.Ready

private variable
  j n : Nat

between-rounds : Maybe Nat
between-rounds = nothing

-- With so many solves at once: the best limits, and how many solves are left
seen : Way j → Hints n → Nat → Family (Block j) n → Limits × Nat
seen {n = n} way hs solves as = by (P.resume solves (P.start (Zeros.proved way as (all-pairs n))))
  where
  module P = Prepared joint tuples as (each tuples as) hs three-first between-rounds
  by : P.Account → Limits × Nat
  by (k , left) = P.best k , left

-- Each bit counts one. So the sum is the count of a block of CA31P's path.
counts : Family Nat 3
counts = ((tt , 1) , 1) , 1

-- The question that the client waits with, with the tests by position
first-asked : Hints n → Family (Block j) n → Maybe (Question n)
first-asked {n = n} hs as = by (P.start (Zeros.proved by-position as (all-pairs n)))
  where
  module P = Prepared joint tuples as (each tuples as) hs three-first between-rounds
  by : P.Client → Maybe (Question n)
  by (P.done _ _)                = nothing
  by (P.waiting _ _ _ q _ _ _ _) = just q

------------------------------------------------------------------------
-- 1. The path 000 and 001, 001 and 011, 011 and 111. Only the two ends are apart. Two solves of
-- neighbours give the number 4, and CA31P needs three. The third one is given back.

ends-apart : (Zeros.proved by-position path (all-pairs 3) ≡ (c , a) ∷ []) × (Zeros.proved (by-weight counts) path (all-pairs 3) ≡ (c , a) ∷ [])
ends-apart = refl , refl

two-solves : (seen by-position in-order 3 path ≡ (from-to 4 4 , 1)) × ((seen (by-weight counts) in-order 3 path ≡ (from-to 4 4 , 1)) × (by-table path ≡ 4))
two-solves = refl , refl , refl

-- The first two blocks changed round. The pair that is apart is another one, and no hint has to say so.
-- With the wrong neighbours as hints two solves are still enough, since only two pairs are open.
other-order : (Zeros.proved by-position other-path (all-pairs 3) ≡ (c , b) ∷ []) × ((seen by-position (adjacent (b ∷ a ∷ c ∷ [])) 3 other-path ≡ (from-to 4 4 , 1)) × (seen by-position in-order 3 other-path ≡ (from-to 4 4 , 1)))
other-order = refl , refl , refl

-- The hints come first, and a hint that has a proof is passed over.
hint-first : (first-asked ((a , b) ∷ []) path ≡ just (pair a b)) × ((first-asked ((b , c) ∷ []) path ≡ just (pair b c)) × (first-asked ((a , c) ∷ (b , a) ∷ []) path ≡ just (pair b a)))
hint-first = refl , refl , refl

-- The caller may try some of the pairs only.
some-tried : (Zeros.proved by-position path ((a , b) ∷ (b , c) ∷ []) ≡ []) × (Zeros.proved by-position path ((a , c) ∷ (a , b) ∷ []) ≡ (a , c) ∷ [])
some-tried = refl , refl

------------------------------------------------------------------------
-- 2. Intervals that touch. The first two blocks have the sums 0 to 1 and 1 to 2, and share the row
-- with the sum 1. The first and the third have 0 to 1 and 2 to 3, and are apart.

sums : (interval counts (marks p) ≡ (0 , 1)) × ((interval counts (marks q) ≡ (1 , 2)) × (interval counts (marks r) ≡ (2 , 3)))
sums = refl , refl , refl

touching : (separate (0 , 1) (1 , 2) ≡ false) × ((tuples (joint p q) ≡ 1) × ((separate (0 , 1) (2 , 3) ≡ true) × (tuples (joint p r) ≡ 0)))
touching = refl , refl , refl , refl

-- Weights that don't fit the family prove less, and never anything wrong.
poor-weights : Zeros.proved (by-weight (((tt , 1) , 0) , 1)) path (all-pairs 3) ≡ []
poor-weights = refl

------------------------------------------------------------------------
-- 3. A hidden name. Both blocks show x only. One says that the hidden name is 1, the other that it
-- is 0. They show the same two tuples. With both names shown they are apart.

hides shows : Bool → Block _
hides h = block 2 (tt , inr (inl tt)) ((inl tt is h) ∷ [])
shows h = block 2 ((tt , inr (inl tt)) , inl tt) ((inl tt is h) ∷ [])

hidden : (Zeros.proved by-position ((tt , hides true) , hides false) (all-pairs 2) ≡ []) × ((tuples (joint (hides true) (hides false)) ≡ 2)
       × ((Zeros.proved by-position ((tt , shows true) , shows false) (all-pairs 2) ≡ (inl tt , inr (inl tt)) ∷ []) × (tuples (joint (shows true) (shows false)) ≡ 0)))
hidden = refl , refl , refl , refl

-- Apart, and not seen: the first block says that two bits are equal, the second that they differ.
-- A failed test says nothing.
unseen : let both = λ d → block 2 ((tt , inr (inl tt)) , inl tt) (d ∷ []) ; e = both (inl tt ≐ inr (inl tt)) ; f = both (inl tt ≢ inr (inl tt)) in
         (Zeros.proved by-position ((tt , e) , f) (all-pairs 2) ≡ []) × (tuples (joint e f) ≡ 0)
unseen = refl , refl

------------------------------------------------------------------------
-- 4. Wrong on purpose: a test that takes touching intervals for apart, without a proof. Then all
-- three pairs get a zero, and the lower limit is 6. The number is 4.

too-much : Nat × Nat → Nat × Nat → Bool
too-much (l , h) (l′ , h′) = choose (h ≤ᵇ l′) true (h′ ≤ᵇ l)

all-taken : (too-much (interval counts (marks p)) (interval counts (marks q)) ≡ true) × ((too-much (interval counts (marks q)) (interval counts (marks r)) ≡ true)
          × ((lowest (bounds (each tuples path) (with-zeros (all-pairs 3) (fresh (each tuples path)))) ≡ 6) × (by-table path ≡ 4)))
all-taken = refl , refl , refl , refl
