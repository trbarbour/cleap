{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31T, closed cases: one index for all chunks and for both readers, with repeated names, first
-- decisions and too little fuel. Then the smallest requests where the two readers differ in the number
-- of replies and in their order, and two wrong ways to use what is kept.
module CA31T.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA14C.Program using (Keys ; Bits ; _≐_ ; _≠_ ; var ; bit ; map)
open import CA19B.Plan using (Plan ; block ; split)
open import CA20C.Controls using (x ; y ; xyz)
open import CA20C.Ends using (End ; won ; halted)
open import CA25F.Select using (Won)
open import CA27P.Controls using (turns ; uneven)
open import CA29G.Route using (solved)
open import CA30I.Reader using (read)
open import CA31H.Chunks using (Chunk ; flat)
open import CA31H.Controls using (cut-asked ; every-cut ; mixed)
open import CA31T.Index
open import CA31T.Readers

private variable
  A : Set

-- With any index of the request
indexed-asked : (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) → Index m ws δ p → List (Chunk Nat) → List (Maybe (Won m A))
indexed-asked m ws δ f p I cs = flat (indexed-pages m ws δ f p I (solved m ws δ f p) cs)

------------------------------------------------------------------------
-- 1. One index

two-names : Keys 2
two-names = x , y , tt

-- The same index for all cuts, and for every fuel: nothing in it depends on the fuel.
all-cuts : map (indexed-asked 2 two-names [] 2 turns (made 2 two-names [] turns)) (every-cut mixed) ≡ map (cut-asked 2 two-names [] 2 turns) (every-cut mixed)
all-cuts = refl

all-fuels : map (λ f → indexed-asked 3 xyz [] f uneven (made 3 xyz [] uneven) ((0 , 1 ∷ []) ∷ (2 , 7 ∷ []) ∷ [])) (0 ∷ 1 ∷ 2 ∷ 3 ∷ [])
          ≡ map (λ f → cut-asked 3 xyz [] f uneven ((0 , 1 ∷ []) ∷ (2 , 7 ∷ []) ∷ [])) (0 ∷ 1 ∷ 2 ∷ 3 ∷ [])
all-fuels = refl

-- The name `x` is asked for at two splits and twice in a block, and was decided twice before. The newest
-- decision counts. The name `y` is drawn in the block, twice.
again-and-again : Plan (Bits 4)
again-and-again = split x (block 4 (y , x , y , x , tt) (var (inl tt) ≐ var (inr (inr (inl tt))) ∷ []) λ β → β) (split x (block 4 (x , x , y , y , tt) [] λ β → β) (block 4 (y , y , x , x , tt) [] λ β → β))

repeated : (δ : Decisions) → Set
repeated δ = indexed-asked 2 two-names δ 2 again-and-again (made 2 two-names δ again-and-again) ((3 , 0 ∷ []) ∷ (1 , 2 ∷ []) ∷ []) ≡ cut-asked 2 two-names δ 2 again-and-again ((3 , 0 ∷ []) ∷ (1 , 2 ∷ []) ∷ [])

all-repeated : repeated [] × (repeated ((x , true) ∷ []) × (repeated ((x , false) ∷ (x , true) ∷ []) × repeated ((y , true) ∷ [])))
all-repeated = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. The two readers differ

-- THE SMALLEST CASE. The request names `x`, and the plan draws nothing. Each value of `x` has a reply, and
-- the search has one answer.
drawn-by-none : Plan Nat
drawn-by-none = block 0 tt [] λ _ → 7

more-replies : (cut-asked 1 (x , tt) [] 0 drawn-by-none ((0 , 1 ∷ 2 ∷ []) ∷ []) ≡ just ((false , tt) , [] , 7) ∷ just ((true , tt) , [] , 7) ∷ nothing ∷ [])
             × (read 0 [] drawn-by-none 9 ≡ 7 ∷ [])
more-replies = refl , refl

-- With one name that is drawn they agree. With two names in another order than the plan's, the same results
-- come in another order.
other-order : Plan (Bits 2)
other-order = block 2 (y , x , tt) [] λ β → β

results : {m : Nat} → List (Maybe (Won m A)) → List A
results []                       = []
results (nothing ∷ rs)           = results rs
results (just (_ , _ , v) ∷ rs)  = v ∷ results rs

orders : (results (cut-asked 2 two-names [] 2 other-order ((0 , 1 ∷ 2 ∷ 3 ∷ []) ∷ [])) ≡ (false , false , tt) ∷ (true , false , tt) ∷ (false , true , tt) ∷ (true , true , tt) ∷ [])
       × (read 2 [] other-order 9 ≡ (false , false , tt) ∷ (false , true , tt) ∷ (true , false , tt) ∷ (true , true , tt) ∷ [])
orders = refl , refl

one-name : results (cut-asked 1 (x , tt) [] 1 (block 1 (x , tt) [] λ β → β) ((0 , 1 ∷ []) ∷ [])) ≡ read 1 [] (block 1 (x , tt) [] λ β → β) 9
one-name = refl

------------------------------------------------------------------------
-- 3. From each reply the reader goes on in the order of the search.

from : (ρ : Bits 2) → List (Bits 2)
from = on-from 2 two-names [] 2 other-order (made 2 two-names [] other-order) 2

goes-on-there : (from (false , true , tt) ≡ (true , false , tt) ∷ (true , true , tt) ∷ []) × (from (true , true , tt) ≡ (true , true , tt) ∷ [])
goes-on-there = refl , refl

-- A row that no reply has can be against a guard, and then there is no such state.
no-row : on-from 2 two-names [] 2 (block 2 (x , y , tt) (var (inl tt) ≠ var (inr (inl tt)) ∷ []) λ β → β) (made 2 two-names [] _) 2 (true , true , tt) ≡ []
no-row = refl

------------------------------------------------------------------------
-- 4. Wrong on purpose

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  -- After the reply to number k, the next replies are taken for the next results of the search.
  next-numbers : Nat → List A
  next-numbers k = results (cut-asked m ws δ f p ((k , suc k ∷ []) ∷ []))

-- Right for the plan's own order, and wrong for another one
order-fails : (next-numbers 2 two-names [] 2 other-order 1 ≡ (true , false , tt) ∷ (false , true , tt) ∷ [])
            × (from (false , true , tt) ≡ (true , false , tt) ∷ (true , true , tt) ∷ [])
order-fails = refl , refl

-- An index of no decisions, used where `x` was decided. Its type forbids it, so this takes the parts out. The
-- route has a draw too many, and one unit of fuel isn't enough any more.
decided-before : Decisions
decided-before = (x , true) ∷ []

with-index-of : (δ : Decisions) → Nat → Bits 2 → End Nat
with-index-of δ f = followed 2 two-names δ (Index.shared (made 2 two-names δ turns)) f

stale-fails : (with-index-of decided-before 1 (true , true , tt) ≡ ((y , true) ∷ [] , won 2)) × ((with-index-of [] 2 (true , true , tt) ≡ ((y , true) ∷ (x , true) ∷ [] , won 2))
            × (with-index-of [] 1 (true , true , tt) ≡ ((y , true) ∷ [] , halted)))
stale-fails = refl , refl , refl
