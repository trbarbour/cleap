{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19B, closed cases with results written by hand, and wrong accounts refuted.
module CA19B.Controls where

open import Kics.Base
open import Kics.Bag using (cong ; each)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA15A.Solve using (by-store)
open import CA18D.Word using (need)
open import CA19B.Told
open import CA19B.Plan
open import CA19B.Exact
open import CA19B.Words
open import CA19B.Table

a b c : ID
a = false ∷ []
b = true ∷ []
c = false ∷ false ∷ []

-- Never true of the one bit of a row
contrary : Guards 1
contrary = first ≐ bit true ∷ first ≐ bit false ∷ []

-- Never true, without a bit
refuse : Guards 0
refuse = bit true ≐ bit false ∷ []

sevens : ID → ID → Plan Nat
sevens x y = conditional x y [] 7 [] λ _ → 7

------------------------------------------------------------------------
-- 1. Two open keys, not the same. Every result is 7.

words : Plan (List Bool)
words = conditional a b [] (false ∷ []) [] λ d → true ∷ d ∷ []

three-words : search 2 [] (tree words) ≡ outcome ((false ∷ []) ∷ (true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) exhausted
three-words = refl

by-fuel : (search 0 [] (tree (sevens a b)) ≡ outcome [] cut)
        × (search 1 [] (tree (sevens a b)) ≡ outcome (7 ∷ []) cut)
        × (search 2 [] (tree (sevens a b)) ≡ outcome (7 ∷ 7 ∷ 7 ∷ []) exhausted)
by-fuel = refl , refl , refl

-- The store gives the same, also when it runs.
by-fuel-store : (from-store 0 [] (sevens a b) ≡ outcome [] cut)
              × (from-store 1 [] (sevens a b) ≡ outcome (7 ∷ []) cut)
              × (from-store 2 [] (sevens a b) ≡ outcome (7 ∷ 7 ∷ 7 ∷ []) exhausted)
by-fuel-store = refl , refl , refl

-- For any two such keys and any earlier decisions
module _ (x y : ID) (δ : Decisions) (u : decided x δ ≡ nothing) (v : decided y ((x , true) ∷ δ) ≡ nothing) where

  early-alone : search 1 δ (tree (sevens x y)) ≡ outcome (7 ∷ []) cut
  early-alone rewrite u | v = refl

  all-three : (f : Nat) → search (suc (suc f)) δ (tree (sevens x y)) ≡ outcome (7 ∷ 7 ∷ 7 ∷ []) exhausted
  all-three f rewrite u | v = refl

-- Three paths, and four completions of the two keys: two, one and one.
four : (completions 2 (a , b , tt) [] ((a , false) ∷ []) ≡ (false , false , tt) ∷ (false , true , tt) ∷ [])
     × (completions 2 (a , b , tt) [] ((a , true) ∷ (b , false) ∷ []) ≡ (true , false , tt) ∷ [])
     × (completions 2 (a , b , tt) [] ((a , true) ∷ (b , true) ∷ []) ≡ (true , true , tt) ∷ [])
     × (size (solved 2 [] (a , b , tt) []) ≡ 4)
four = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. One key twice, and keys that were decided

-- After `true` the second draw is `true` again and costs nothing.
one-key : (search 1 [] (tree (conditional a a [] (false ∷ []) [] λ d → true ∷ d ∷ [])) ≡ outcome ((false ∷ []) ∷ (true ∷ true ∷ []) ∷ []) exhausted)
        × (search 0 [] (tree (sevens a a)) ≡ outcome [] cut)
one-key = refl , refl

-- `false` was decided: no fuel, and nobody asks for `b`.
decided-early : search 0 ((a , false) ∷ []) (tree (sevens a b)) ≡ outcome (7 ∷ []) exhausted
decided-early = refl

decided-late : (search 0 ((a , true) ∷ []) (tree (sevens a b)) ≡ outcome [] cut)
             × (search 1 ((a , true) ∷ []) (tree (sevens a b)) ≡ outcome (7 ∷ 7 ∷ []) exhausted)
             × (search 0 ((a , true) ∷ (b , false) ∷ []) (tree (sevens a b)) ≡ outcome (7 ∷ []) exhausted)
decided-late = refl , refl , refl

------------------------------------------------------------------------
-- 3. Failures after the draws. A stopped branch counts, whatever its guards would say.

late-fails : Plan Nat
late-fails = conditional a b [] 7 contrary λ _ → 7

late-fails-by-fuel : (search 1 [] (tree late-fails) ≡ outcome (7 ∷ []) cut)
                   × (search 2 [] (tree late-fails) ≡ outcome (7 ∷ []) exhausted)
                   × (size (stopped 1 [] late-fails) ≡ 1)
                   × (stopped 2 [] late-fails ≡ [])
late-fails-by-fuel = refl , refl , refl , refl

-- No word succeeds at all, and the search is still cut at fuel 0 and 1.
all-fail : Plan Nat
all-fail = conditional a b refuse 7 contrary λ _ → 7

all-fail-by-fuel : (search 0 [] (tree all-fail) ≡ outcome [] cut)
                 × (search 1 [] (tree all-fail) ≡ outcome [] cut)
                 × (search 2 [] (tree all-fail) ≡ outcome [] exhausted)
all-fail-by-fuel = refl , refl , refl

-- The route is against a decision: the branch isn't there, so it doesn't stop.
not-there : (search 0 ((a , false) ∷ []) (tree all-fail) ≡ outcome [] exhausted) × (stopped 0 ((a , false) ∷ []) all-fail ≡ [])
not-there = refl , refl

------------------------------------------------------------------------
-- 4. A second conditional, and a second key that depends on the first bit

nested : Plan (List Bool)
nested = split a (block 0 tt [] λ _ → false ∷ []) (split b (block 0 tt [] λ _ → true ∷ false ∷ [])
  (block 1 (c , tt) [] λ ρ → true ∷ true ∷ fst ρ ∷ []))

nested-by-fuel : (search 1 [] (tree nested) ≡ outcome ((false ∷ []) ∷ []) cut)
               × (search 2 [] (tree nested) ≡ outcome ((false ∷ []) ∷ (true ∷ false ∷ []) ∷ []) cut)
               × (search 3 [] (tree nested) ≡ outcome ((false ∷ []) ∷ (true ∷ false ∷ []) ∷ (true ∷ true ∷ false ∷ []) ∷ (true ∷ true ∷ true ∷ []) ∷ []) exhausted)
nested-by-fuel = refl , refl , refl

-- From the theorem, not by running: the prices of its three branches
nested-prices : map (word-price []) (branches nested) ≡ 1 ∷ 2 ∷ 3 ∷ []
nested-prices = refl

other-key : Plan (Bool × Bool)
other-key = split a (block 1 (b , tt) [] λ ρ → false , fst ρ) (block 1 (c , tt) [] λ ρ → true , fst ρ)

other-key-found : search 1 ((c , true) ∷ []) (tree other-key) ≡ outcome ((true , true) ∷ []) cut
other-key-found = refl

------------------------------------------------------------------------
-- 5. Wrong accounts, each wrong in one respect

-- A free bit in the short row: every program is a fixed word of two draws.
Padded : Set
Padded = (x y : ID) (δ : Decisions) (f : Nat) → search f δ (tree (sevens x y)) ≡ search f δ (program 2 (x , y , tt) [] λ _ → 7)
not-padded : Padded → ⊥
not-padded p with cong (λ o → size (answers o)) (p a b [] 2)
... | ()

-- The price of the longest word, asked for in advance
Deepest : Set
Deepest = (x y : ID) (δ : Decisions) (f : Nat) → suc f ≤ need 2 δ (x , y , tt) → search f δ (tree (sevens x y)) ≡ outcome [] cut
not-deepest : Deepest → ⊥
not-deepest d with d a b [] 1 tt
... | ()

-- The status is read from the words that would succeed.
from-successes : Nat → Decisions → Plan Nat → Status
from-successes f δ p = cut-if-any (select (λ β → stops f δ β && any-row (word-rows δ β)) (branches p))
  where
  any-row : {A : Set} → List A → Bool
  any-row []      = false
  any-row (_ ∷ _) = true
SuccessesDecide : Set
SuccessesDecide = (p : Plan Nat) (f : Nat) (δ : Decisions) → status (search f δ (tree p)) ≡ from-successes f δ p
not-by-successes : SuccessesDecide → ⊥
not-by-successes s with s all-fail 1 []
... | ()
-- As long as every branch succeeds, it can't be noticed.
unnoticed : (from-successes 0 [] (sevens a b) ≡ cut) × (from-successes 1 [] (sevens a b) ≡ cut) × (from-successes 2 [] (sevens a b) ≡ exhausted)
unnoticed = refl , refl , refl

-- The solver is asked without the keys: a second draw of `a` would be free.
solver-alone : (by-store 1 [] ≡ (false , tt) ∷ (true , tt) ∷ []) × (solved 1 ((a , true) ∷ []) (a , tt) [] ≡ (true , tt) ∷ [])
solver-alone = refl , refl
