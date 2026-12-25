{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17A, closed trees whose orders are written by hand, and a machine that is wrong
-- in one respect: only the words of the answers show it.
module CA17A.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA10E.Fuel using (need)
open import CA11E.Controls using (a; b; again; sevens; barren; residue)
open import CA11F.Machine using (item; onto)
open import CA12A.Controls using (c; deep)
open import CA14G.Machine
open import CA14G.Demand using (opening; requests; given)
open import CA14G.Rounds using (Empty; keeping)
open import CA17A.Sorting using (map; sort)
open import CA17A.Order
open import CA17A.Prefix
open import CA17A.Words
open Keep

-- What is proved of the rounds, computed from the reference alone.
sorted : Nat → Decisions → Tree Nat → List Nat
sorted b δ t = map fst (sort (λ o → max b (cost δ t o)) (successes δ t))

words : Nat → Decisions → Tree Nat → List Word
words b δ t = map (word δ t) (sort (λ o → max b (cost δ t o)) (successes δ t))

------------------------------------------------------------------------
-- The smallest tree in which the first limit matters: prices 2, 2 and 1 from left to right

split : Tree Nat
split = choice a (choice b (ret 1) (ret 2)) (ret 3)

split-costs : map (cost [] split) (successes [] split) ≡ 2 ∷ 2 ∷ 1 ∷ []
split-costs = refl

split-0 : (emitted (keeping [] split 0 (steps 2)) ≡ 3 ∷ 1 ∷ 2 ∷ []) × (sorted 0 [] split ≡ 3 ∷ 1 ∷ 2 ∷ [])
split-0 = refl , refl
split-1 : (emitted (keeping [] split 1 (steps 1)) ≡ 3 ∷ 1 ∷ 2 ∷ []) × (sorted 1 [] split ≡ 3 ∷ 1 ∷ 2 ∷ [])
split-1 = refl , refl
split-2 : (emitted (keeping [] split 2 (steps 0)) ≡ 1 ∷ 2 ∷ 3 ∷ []) × (sorted 2 [] split ≡ 1 ∷ 2 ∷ 3 ∷ [])
split-2 = refl , refl

-- So another first limit, once something was handed over, may contradict what was handed over.
other-beginning : (chunks [] split 1 ((1 , 100) ∷ []) ≡ (3 ∷ []) ∷ []) × (chunks [] split 2 ((1 , 100) ∷ []) ≡ (1 ∷ []) ∷ [])
other-beginning = refl , refl

------------------------------------------------------------------------
-- A larger step: what comes within reach at one limit stays from left to right

-- Prices 3 and 1. The limits are 0 and 3, so both land at 3.
one-landing : (map (landing 0 (2 ∷ [])) (3 ∷ 1 ∷ []) ≡ 3 ∷ 3 ∷ []) × (emitted (keeping [] deep 0 (2 ∷ [])) ≡ 1 ∷ 2 ∷ [])
one-landing = refl , refl
two-landings : (map (landing 0 (0 ∷ 1 ∷ [])) (3 ∷ 1 ∷ []) ≡ 3 ∷ 1 ∷ []) × (emitted (keeping [] deep 0 (0 ∷ 1 ∷ [])) ≡ 2 ∷ 1 ∷ [])
two-landings = refl , refl

------------------------------------------------------------------------
-- A decided key, equal values, failures

-- Every choice has the decided key, so there is one answer, at no price, and the first round gives it.
decided-root : (map (cost ((a , false) ∷ []) again) (successes ((a , false) ∷ []) again) ≡ 0 ∷ []) × (chunks ((a , false) ∷ []) again 0 ((1 , 100) ∷ []) ≡ (0 ∷ []) ∷ [])
decided-root = refl , refl

-- The first choice is decided and the next one is open. The words say both branches.
half-decided : words 0 ((a , true) ∷ []) sevens ≡ (true ∷ false ∷ []) ∷ (true ∷ true ∷ []) ∷ []
half-decided = refl

-- Equal values of different prices: the right one, at price 1, is first at limit 0 or 1.
unequal : Tree Nat
unequal = choice a (choice b fail (ret 7)) (ret 7)

unequal-words : (words 0 [] unequal ≡ (true ∷ []) ∷ (false ∷ true ∷ []) ∷ []) × (words 2 [] unequal ≡ (false ∷ true ∷ []) ∷ (true ∷ []) ∷ [])
unequal-words = refl , refl

no-successes : (successes [] barren ≡ []) × (chunks [] barren 0 ((1 , 100) ∷ []) ≡ [] ∷ [])
no-successes = refl , refl

-- The client has all there is, and the search isn't over: a choice waits, and both its sides fail.
all-but-not-over : (chunks [] residue 1 ((9 , 3) ∷ []) ≡ sorted 1 [] residue ∷ []) × (Empty (later (now′ (ask by-one 9 3 (opening 1 0 [] residue)))) → ⊥)
all-but-not-over = refl , λ e → e

------------------------------------------------------------------------
-- A client that stops within a round

-- 5 transitions: past the raise, and one of the two answers of the second round.
within-a-round : (chunks [] split 1 ((3 , 5) ∷ []) ≡ (3 ∷ 1 ∷ []) ∷ []) × (now (now′ (ask by-one 3 5 (opening 1 0 [] split))) ≡ item 0 ((b , true) ∷ (a , false) ∷ []) (ret 2) ∷ [])
within-a-round = refl , refl

------------------------------------------------------------------------
-- A wrong machine: it opens what waits in the order in which it was found last

pairs : Tree Nat
pairs = choice a (choice b (ret 7) fail) (choice c (ret 7) fail)

module Reversed {A : Set} where

  tickʳ : Search A → Search A
  tickʳ (search′ g (state vs [] ws))             = search′ g (state vs (opened g (onto ws []) []) [])
  tickʳ (search′ g (state vs (item n δ t ∷ k) ws)) = search′ g (advance vs ws n δ t k)

  runʳ : Nat → Search A → List A
  runʳ zero    s = fst (collect (now′ s))
  runʳ (suc q) s = runʳ q (tickʳ s)

right-values : (given (chunks [] pairs 1 ((3 , 100) ∷ [])) ≡ 7 ∷ 7 ∷ []) × (Reversed.runʳ 8 (opening 1 0 [] pairs) ≡ 7 ∷ 7 ∷ [])
right-values = refl , refl

right-words : map fst (given (marked-chunks [] pairs 1 ((3 , 100) ∷ []))) ≡ (false ∷ false ∷ []) ∷ (true ∷ false ∷ []) ∷ []
right-words = refl
wrong-words : map fst (Reversed.runʳ 8 (opening 1 0 [] (marked pairs))) ≡ (true ∷ false ∷ []) ∷ (false ∷ false ∷ []) ∷ []
wrong-words = refl
