{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13A, the controls: small trees on which a wrong stream gives itself away, and what the demands cost there.
module CA13A.Controls where

open import Kics.Base
open import Kics.Bag using (_≅_; id≅)
open import Kics.Runtime
open import CA13A.Strict
open import CA13A.Stream
open import CA13A.Work using (trace; to-end; to-answer; for-status; whole; handled)
open import CA13A.Trees

------------------------------------------------------------------------
-- A cut and then a success, a choice met again, one answer twice, no answer

a b : ID
a = []
b = true ∷ []

cut-then : Tree Nat
cut-then = choice a (choice b (ret 0) (ret 1)) (ret 7)

again : Tree Nat
again = choice a (choice a (ret 1) (ret 2)) (choice a (ret 3) (ret 4))

twice : Tree Nat
twice = choice a (ret 5) (choice b (ret 5) fail)

none : Tree Nat
none = choice a fail (choice b fail fail)

both-ways : (t : Tree Nat) (n : Nat) → Set
both-ways t n = (stream n t ≡ appended n [] t) × (decode (stream n t) ≡ strict n [] t)

cut-then-1 : (stream 1 cut-then ≡ yield 7 (done cut)) × both-ways cut-then 1
cut-then-1 = refl , refl , refl

-- The second look at `a` follows the first, and costs no fuel.
again-1 : (stream 1 again ≡ yield 1 (yield 4 (done exhausted))) × both-ways again 1
again-1 = refl , refl , refl

twice-2 : (stream 2 twice ≡ yield 5 (yield 5 (done exhausted))) × both-ways twice 2
twice-2 = refl , refl , refl

-- An empty list is one constructor, and its status tells absence from a lack of fuel.
none-2 : (stream 2 none ≡ done exhausted) × both-ways none 2
none-2 = refl , refl , refl
none-1 : (stream 1 none ≡ done cut) × both-ways none 1
none-1 = refl , refl , refl
none-0 : (stream 0 none ≡ done cut) × both-ways none 0
none-0 = refl , refl , refl

-- From a state that has decided `a` already.
decided-before : walk 0 ((a , true) ∷ []) again exhausted done ≡ yield 4 (done exhausted)
decided-before = refl

------------------------------------------------------------------------
-- Clients

add : Nat → Nat → Nat
add = _+_

fold-cut : fold add 0 (stream 1 cut-then) ≡ (7 , cut)
fold-cut = refl

fold-twice : fold add 0 (stream 2 twice) ≡ (10 , exhausted)
fold-twice = refl

-- After as many answers as there are, the end hasn't been seen. One more shows it.
stops : (take 1 (stream 1 cut-then) ≡ taken (7 ∷ []) nothing) × (take 2 (stream 1 cut-then) ≡ taken (7 ∷ []) (just cut))
stops = refl , refl

stops-at-once : take 0 (stream 2 none) ≡ taken [] nothing
stops-at-once = refl

------------------------------------------------------------------------
-- What demands enter: for the status of an outcome whose join waits, for that of the stream, for its first answer

costs : Nat → Tree Nat → Nat × Nat × Nat
costs n t = for-status n [] t , to-end (trace n t) , to-answer (trace n t)

full-costs : costs 4 (grow full 3) ≡ (31 , 31 , 5)
full-costs = refl

-- The same status, for 5 nodes or for 23.
cut-left-costs : costs 4 (grow cut-left 3) ≡ (5 , 23 , 12)
cut-left-costs = refl

late-costs : costs 4 (grow late 3) ≡ (17 , 17 , 17)
late-costs = refl

-- Appending handles an answer once for each side that it leaves: about n²/2 times on the chain to the left, and
-- d + 1 times for each of 2^d answers when there is a cut before each.
left-chain-handled : (handled 8 [] (grow left-chain 8) ≡ 36) × (handled 16 [] (grow left-chain 16) ≡ 136)
left-chain-handled = refl , refl
right-chain-handled : handled 16 [] (grow right-chain 16) ≡ 16
right-chain-handled = refl
cuts-handled : handled 4 [] (grow cuts 3) ≡ 32
cuts-handled = refl
