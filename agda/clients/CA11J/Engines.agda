{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11J, the part that runs: one name for each search that a client can choose. An
-- engine is a store for the decisions and a `join` for the two sides of a choice. No
-- proof is here; CA11J.Certified has what holds of every engine.
--
-- `reference` is what the study compares with, the list with the `join` that finishes both
-- sides first. It is CA11B's fixed copy, so a change of the runtime doesn't change it.
-- Whoever names no engine gets Kics.Runtime's `search`, as before this step.
module CA11J.Engines where

open import Kics.Base
open import Kics.Runtime using (Tree; Outcome)
import CA10J.Searches as S
open S using (Join; strict; waiting) public
open import CA11C.Compressed using (searchᶜ; waitingᶜ)

data Store : Set where
  list       : Store     -- the runtime's: a list of decisions
  trie       : Store     -- CA10D's: a node for each bit, kept for comparison
  compressed : Store     -- CA11C's: a node where keys part, with the bits up to it as its label

infix 5 _with-join_
record Engine : Set where
  constructor _with-join_
  field
    store : Store
    join  : Join

reference : Engine
reference = list with-join strict

search-by : {A : Set} → Engine → Nat → Tree A → Outcome A
search-by (list with-join j) = S.searchBy S.list j
search-by (trie with-join j) = S.searchBy S.trie j
search-by (compressed with-join strict)  = searchᶜ
search-by (compressed with-join waiting) = waitingᶜ
