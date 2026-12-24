{-# OPTIONS --safe --cubical-compatible #-}

-- For a program that isn't known, the walk of the search with a trie and the induced reader
-- aren't one reader by definition. That they agree has to be proved (`own-reads`).
-- expect: UnequalTerms
-- because: from (link p v) (own-reader p n m) !=
module CA11D.ByDefinition where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10A.Answers
open import CA10J.Linked
open import CA10J.Searches
open import CA10J.Agreement using (answers-by)
open import CA11D.Operational

module _ (p : Linked) (n : Nat) {v : Val (ty p)} (m : v ∈ answers (trieward p n)) where

  proved : from (link p v) (own-reader p n m) ≡ founded (answers-by trie waiting p n) m
  proved = own-reads p n m

  by-definition : from (link p v) (own-reader p n m) ≡ founded (answers-by trie waiting p n) m
  by-definition = refl
