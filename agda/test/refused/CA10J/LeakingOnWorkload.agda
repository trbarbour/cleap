{-# OPTIONS --safe --cubical-compatible #-}

-- CA10D's store that leaks from one side of a choice to the other agrees with the
-- runtime on `upTo`. On the shared workload it loses answers.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA10J.LeakingOnWorkload where

open import Kics.Base
open import Kics.Runtime
open import CA10D.Controls using (leaking)
import CA10F.Workload as W
open import CA10J.Searches

on-chain : leaking 2 (W.tree W.chain 2) ≡ searchBy trie strict 2 (W.tree W.chain 2)
on-chain = refl

on-triangle : leaking 3 (W.tree W.full 2) ≡ searchBy trie strict 3 (W.tree W.full 2)
on-triangle = refl
