{-# OPTIONS --safe --cubical-compatible #-}

-- CA10C's control without lookups has the outcome of the search on `upTo`, so there its
-- time bounds what any store can gain. On the shared workload it has another outcome.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA10J.WithoutLookups where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Chains using (unlooked)
import CA10F.Workload as W

on-chain : unlooked 2 (W.tree W.chain 2) ≡ search 2 [] (W.tree W.chain 2)
on-chain = refl

on-triangle : unlooked 4 (W.tree W.full 1) ≡ search 4 [] (W.tree W.full 1)
on-triangle = refl
