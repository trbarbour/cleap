{-# OPTIONS --safe --cubical-compatible #-}

-- A count that knows only how deep the lookups are. It is right for the query's own
-- identifiers, and refused for others of the same lengths at the same depths.
-- expect: UnequalTerms
-- because: 2 != 14 of type
module CA10C.DepthModel where

open import Kics.Base
open import CA10C.Count
open import CA10C.Chains
open import CA10C.Examples using (counts)
open import CA10C.Formula using (total)

holds : counts 4 (chain (along prefix 0 4)) ≡ total 4
holds = refl

fails : counts 4 (chain (along scattered 0 4)) ≡ total 4
fails = refl
