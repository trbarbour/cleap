{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36B: the status of the walked part is taken for that of the whole search.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA36B.WalkedIsAll where

open import Kics.Base
open import Kics.Runtime
open import CA15E.Prune using (walked)
open import CA35B.Guarded using (except-at)
open import CA36B.Guard
open import CA36B.Walk hiding (refused)

accepted : ask-guard when-known 20 0 [] 1 4 0 1 1 [] ≡ search 0 [] (except-at [] 1 4 0 1 1)
accepted = refl

refused : walked (report-of (guard-made when-known 20 0 [] 1 4 0 1 1 [])) ≡ status (search 0 [] (except-at [] 1 4 0 1 1))
refused = refl
