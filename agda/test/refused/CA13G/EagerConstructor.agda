{-# OPTIONS --safe --cubical-compatible #-}

-- The constructor is there, and an eager traversal doesn't get past the failed tail.
-- expect: UnequalTerms
-- because: Derivation [] (eager constructor-of (listᴸ [] failedTail)) cell
module CA13G.EagerConstructor where

open import Kics.Base
open import Kics.Runtime
open import CA13G.Source
open import CA13G.Observe
open import CA13G.Correspond
open import CA13G.Eager
open import CA13G.Cases

control : Derivation [] (constructorᴸ (listᴸ [] failedTail)) cell
control = refl

wrong : Derivation [] (eager constructor-of (listᴸ [] failedTail)) cell
wrong = refl
