{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21K: a replacement whose ordinary route doesn't pass its status on. The answers
-- are right, and what is told of the status isn't CA19F's.
-- expect: UnequalTerms
-- because: not-known
module CA21K.FallbackForgotten where

open import Kics.Base
open import Kics.Runtime using (Tree; Outcome; answers; search)
open import CA15E.Prune using (Told; not-known)
open import CA19F.Package using (plain; quick)
open import CA21K.Once

answers-only : Outcome (Nat × Nat) → List (Nat × Nat) × Told
answers-only o = answers o , not-known

accepted : (k m : Nat) (T : Tree (Nat × Nat)) → quick-once k m plain T ≡ quick k m plain T
accepted k m T = refl

wrong : (k m : Nat) (T : Tree (Nat × Nat)) → answers-only (search m [] T) ≡ quick k m plain T
wrong k m T = refl
