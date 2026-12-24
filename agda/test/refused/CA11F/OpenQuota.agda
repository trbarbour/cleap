{-# OPTIONS --safe --cubical-compatible #-}

-- For a tree that isn't known, no fixed quota drains the run. The size of the tree does.
-- expect: UnequalTerms
-- because: ⊤ !=< Drained
module CA11F.OpenQuota where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine
open import CA11F.Meaning
open import CA11F.Work

accepted : {A : Set} (n : Nat) (t : Tree A) → Drained (finish (start n [] t))
accepted n t = finish-drained (start n [] t)

refused : {A : Set} (n : Nat) (t : Tree A) → Drained (resume 5 (start n [] t))
refused n t = tt
