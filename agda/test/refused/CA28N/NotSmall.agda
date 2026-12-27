{-# OPTIONS --safe --cubical-compatible #-}

-- The tree at the first pair has three nodes. A client with a limit of two may not have it.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA28N.NotSmall where

open import Kics.Base
open import CA28N.Bound
open import CA28N.Client
open import CA28N.First
open import CA28N.Controls

accepted : Small 3 own-tree
accepted = own-tree-small

refused : Small 2 own-tree
refused (zero , y)  = tt
refused (suc x , y) = tt
