{-# OPTIONS --safe --cubical-compatible #-}

-- Twenty names come and go. If a release only empties the node, their branches stay.
-- expect: UnequalTerms
-- because: 20 != 0 of type Nat
module CA32K.BranchLeft where

open import Kics.Base
open import CA32K.Controls using (come-and-go ; drop-loose)
open import CA32K.Laws using (nodes)
open import CA32K.Named

accepted : nodes (come-and-go drop 20 0 leaf) ≡ 0
accepted = refl

refused : nodes (come-and-go drop-loose 20 0 leaf) ≡ 0
refused = refl
