{-# OPTIONS --safe --cubical-compatible #-}

-- Twenty members come and go. If a release leaves the name in the group, the walk along the family has twenty nodes, and nobody is there.
-- expect: UnequalTerms
-- because: 20 != 0 of type Nat
module CA33K.NameLeft where

open import Kics.Base
open import CA32K.Laws using (nodes)
open import CA33K.Controls using (come-and-go)
open import CA33K.Families using (drop ; leaf)

accepted : nodes (come-and-go drop 20 0 leaf) ≡ 0
accepted = refl

refused : nodes (come-and-go (λ _ G → G) 20 0 leaf) ≡ 0
refused = refl
