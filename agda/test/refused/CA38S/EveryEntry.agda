{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38S: all entries of the book are added up, and not only those with one block. That is taken for a lower limit. The union has one tuple.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA38S.EveryEntry where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA38E.Evidence using (best)
open import CA38S.Controls using (after-first ; with-total)
open import CA38S.Gather using (book)

neighbour : with-total (best (book after-first)) ≡ 1
neighbour = refl

refused : with-total (size (book after-first)) ≡ 1
refused = refl
