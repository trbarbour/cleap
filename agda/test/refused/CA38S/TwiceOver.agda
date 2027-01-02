{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38S: the same certificates come again in a second turn, and both totals are added up. The union has one tuple.
-- expect: UnequalTerms
-- because: 6 != 1 of type Nat
module CA38S.TwiceOver where

open import Kics.Base
open import CA38E.Evidence using (best)
open import CA38S.Controls using (after-first ; second-time ; with-total)
open import CA38S.Gather using (book)

neighbour : with-total (best (book second-time)) ≡ 1
neighbour = refl

refused : with-total (best (book after-first) + best (book second-time)) ≡ 1
refused = refl
