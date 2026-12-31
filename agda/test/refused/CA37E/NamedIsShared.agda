{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA37E: five blocks are named, since each four of them share a tuple. That doesn't say that all five share one.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA37E.NamedIsShared where

open import Kics.Base
open import CA27F.Union using (tuples)
open import CA37E.Blocks using (of-five ; the-five)
open import CA37E.Chain using (chain)

neighbour : tuples (of-five (chain false) the-five) ≡ 1
neighbour = refl

refused : tuples (of-five (chain true) the-five) ≡ 1
refused = refl
