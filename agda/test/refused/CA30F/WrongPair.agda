{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30F: the first block lies in the second. Then the triple is the pair of the first and
-- the third, and not that of the second and the third.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA30F.WrongPair where

open import Kics.Base
open import CA27F.Union using (joint ; tuples)
open import CA28P.Three using (triple)
open import CA29E.Controls using (x-true ; h-true)
open import CA30F.Controls using (every)

accepted : tuples (triple x-true every h-true) ≡ tuples (joint x-true h-true)
accepted = refl

refused : tuples (triple x-true every h-true) ≡ tuples (joint every h-true)
refused = refl
