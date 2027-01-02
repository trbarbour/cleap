{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38S: with one direct solve too few the upper limit is taken for the number.
-- expect: UnequalTerms
-- because: 9 != 8 of type Nat
module CA38S.OneTooFew where

open import Kics.Base
open import CA30R.Ledger using (highest)
open import CA37F.Controls using (two-are-enough)
open import CA38S.Controls using (count ; between ; _,_,,_,_)

neighbour : highest (between (count two-are-enough (100 , 100 ,, 100 , 11 ∷ []))) ≡ 8
neighbour = refl

refused : highest (between (count two-are-enough (100 , 100 ,, 100 , 10 ∷ []))) ≡ 8
refused = refl
