{-# OPTIONS --safe --cubical-compatible #-}

-- Two solvers give the same answers, and not the same witnesses.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA15C.SameWitness where

open import Kics.Base
open import CA15C.Aged
open import CA15C.Controls

accepted : ask aged fine ≡ ask tabled fine
accepted = refl

refused : shown aged ≡ shown tabled
refused = refl
