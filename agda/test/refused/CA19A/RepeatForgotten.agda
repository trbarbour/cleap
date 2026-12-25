{-# OPTIONS --safe --cubical-compatible #-}

-- Without the equality for the repeat the solver also lists rows in which one key has two values.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA19A.RepeatForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA19A.Client
open import CA19A.Controls

accepted : answers (search 1 [] (program 2 twice [] whole)) ≡ solved 2 [] twice []
accepted = refl

refused : answers (search 1 [] (program 2 twice [] whole)) ≡ forgetful 2 [] twice []
refused = refl
