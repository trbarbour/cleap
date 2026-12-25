{-# OPTIONS --safe --cubical-compatible #-}

-- Only the earlier decisions are asked of a row, and the two positions of one key may differ.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA18D.ForgottenAlias where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word
open import CA18D.Paths
open import CA18D.Order
open import CA18D.Keyed
open import CA18D.Controls

accepted : answers (search 2 [] (program 2 (a , b , tt) [] row)) ≡ select (presets 2 [] (a , b , tt)) (rows 2)
accepted = refl

refused : answers (search 2 [] (program 2 (a , a , tt) [] row)) ≡ select (presets 2 [] (a , a , tt)) (rows 2)
refused = refl
