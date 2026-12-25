{-# OPTIONS --safe --cubical-compatible #-}

-- Only the repetitions are asked of a row, and the earlier decision isn't.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA18D.ForgottenPreset where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word
open import CA18D.Paths
open import CA18D.Order
open import CA18D.Keyed
open import CA18D.Controls

accepted : fitting 2 [] (a , a , tt) ≡ select (aliases 2 (a , a , tt)) (rows 2)
accepted = refl

refused : fitting 2 ((a , true) ∷ []) (a , a , tt) ≡ select (aliases 2 (a , a , tt)) (rows 2)
refused = refl
