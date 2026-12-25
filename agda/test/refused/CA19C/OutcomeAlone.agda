{-# OPTIONS --safe --cubical-compatible #-}

-- Two programs have the same outcome. The rows behind it differ.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA19C.OutcomeAlone where

open import Kics.Base
open import CA18C.Whole using (delivered)
open import CA18C.Controls
open import CA19C.Noted
open import CA19C.Controls

accepted : runs 1 if-false ≡ runs 1 if-true
accepted = refl

refused : delivered 3 1 1 [] if-false ≡ delivered 3 1 1 [] if-true
refused = refl
