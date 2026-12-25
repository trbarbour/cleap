{-# OPTIONS --safe --cubical-compatible #-}

-- A result that is seen stands for all completions of the hidden bits. The number of results seen leaves them out.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA19E.HiddenForgotten where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA19E.Count
open import CA19E.Controls

accepted : all-completions after ≡ 4
accepted = refl

refused : all-completions after ≡ size (seen 3 1 after)
refused = refl
