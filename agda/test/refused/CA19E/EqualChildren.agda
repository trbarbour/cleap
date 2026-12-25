{-# OPTIONS --safe --cubical-compatible #-}

-- One alternative has one completion and the other has two. A product needs equal numbers.
-- expect: UnequalTerms
-- because: 3 != 4 of type Nat
module CA19E.EqualChildren where

open import Kics.Base
open import CA18H.Lists using (_*_)
open import CA18C.Controls using (seen-is)
open import CA19E.Count
open import CA19E.Controls

accepted : all-completions (narrowed 2 1 1 (seen-is true) x-or-y) ≡ 1 + 2
accepted = refl

refused : all-completions (narrowed 2 1 1 (seen-is true) x-or-y) ≡ derivations (narrowed 2 1 1 (seen-is true) x-or-y) * 2
refused = refl
