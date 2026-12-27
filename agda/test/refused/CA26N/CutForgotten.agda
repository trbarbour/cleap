{-# OPTIONS --safe --cubical-compatible #-}

-- The record finds no room, the search after it is cut, and the end is called complete.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA26N.CutForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA26N.Controls
open import CA26N.Scoped

accepted : Limited-pairs.in-scope 0 2 [] nested wide ≡ outcome [] cut
accepted = refl

refused : Limited-pairs.in-scope 0 2 [] nested wide ≡ outcome [] exhausted
refused = refl
