{-# OPTIONS --safe --cubical-compatible #-}

-- The budget is spent. One constraint more would show the contradiction, but nobody has looked.
-- expect: UnequalTerms
-- because: != impossible of type Narrowed 2
module CA15D.StoppedIsNoVerdict where

open import Kics.Base
open import CA13H.Language
open import CA15D.Rows
open import CA15D.Answer
open import CA15D.Listed
open import CA15D.Controls

accepted : from bad 2 ≡ just impossible
accepted = refl

refused : from bad 1 ≡ just impossible
refused = refl
