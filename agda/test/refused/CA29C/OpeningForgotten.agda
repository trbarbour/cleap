{-# OPTIONS --safe --cubical-compatible #-}

-- An account of the index that leaves out the writes for the decisions. That is right only without decisions.
-- expect: UnequalTerms
-- because: 202 != 22 of type Nat
module CA29C.OpeningForgotten where

open import Kics.Base
open import CA29C.Controls
open import CA29C.Cost

accepted : indexing 5 [] (up-to-five 20) ≡ without-opening 5 [] (up-to-five 20)
accepted = refl

refused : indexing 1 δ₈ (behind 20 one , tt) ≡ without-opening 1 δ₈ (behind 20 one , tt)
refused = refl
