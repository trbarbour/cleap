{-# OPTIONS --safe --cubical-compatible #-}

-- A caller's condition speaks of visible bits. This answer shows one, and there is no name for another.
-- expect: UnequalTerms
-- because: !=< ⊥
module CA18C.UnseenBit where

open import Kics.Base
open import CA13H.Language
open import CA18C.Spec
open import CA18C.Whole
open import CA18C.Controls

accepted : List (Tagged 3 1)
accepted = delivered 3 1 1 (inl tt is true ∷ []) both-x

refused : List (Tagged 3 1)
refused = delivered 3 1 1 (inr (inl tt) is true ∷ []) both-x
