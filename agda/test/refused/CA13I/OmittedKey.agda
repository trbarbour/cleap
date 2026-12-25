{-# OPTIONS --safe --cubical-compatible #-}

-- A list without `b` doesn't cover the tree: agreement on `a` alone says nothing of `b`.
-- expect: UnequalTerms
-- because: [] != false ∷ [] of type List Bool
module CA13I.OmittedKey where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys
open import CA13I.Replay
open import CA13I.Cache
open import CA13I.Controls

accepted : Covers (a ∷ b ∷ a ∷ []) small
accepted h = h

refused : Covers (a ∷ a ∷ []) small
refused h = h
