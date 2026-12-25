{-# OPTIONS --safe --cubical-compatible #-}

-- The same as a claim about regions, which no unfolding has a part in: freshness fails.
-- expect: UnequalTerms
-- because: (false ∷ right s) != s of type (List Bool)
module CA13E.RegionAtCall where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Kics.Examples hiding (one)
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate
open import Link.Places
open import Translated using (+ᵗ; coinᵗ; weighᵗ)
open import CA13E.Beside
open import CA13E.Step
open import CA13E.Equations
open import CA13E.Programs
open import CA13E.Applied

accepted : (s : Supply) → at (ident s) ⊆ beside (R ∷ L ∷ []) s
accepted s i e = inl e

refused : (s : Supply) → at (ident (left (right s))) ⊆ beside (R ∷ L ∷ []) s
refused s i e = inl e
