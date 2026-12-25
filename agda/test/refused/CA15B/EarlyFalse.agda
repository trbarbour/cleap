{-# OPTIONS --safe --cubical-compatible #-}

-- A bit that was not read is settled as `false` before the condition `y = true` comes.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA15B.EarlyFalse where

open import Kics.Base
open import Kics.Bag using (from)
open import Kics.Runtime hiding (run ; _≤_)
open import CA15B.Program
open import CA15B.Regions
open import CA15B.Count
open import CA15B.Link
open import CA15B.Later
open import CA15B.Controls

accepted : Within 2 (narrow 2 y true ⟪ F , — ⟫) ⟨ false , true ⟩
accepted = refl , refl , tt

refused : Within 2 (narrow 2 y true ⟪ F , — ⟫) (settle 2 ⟪ F , — ⟫)
refused = refl , refl , tt
