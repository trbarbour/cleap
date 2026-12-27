{-# OPTIONS --safe --cubical-compatible #-}

-- An index without the decisions. The rows of a decided key are then not told from the others.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA27D.PresetsForgotten where

open import Kics.Base
open import CA15A.Solve using (by-store)
open import CA18D.Word using (length)
open import CA27D.Controls
open import CA27D.Index

accepted : length (by-store 3 (without-presets 3 [] xyx)) ≡ length (by-store 3 (indexed 3 [] xyx))
accepted = refl

refused : length (by-store 3 (without-presets 3 δ₁ xyx)) ≡ length (by-store 3 (indexed 3 δ₁ xyx))
refused = refl
