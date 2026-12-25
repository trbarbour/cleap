{-# OPTIONS --safe --cubical-compatible #-}

-- Two alternatives give one row to two paths once the label is left out.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA15B.ForgottenLabel where

open import Kics.Base
open import Kics.Bag using (from)
open import Kics.Runtime hiding (run ; _≤_)
open import CA15B.Program
open import CA15B.Regions
open import CA15B.Count
open import CA15B.Link
open import CA15B.Later
open import CA15B.Controls

accepted : (ρ : Bits 2) (p q : Followed 3 (false , ρ) (paths 3 1 (none 3) doubled)) → p ≡ q
accepted = one-owner false

refused : (ρ : Bits 2) → first ρ ≡ second ρ
refused (_ , _ , _) = refl
