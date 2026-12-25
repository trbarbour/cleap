{-# OPTIONS --safe --cubical-compatible #-}

-- The two waiting copies are the same tree. The evidence for the one entered from the left doesn't serve the other.
-- expect: UnequalTerms
-- because: (5 ≡ v) !=< ⊥
module CA14A.OtherDecision where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA14A.Harmless
open import CA14A.Stable
open import CA14A.Controls

accepted : Harmless (item ((a , false) ∷ []) (choice a fail (ret 5)) ∷ [])
accepted = again-left , tt

refused : Harmless (item ((a , true) ∷ []) (choice a fail (ret 5)) ∷ [])
refused = again-left , tt
