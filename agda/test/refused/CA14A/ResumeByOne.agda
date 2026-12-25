{-# OPTIONS --safe --cubical-compatible #-}

-- `resume 1` after budget 1 is budget 3, and not budget 2.
-- expect: UnequalTerms
-- because: != [] of type List Nat
module CA14A.ResumeByOne where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA14A.Harmless
open import CA14A.Stable
open import CA14A.Controls

accepted : found (resume 1 (layers 1 (start [] later))) ≡ answers (ranked 3 [] later)
accepted = refl

refused : found (resume 1 (layers 1 (start [] later))) ≡ answers (ranked 2 [] later)
refused = refl
