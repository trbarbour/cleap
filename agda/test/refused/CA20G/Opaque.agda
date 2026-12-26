{-# OPTIONS --safe --cubical-compatible #-}

-- An opaque function in the place of `once` isn't seen through by proofs. So the landed
-- proofs that compute with a transition would fail. The helper is seen through.
-- expect: UnequalTerms
-- because: settle
module CA20G.Opaque where

open import Kics.Base
import CA17D.Machine as C
open import CA18F.Machine

once : {A B : Set} → (A → B) → A → B
once f x = f x

opaque
  settle : {A : Set} → C.State A → State A
  settle σ = lift σ

accepted : {A : Set} (σ : C.State A) → once lift σ ≡ lift σ
accepted σ = refl

refused : {A : Set} (σ : C.State A) → settle σ ≡ lift σ
refused σ = refl
