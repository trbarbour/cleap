{-# OPTIONS --safe --cubical-compatible #-}

-- The step passes by a call of `_+_`, and gets the certificate of `weigh`, which has the same type.
-- expect: UnequalTerms
-- because: certificate +ᴱ _+ᴸ_
module CA13E.WrongCertificate where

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

certificate : (c : Exp (∅ ▸ nat ▸ nat) nat) (k : Supply → Natᴸ → Natᴸ → Natᴸ) → Set
certificate c k = Aside (∅ ▸ nat ▸ nat) nat c (λ s γ → k s (snd (fst γ)) (snd γ))

adding : certificate +ᴱ _+ᴸ_ → Σ _ λ f → Step {Γ = ∅ ▸ nat ▸ nat} here nat (call +ᴱ (ε ▹ var here ▹ var (there here))) f (R ∷ L ∷ L ∷ [])
adding c = _ , in-argument₁ c recursive (λ s → var⁺ s (there here))

accepted : _
accepted = adding +ᵗ

refused : _
refused = adding weighᵗ
