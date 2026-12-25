{-# OPTIONS --safe --cubical-compatible #-}

-- If the longer row does not record the bit, both bits give the same row, so no function of the row gives the bit back.
-- expect: UnequalTerms
-- because: true != x of type Bool
module CA18H.CollapsedValue where

open import Kics.Base
open import CA15C.Signature using (Space)
open import CA15C.Booleans using (Atoms)
open import CA18H.Controls

Reads : (S : Space) → (Space.Cxt S) → Set
Reads S Γ = Σ (Space.Val S (Space._▹ S Γ) → Space.Elem S) λ newest → (ρ : Space.Val S Γ) (x : Space.Elem S) → newest (Space.add S Γ ρ x) ≡ x

accepted : Reads Atoms zero
accepted = snd , λ ρ x → refl

refused : Reads Collapsed.space zero
refused = (λ ω → true) , λ ρ x → refl
