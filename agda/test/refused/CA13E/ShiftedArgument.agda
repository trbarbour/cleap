{-# OPTIONS --safe --cubical-compatible #-}

-- The recursive call gets another argument in the place of the one that has to stay.
-- expect: GenericDocError
-- because: the unfolding of growingᴸ at suc: the program at a successor isn't the certified step
module CA13E.ShiftedArgument where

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

growingᴸ : Supply → Natᴸ → Natᴸ → Natᴸ
growingᴸ s a zeroᴸ           = a
growingᴸ s a (sucᴸ n)        = choiceᴺ (ident s) (sucᴸ (growingᴸ (left (left (left s))) (sucᴸ a) n)) ((left (right s) +ᴸ a) (coinᴸ (left (left (right (right (right s)))))))
growingᴸ s a (choiceᴺ i l r) = choiceᴺ i (growingᴸ s a l) (growingᴸ s a r)
growingᴸ s a failᴺ           = failᴺ

step : Step {Γ = ∅ ▸ nat ▸ nat ▸ nat ▸ nat} here nat _ _ (L ∷ L ∷ L ∷ [])
step = chosen-left (in-suc recursive) λ s → call⁺ s (two-args⁺ (right s) (var⁺ (left (right s)) (there (there (there here))))
  (call⁺ (left (right (right s))) (no-args⁺ (right (left (right (right s))))) (coinᵗ (left (left (right (right s))))))) (+ᵗ (left s))

accepted : Translates {∅ ▸ nat ▸ nat} {nat} spreadᴱ spreadᴸ
accepted = recursion spreadᴸ here (λ s → var⁺ s (there here)) step (unfolds spreadᴸ)

refused : Translates {∅ ▸ nat ▸ nat} {nat} spreadᴱ growingᴸ
refused = recursion growingᴸ here (λ s → var⁺ s (there here)) step (unfolds growingᴸ)
