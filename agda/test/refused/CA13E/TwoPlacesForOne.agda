{-# OPTIONS --safe --cubical-compatible #-}

-- The source binds one result and uses it twice. The program calls itself at two places, which draws twice.
-- expect: GenericDocError
-- because: the unfolding of apartᴸ at suc: the program at a successor isn't the certified step
module CA13E.TwoPlacesForOne where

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

onceᴸ apartᴸ : Supply → Natᴸ → Natᴸ
onceᴸ s zeroᴸ           = coinᴸ (left s)
onceᴸ s (sucᴸ n)        = (left (right s) +ᴸ onceᴸ (left (left s)) n) (onceᴸ (left (left s)) n)
onceᴸ s (choiceᴺ i l r) = choiceᴺ i (onceᴸ s l) (onceᴸ s r)
onceᴸ s failᴺ           = failᴺ
apartᴸ s zeroᴸ           = coinᴸ (left s)
apartᴸ s (sucᴸ n)        = (left (right s) +ᴸ apartᴸ (left (left s)) n) (apartᴸ (left (right (right s))) n)
apartᴸ s (choiceᴺ i l r) = choiceᴺ i (apartᴸ s l) (apartᴸ s r)
apartᴸ s failᴺ           = failᴺ

a-coin : ∀ {Γ} → Aside Γ nat (call coinᴱ ε) (λ s _ → coinᴸ (left s))
a-coin s = call⁺ s (no-args⁺ (right s)) (coinᵗ (left s))

accepted : Translates {∅ ▸ nat} {nat} sharedᴱ onceᴸ
accepted = recursion onceᴸ here a-coin shared-step (unfolds onceᴸ)

refused : Translates {∅ ▸ nat} {nat} sharedᴱ apartᴸ
refused = recursion apartᴸ here a-coin shared-step (unfolds apartᴸ)
