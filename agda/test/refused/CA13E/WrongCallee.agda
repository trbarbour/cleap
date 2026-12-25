{-# OPTIONS --safe --cubical-compatible #-}

-- In the place of the recursive call stands a call of another function of the same type.
-- expect: GenericDocError
-- because: the unfolding of strayᴸ at suc: the program at a successor isn't the certified step
module CA13E.WrongCallee where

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

strayᴸ : Supply → Natᴸ → Natᴸ
strayᴸ s zeroᴸ           = zeroᴸ
strayᴸ s (sucᴸ n)        = choiceᴺ (ident s) (sucᴸ n) (twiceᴸ (left (right s)) n)
strayᴸ s (choiceᴺ i l r) = choiceᴺ i (strayᴸ s l) (strayᴸ s r)
strayᴸ s failᴺ           = failᴺ

accepted : Translates {∅ ▸ nat} {nat} upToᴱ upToᴸ
accepted = recursion upToᴸ here zero⁺ upTo-step (unfolds upToᴸ)

refused : Translates {∅ ▸ nat} {nat} upToᴱ strayᴸ
refused = recursion strayᴸ here zero⁺ upTo-step (unfolds strayᴸ)
