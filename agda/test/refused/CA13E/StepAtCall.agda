{-# OPTIONS --safe --cubical-compatible #-}

-- The step makes its choice at the root of the recursive call.
-- expect: GenericDocError
-- because: the unfolding of rootᴸ at suc: the program at a successor isn't the certified step
module CA13E.StepAtCall where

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

rootᴸ : Supply → Natᴸ → Natᴸ
rootᴸ s zeroᴸ           = zeroᴸ
rootᴸ s (sucᴸ n)        = choiceᴺ (ident (left (right s))) (sucᴸ n) (rootᴸ (left (right s)) n)
rootᴸ s (choiceᴺ i l r) = choiceᴺ i (rootᴸ s l) (rootᴸ s r)
rootᴸ s failᴺ           = failᴺ

accepted : Translates {∅ ▸ nat} {nat} upToᴱ upToᴸ
accepted = recursion upToᴸ here zero⁺ upTo-step (unfolds upToᴸ)

refused : Translates {∅ ▸ nat} {nat} upToᴱ rootᴸ
refused = recursion rootᴸ here zero⁺ upTo-step (unfolds rootᴸ)
