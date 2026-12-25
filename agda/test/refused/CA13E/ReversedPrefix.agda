{-# OPTIONS --safe --cubical-compatible #-}

-- The same turns the other way round. The step would be fresh for a call there too, but
-- the program calls itself at `left (right s)`.
-- expect: GenericDocError
-- because: the unfolding of upToᴸ at suc: the program at a successor isn't the certified step
module CA13E.ReversedPrefix where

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

Step-of-upTo : (Supply → Supply) → Set
Step-of-upTo next = Unfolds (matching (∅ ▸ nat) upToᴸ here) next (λ _ _ → zeroᴸ)
  (λ s γ → choiceOf nat (ident s) (sucᴸ (valueᴸ (there here) γ)) (valueᴸ here γ))

accepted : Step-of-upTo (path (R ∷ L ∷ []) ++_)
accepted = unfolds upToᴸ

refused : Step-of-upTo (path (L ∷ R ∷ []) ++_)
refused = unfolds upToᴸ
