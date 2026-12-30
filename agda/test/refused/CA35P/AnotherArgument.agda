{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35P: a draw is left out of the keys, and not the amount.
-- expect: UnequalTerms
-- because: of type List ID
module CA35P.AnotherArgument where

open import Kics.Base
open import Kics.Runtime using (ID)
open import Kics.Types
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx ; ∅ ; _▸_ ; nat ; here ; there)
open import Search.Programs using (numᴸ)
open import CA19F.Program using (keysᴱ)
open import CA35P.Skip using (keys-but)

-- 3 is due, and the draw is 0 or 1.
Γ : Ctx
Γ = ∅ ▸ nat ▸ nat

γ : Envᴸ Γ
γ = (tt , numᴸ 3) , choiceᴺ (true ∷ []) (numᴸ 0) (numᴸ 1)

neighbour : keys-but (there here) γ ≡ keysᴱ Γ γ
neighbour = refl

claim : keys-but here γ ≡ keysᴱ Γ γ
claim = refl
