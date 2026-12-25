{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16A: a GENERATED program whose recursive call stands on the left of its choice. `upTo` has it on the right.
-- So its first answer lies below all choices, and when the search is there, every right side is still waiting.
module CA16A.Programs where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Link.Certify
open import Link.Read using (observe)
open import Meaning.Demand using (nat)
open import Search.Programs using (numᴸ)

climb : Nat → Nat
climb zero    = 0
climb (suc n) = climb n ⁇ suc n

unquoteDecl climbᴸ climbᴱ R-climb = certify links (quote climb) climbᴸ climbᴱ R-climb

-- A call has its callee at the left, as the generator does it (Link.Places).
climbing : Nat → Tree Nat
climbing n = observe nat (climbᴸ (left []) (numᴸ n))

-- Each choice's name is the beginning of the next one's: the way to a call is the same at each level.
_ : climbing 3 ≡ choice (false ∷ [])
                   (choice (false ∷ false ∷ false ∷ [])
                     (choice (false ∷ false ∷ false ∷ false ∷ false ∷ []) (ret 0) (ret 1))
                     (ret 2))
                   (ret 3)
_ = refl
