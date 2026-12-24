{-# OPTIONS --safe --cubical-compatible #-}

-- The fourth argument can't have the supply of the second, although each of the two alone
-- would do. CA12F.Faults shows the answers that would be lost.
-- expect: UnequalTerms
-- because: s != (true ∷ left-after 1 s) of type List Bool
module CA12F.OneSupply where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Meaning.Demand using (Exp; ∅; _▸_; nat; ε; _▹_)
open import Link.Translate using (Tr; below)
open import CA12F.Spine

module _ {e : Exp ∅ nat} {f : Supply → Natᴸ} (t : (s : Supply) → Tr ∅ nat e (λ _ → f s) (below s)) (s : Supply) where
  control : Spine ∅ s (∅ ▸ nat ▸ nat ▸ nat ▸ nat) (ε ▹ e ▹ e ▹ e ▹ e) (λ _ → (((tt , f (place 0 s)) , f (place 1 s)) , f (place 2 s)) , f (place 3 s))
  control = ε⁺ ▹⁺ t (place 0 s) ▹⁺ t (place 1 s) ▹⁺ t (place 2 s) ▹⁺ t (place 3 s)

  wrong : Spine ∅ s (∅ ▸ nat ▸ nat ▸ nat ▸ nat) (ε ▹ e ▹ e ▹ e ▹ e) (λ _ → (((tt , f (place 0 s)) , f (place 1 s)) , f (place 2 s)) , f (place 1 s))
  wrong = ε⁺ ▹⁺ t (place 0 s) ▹⁺ t (place 1 s) ▹⁺ t (place 2 s) ▹⁺ t (place 1 s)
