{-# OPTIONS --safe --cubical-compatible #-}

-- An identity is given again while a session has it: four places are held, and three are charged. With the next identity all four are.
-- expect: UnequalTerms
-- because: 3 != 4 of type Nat
module CA30K.IdentityAgain where

open import Kics.Base
open import CA29I.Controls using (two)
open import CA30K.Controls using (behind ; with-six)
open import CA30K.Pool

charged-with : (fresh-id : Nat) → Nat
charged-with i = charge (Pool.sessions (behind keep-all (open-new two ∷ lookup 1 1 ∷ []) (pool 2 4 1 i (Pool.sessions with-six))))

accepted : charged-with 1 ≡ 4
accepted = refl

refused : charged-with 0 ≡ 4
refused = refl
