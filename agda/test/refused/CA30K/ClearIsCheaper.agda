{-# OPTIONS --safe --cubical-compatible #-}

-- A part is cleared by a session that shares its entry: the charge goes from five to eight, since the other one keeps the whole entry. A session alone comes down to three.
-- expect: UnequalTerms
-- because: 8 != 3 of type Nat
module CA30K.ClearIsCheaper where

open import Kics.Base
open import CA29I.Controls using (six)
open import CA30K.Controls using (behind)
open import CA30K.Pool

charged-after : List (Command Nat) → Nat
charged-after cs = charge (Pool.sessions (behind keep-all cs (empty 2 8)))

accepted : charged-after (open-new six ∷ lookup 0 0 ∷ lookup 0 5 ∷ clear 0 (true ∷ []) ∷ []) ≡ 3
accepted = refl

refused : charged-after (open-new six ∷ lookup 0 0 ∷ lookup 0 5 ∷ fork 0 ∷ clear 1 (true ∷ []) ∷ []) ≡ 3
refused = refl
