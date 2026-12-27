{-# OPTIONS --safe --cubical-compatible #-}

-- Three sessions with the same three places are charged for nine, and not for three. One session is charged for three.
-- expect: UnequalTerms
-- because: 9 != 3 of type Nat
module CA29I.SharedOnce where

open import Kics.Base
open import CA29I.Controls using (six ; behind)
open import CA29I.Pool

charged-after : List (Command Nat) → Nat
charged-after cs = charge (Pool.sessions (behind cs (empty 9 9)))

accepted : charged-after (open-new six ∷ lookup 0 0 ∷ []) ≡ 3
accepted = refl

refused : charged-after (open-new six ∷ lookup 0 0 ∷ fork 0 ∷ fork 0 ∷ []) ≡ 3
refused = refl
