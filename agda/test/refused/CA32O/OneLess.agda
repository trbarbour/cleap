{-# OPTIONS --safe --cubical-compatible #-}

-- Grants for two rows, offered as enough for three.
-- expect: UnequalTerms
-- because: [] != three ∷ [] of type List Row
module CA32O.OneLess where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA31O.Sequence
open import CA31O.Controls using (one ; two ; three ; at ; honest)
open import CA32O.Schedule
open import CA32O.Controls

finished : List Nat → Set
finished ns = given (along honest ns (at 5 0 0 0 true cut)) ≡ one ∷ two ∷ three ∷ []

accepted : finished (1 ∷ 2 ∷ [])
accepted = refl

refused′ : finished (1 ∷ 1 ∷ [])
refused′ = refl
