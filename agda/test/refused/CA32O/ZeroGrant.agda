{-# OPTIONS --safe --cubical-compatible #-}

-- A list with a 0 in it, offered as one that comes to the last row. With the 0 taken out it does.
-- expect: UnequalTerms
-- because: != (two ∷ three ∷ []) then no-more-rows (at 5 0 3 3 false cut) []
module CA32O.ZeroGrant where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA31O.Sequence
open import CA31O.Controls using (one ; two ; three ; at ; honest)
open import CA32O.Schedule
open import CA32O.Controls

all-rows : List Nat → Set
all-rows ns = from honest 5 0 ns ≡ begun ((one ∷ []) then ((two ∷ three ∷ []) then no-more-rows (at 5 0 3 3 false cut) []))

accepted : all-rows (1 ∷ 2 ∷ [])
accepted = refl

refused′ : all-rows (1 ∷ 0 ∷ 2 ∷ [])
refused′ = refl
