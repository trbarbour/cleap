{-# OPTIONS --safe --cubical-compatible #-}

-- A policy that gives 0 after one row, offered as one that comes to the last.
-- expect: UnequalTerms
-- because: (two ∷ three ∷ []) for 2 then no-more-rows (at 5 0 3 3 false cut) 7
module CA33O.ZeroGrant where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA31O.Controls using (one ; two ; three ; at ; honest)
open import CA32O.Controls using (liar)
open import CA33O.Adaptive
open import CA33O.Controls

all-rows : Policy → Set
all-rows policy = from policy always-honest 5 0 9 ≡ begun ((one ∷ []) for 1 then ((two ∷ three ∷ []) for 2 then no-more-rows (at 5 0 3 3 false cut) 7))

accepted : all-rows doubling
accepted = refl

refused′ : all-rows one-will-do
refused′ = refl
