{-# OPTIONS --safe --cubical-compatible #-}

-- A page of one row with two looks. With three, which is grant + 2, it passes.
-- expect: UnequalTerms
-- because: 0 != 3 of type Nat
module CA36O.GrantAndOne where

open import Kics.Base
open import CA33O.Controls using (always-honest)
open import CA36O.Controls
open import CA36O.Stepped

pages-of : Begun → Nat
pages-of (begun x) = pages x
pages-of _         = 0

with-three : pages-of (from counting always-honest 9 9 9 3 99) ≡ 3
with-three = refl

with-two : pages-of (from counting always-honest 9 9 9 2 99) ≡ 3
with-two = refl
