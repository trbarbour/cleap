{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33H: the tree drops the half that the number goes to and has the blocks of the other one there.
-- The row that exists isn't found then.
-- expect: UnequalTerms
-- because: its-reply true ≡ cut-asked 3 xyz
module CA33H.OtherHalf where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA27P.Controls using (uneven)
open import CA31H.Controls using (cut-asked)
open import CA33H.Controls using (its-reply)

accepted : its-reply false ≡ cut-asked 3 xyz [] 3 uneven ((1 , []) ∷ [])
accepted = refl

refused : its-reply true ≡ cut-asked 3 xyz [] 3 uneven ((1 , []) ∷ [])
refused = refl
