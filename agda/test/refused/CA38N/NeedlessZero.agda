{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N: a number is spelled with a needless 0 in front, and the list is said to be read all the same.
-- expect: UnequalTerms
-- because: nothing != just (5 ∷ [])
module CA38N.NeedlessZero where

open import Kics.Base
open import CA22B.Text using (Symbol)
open import CA38N.Controls using (module Numbers)
open Symbol

accepted : Numbers.decode-faster (d1 ∷ end ∷ d5 ∷ end ∷ []) ≡ just (5 ∷ [])
accepted = refl

refused : Numbers.decode-faster (d1 ∷ end ∷ d0 ∷ d5 ∷ end ∷ []) ≡ just (5 ∷ [])
refused = refl
