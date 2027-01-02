{-# OPTIONS --safe --cubical-compatible #-}

module CA39N.Controls where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import CA22B.Text using (Symbol)
open Symbol
open import CA39N.Read

empty : parse (' ' ∷ ' ' ∷ []) ≡ just ([] , [] , [])
empty = refl

missing : parse (' ' ∷ []) ≡ nothing
missing = refl

extra : parse (' ' ∷ ' ' ∷ ' ' ∷ []) ≡ nothing
extra = refl

bad : parse (' ' ∷ ' ' ∷ 'x' ∷ []) ≡ nothing
bad = refl

leading : parse (' ' ∷ ' ' ∷ '0' ∷ '3' ∷ '.' ∷ []) ≡ just ([] , [] , d0 ∷ d3 ∷ end ∷ [])
leading = refl
