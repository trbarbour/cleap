{-# OPTIONS --safe --cubical-compatible #-}

module CA39M.Ten where

open import Kics.Base
open import CA37M.Places
open import CA39M.Window

ten : window 9 3 (first-moves 2 false) ≡ true
ten = refl
