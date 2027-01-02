{-# OPTIONS --safe --cubical-compatible #-}

module CA39A.Thirty where

open import Kics.Base
open import CA35B.Language
open import CA39A.Controls using (cost)

at-thirty : cost (holds (y-equals 1)) 30 ≡ 464
at-thirty = refl
