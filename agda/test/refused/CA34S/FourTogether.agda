{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34S: any two of these four blocks share something. The number is 15, but after all solves the certificate claims nothing.
-- expect: UnequalTerms
-- because: nothing != just 15
module CA34S.FourTogether where

open import Kics.Base
open import CA32D.Controls using (four-bits)
open import CA33R.Controls using (at-once)
open import CA34H.Controls using (one-apart)
open import CA34S.Controls

accepted : claimed (snd (now one-apart (at-once 11))) ≡ just 16
accepted = refl

refused : claimed (snd (now four-bits (at-once 11))) ≡ just 15
refused = refl
