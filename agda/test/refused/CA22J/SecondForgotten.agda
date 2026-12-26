{-# OPTIONS --safe --cubical-compatible #-}

-- The third search doesn't learn what the second number decided.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA22J.SecondForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (Agree)
open import CA20L.Product using (Separate ; pair)
open import CA22J.Continue
open import CA22J.Threaded
open import CA22J.Sums
open import CA22J.Controls

accepted : threading what-is-left no-second (searching one-more) 4 [] one-of-two one-of-three ≡ whole one-more 4
accepted = refl

refused : threading what-is-left no-second (searching rereads) 3 [] one-of-two one-of-three ≡ whole rereads 3
refused = refl
