{-# OPTIONS --safe --cubical-compatible #-}

module CA39O.Controls where

open import Kics.Base
open import CA38O.Check
open import CA39O.Stream

-- A single blank ends the task and starts a missing numeral.
bad : finish 0 (feed 0 (start 1) (32 ∷ [])) ≡ malformed
bad = refl

first : close 0 0 (feed 0 (start 0) (32 ∷ [])) ≡ (too-long , start 0)
first = refl

second : finish 0 (feed 0 (snd (close 0 0 draining)) []) ≡ fine
second = refl

zeros-ok : finish 1 (feed 1 (feed 1 (start 5) (101 ∷ 32 ∷ 48 ∷ [])) (48 ∷ 57 ∷ [])) ≡ fine
zeros-ok = refl

over : finish 1 (feed 1 (start 4) (101 ∷ 32 ∷ 57 ∷ 48 ∷ [])) ≡ too-many-digits
over = refl

late : finish 1 (feed 1 (start 5) (101 ∷ 32 ∷ 57 ∷ 48 ∷ 120 ∷ [])) ≡ malformed
late = refl
