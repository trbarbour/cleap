{-# OPTIONS --safe --cubical-compatible #-}

-- With three kids for two bits, a row is not its restriction extended by a bit that was read: the third kid is lost.
-- expect: UnequalTerms
-- because: b != c of type Three
module CA18H.ExtraRebuilt where

open import Kics.Base
open import CA13H.Language using (Val)
open import CA15C.Signature using (Space)
open import CA18H.Controls

accepted : (ω : Val 1) → (fst ω , snd ω) ≡ ω
accepted ω = refl

-- The best reading there is: the first two kids go back to their bits, the third to one of them.
back : Three → Bool
back a = true
back b = false
back c = false

kept : (snd (Space.add Extra.space zero tt (back b))) ≡ b
kept = refl

refused : (snd (Space.add Extra.space zero tt (back c))) ≡ c
refused = refl
