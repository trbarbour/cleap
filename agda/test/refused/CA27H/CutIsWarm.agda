{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27H: after a status that says `cut` a block can still be without a price.
-- expect: UnequalTerms
-- because: 1 != 0
module CA27H.CutIsWarm where

open import Kics.Base
open import CA13D.General using (size)
open import CA19B.Controls using (a; b; sevens)
open import CA24I.Session using (the-status)
open import CA25G.Marked

after : Nat → Nat
after f = size (open-marks (snd (snd (answer′ {Nat} f [] the-status (open-marked (sevens a b))))))

accepted : after 2 ≡ 0
accepted = refl

wrong : after 0 ≡ 0
wrong = refl
