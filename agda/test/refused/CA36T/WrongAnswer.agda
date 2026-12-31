{-# OPTIONS --safe --cubical-compatible #-}

-- A text from before, whose rows stand on the screen with z first. The program takes such texts as
-- written with the sum first. The two don't fit, and `moved` asks for a proof that they do.
-- `CA36T.Controls.from-before` is the neighbour that is accepted.
-- expect: UnequalTerms
-- because: sum-first != CA36I.Layouts.Order.z-first
module CA36T.WrongAnswer where

open import Kics.Base
open import CA36I.Envelope
open import CA36T.Controls using (mover; other)

fits : Policy.if-untagged mover ≡ taken-as other
fits = refl
