{-# OPTIONS --safe --cubical-compatible #-}

-- A lookup that takes a key inside a label for the key of its node finds a decision that
-- nobody made.
-- expect: UnequalTerms
-- because: just true != nothing
module CA11C.InsideLabel where

open import Kics.Base
open import CA10D.Controls using (short; long)
open import CA11C.Compressed
open import CA11C.Controls

absent : at (put long true leaf) short ≡ nothing
absent = refl

careless-beyond : careless (put short true leaf) long ≡ nothing
careless-beyond = refl

invented : careless (put long true leaf) short ≡ nothing
invented = refl
