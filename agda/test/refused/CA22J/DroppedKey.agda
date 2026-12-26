{-# OPTIONS --safe --cubical-compatible #-}

-- The key `a` is dropped, and the continuation reads it.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA22J.DroppedKey where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (Agree)
open import CA20L.Product using (Separate ; pair)
open import CA22J.Continue
open import CA22J.Threaded
open import CA22J.Sums
open import CA22J.Controls

accepted : continued (narrowed (a ∷ b ∷ []) (searching rereads)) 3 [] one-of-two one-of-three ≡ whole rereads 3
accepted = refl

refused : continued (narrowed (b ∷ []) (searching rereads)) 3 [] one-of-two one-of-three ≡ whole rereads 3
refused = refl
