{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N, what computes, second part: CA37N's two readers of CA34T's shared texts, with the faster decoder. What follows the decoder is as it was.
module CA38N.Quick where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA22B.Text using (Symbol)
open import CA32I.Saved using (Code ; Here)
open import CA34T.Once using (Shared ; Refusal ; format)
open import CA35T.Canonical using (Fault)
open import CA36N.OnePass using (How)
open import CA37N.Quick using (known-quickly ; of-shared-quickly)
open import CA38N.Decoder

-- Opaque for the reason given in CA34T.Once
opaque
  decode-shared : List Symbol → Maybe Shared
  decode-shared = Faster.decode-faster format header-front

  is-faster : (text : List Symbol) → decode-shared text ≡ Faster.decode-faster format header-front text
  is-faster text = refl

module _ (c : Code) (f : Nat) (δ : Decisions) {B : Set} (g : Maybe (Here c f δ) → B) where

  seen-faster : List Symbol → Refusal ⊎ List (Maybe B)
  seen-faster text = known-quickly c f δ g (decode-shared text)

  strictly-faster : How → List Symbol → Fault ⊎ List (Maybe B)
  strictly-faster how text = of-shared-quickly c f δ g how (decode-shared text)
