{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N, what computes: CA33I's decoder for any codec, but the value isn't written as a text again. The text must be well spelled, which one pass
-- over it says, and the value, put back as numbers, must be the numbers that were read. This second test is needed: a codec may take more than one
-- list of numbers for a value, as CA32I's does for a plan if the size in front of it is too large.
module CA38N.Decoder where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import CA22B.Text using (Symbol ; read)
open import CA32I.Codec using (Codec ; put ; get ; _then_)
open import CA38N.Spelled using (well-spelled)

same-numbers : List Nat → List Nat → Bool
same-numbers []       []       = true
same-numbers []       (_ ∷ _)  = false
same-numbers (_ ∷ _)  []       = false
same-numbers (m ∷ ms) (n ∷ ns) = (m == n) && same-numbers ms ns

module Faster {X : Set} (format : Codec X) where

  if-so : X → Bool → Maybe X
  if-so x true  = just x
  if-so x false = nothing

  -- A rest that isn't read is refused before the spelling is looked at, as in CA33I.
  only : List Symbol → List Nat → X × List Nat → Maybe X
  only text ns (x , [])    = if-so x (well-spelled text && same-numbers (put format x []) ns)
  only text ns (_ , _ ∷ _) = nothing

  from-numbers : List Symbol → List Nat → Maybe X
  from-numbers text ns = get format ns then only text ns

  decode-faster : List Symbol → Maybe X
  decode-faster text = from-numbers text (read text)
