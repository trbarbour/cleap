{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N, what computes: CA33I's decoder for any codec, but the value isn't written again as a text. The text must be well spelled, which one pass over
-- it says. And the numbers that were read must be the value's own. This second test is needed, since a codec may read one value from several lists of
-- numbers, as CA32I's does for a plan if the size in front of it is too large. But most codecs don't (`CA38N.Exact`), and so the test may be a short one.
module CA38N.Decoder where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import CA22B.Text using (Symbol ; read)
open import CA32I.Codec using (Codec ; put ; get ; _then_)
open import CA33I.Together using (head ; headers)
open import CA34T.Once using (Shared)
open import CA38N.Spelled using (well-spelled)

-- Are these numbers the first ones there?
begins : List Nat → List Nat → Bool
begins []       _        = true
begins (_ ∷ _)  []       = false
begins (m ∷ ms) (n ∷ ns) = (m == n) && begins ms ns

-- This test is right for any codec: all numbers of the value are made again.
whole-front : {X : Set} → Codec X → X → List Nat → Bool
whole-front c x ns = begins (put c x []) ns

-- And this one for CA34T's shared texts: only the header is made again, where the plan is. Places and references aren't.
header-front : Shared → List Nat → Bool
header-front (b , _) = whole-front headers (head b)

module Faster {X : Set} (format : Codec X) (check : X → List Nat → Bool) where

  if-so : X → Bool → Maybe X
  if-so x true  = just x
  if-so x false = nothing

  -- A rest that isn't read is refused before the spelling is looked at, as in CA33I.
  only : List Symbol → List Nat → X × List Nat → Maybe X
  only text ns (x , [])    = if-so x (well-spelled text && check x ns)
  only text ns (_ , _ ∷ _) = nothing

  from-numbers : List Symbol → List Nat → Maybe X
  from-numbers text ns = get format ns then only text ns

  decode-faster : List Symbol → Maybe X
  decode-faster text = from-numbers text (read text)
