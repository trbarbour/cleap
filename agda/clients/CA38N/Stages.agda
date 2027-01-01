{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N, EXECUTABLE SUPPORT: CA34T's reader, stopped after each of its stages. Each stage forces all that it made, by one pass over it that adds
-- numbers up, and it does all that the stages before do. So what a stage costs is its time less that of the one before. What the added pass itself
-- costs is seen from the same stage with that pass made twice over the same value.
module CA38N.Stages where

open import Kics.Base
open import Kics.Runtime using (Decisions ; ID)
open import CA14C.Program using (Keys ; Row ; Term ; bit ; var ; Atom ; _≐_ ; _≠_ ; Var)
open import CA22B.Text using (Symbol ; read ; same)
open import CA32I.Codec using (get ; put ; _then_)
open import CA32I.Saved using (Code ; block ; split ; same-plan)
import CA33I.Together as Several
open Several using (Bundle ; bundle ; Header ; header ; Spot ; spot)
open import CA33I.Whole
open import CA34N.Restore using (same-run)
open import CA34T.Once using (Shared ; Reference ; format ; decode)

open import CA38N.Decoder using (same-numbers)
open import CA38N.Quick using (decode-shared)
open import CA38N.Spelled using (well-spelled)

open Whole format using (encode ; if-written)

------------------------------------------------------------------------
-- 1. Passes over a whole value

private variable
  A : Set

over : (A → Nat) → List A → Nat
over f []       = 0
over f (x ∷ xs) = f x + over f xs

symbols : List Symbol → Nat
symbols = over by
  where
  by : Symbol → Nat
  by Symbol.end = 1
  by _          = 2

total : List Nat → Nat
total = over λ n → n

a-bit : Bool → Nat
a-bit false = 1
a-bit true  = 2

name : ID → Nat
name = over a-bit

decisions : Decisions → Nat
decisions = over λ (i , b) → name i + a-bit b

a-place : {n : Nat} → Var n → Nat
a-place {suc n} (inl _) = 1
a-place {suc n} (inr x) = suc (a-place x)

term : {n : Nat} → Term n → Nat
term (bit b) = a-bit b
term (var x) = a-place x

atom : {n : Nat} → Atom n → Nat
atom (s ≐ t) = term s + term t
atom (s ≠ t) = suc (term s + term t)

keys : (n : Nat) → Row ID n → Nat
keys zero    _        = 0
keys (suc n) (i , ks) = name i + keys n ks

code : Code → Nat
code (block n ks gs ts) = keys n ks + (over atom gs + over term ts)
code (split i c d)      = name i + (code c + code d)

reference : Reference → Nat
reference nothing  = 1
reference (just i) = i

weight : Shared → Nat
weight (bundle (header v c f δ) zs , is) = v + (code c + (f + (decisions δ + (over (λ (spot π bs) → decisions π + name bs) zs + over reference is))))

------------------------------------------------------------------------
-- 2. The stages

module _ (c : Code) (f : Nat) (δ : Decisions) where

  -- Made once, and passed over as often as it is said
  passes : Nat → (A → Nat) → A → Nat
  passes zero    p x = 0
  passes (suc k) p x = p x + passes k p x

  -- How many passes are made over what the last stage made
  module _ (k : Nat) (text : List Symbol) where

    the-text : Nat
    the-text = passes k symbols text

    the-numbers : Nat
    the-numbers = symbols text + passes k total (read text)

    the-value : Nat
    the-value = symbols text + from (read text)
      where
      of : Maybe (Shared × List Nat) → Nat
      of nothing        = 0
      of (just (x , _)) = passes k weight x
      from : List Nat → Nat
      from ns = total ns + of (get format ns)

    written-again : Nat
    written-again = symbols text + from (read text)
      where
      of : Maybe (Shared × List Nat) → Nat
      of nothing        = 0
      of (just (x , _)) = weight x + passes k symbols (encode x)
      from : List Nat → Nat
      from ns = total ns + of (get format ns)

    all-compared : Nat
    all-compared = symbols text + from (read text)
      where
      one : Maybe Shared → Nat
      one nothing  = 0
      one (just _) = 1
      on : Shared → List Symbol → Nat
      on x t = weight x + (symbols t + one (if-written x (same t text)))
      of : Maybe (Shared × List Nat) → Nat
      of nothing        = 0
      of (just (x , _)) = on x (encode x)
      from : List Nat → Nat
      from ns = total ns + of (get format ns)

    -- The faster decoder's own stages: the spelling, then the value as numbers again, and then these compared
    spelling-seen : Nat
    spelling-seen = symbols text + from (read text)
      where
      one : Bool → Nat
      one true  = 1
      one false = 0
      of : Maybe (Shared × List Nat) → Nat
      of nothing        = 0
      of (just (x , _)) = passes k weight x + one (well-spelled text)
      from : List Nat → Nat
      from ns = total ns + of (get format ns)

    put-again : Nat
    put-again = symbols text + from (read text)
      where
      one : Bool → Nat
      one true  = 1
      one false = 0
      of : Maybe (Shared × List Nat) → Nat
      of nothing        = 0
      of (just (x , _)) = (weight x + one (well-spelled text)) + passes k total (put format x [])
      from : List Nat → Nat
      from ns = total ns + of (get format ns)

    numbers-compared : Nat
    numbers-compared = symbols text + from (read text)
      where
      one : Bool → Nat
      one true  = 1
      one false = 0
      on : Shared → List Nat → List Nat → Nat
      on x ms ns = (weight x + one (well-spelled text)) + (total ms + one (same-numbers ms ns))
      of : List Nat → Maybe (Shared × List Nat) → Nat
      of ns nothing        = 0
      of ns (just (x , _)) = on x (put format x []) ns
      from : List Nat → Nat
      from ns = total ns + of ns (get format ns)

    faster-alone : Nat
    faster-alone = by (decode-shared text)
      where
      by : Maybe Shared → Nat
      by nothing  = 0
      by (just x) = passes k weight x

    -- The decoder as it is, and no pass but this one
    decoded-alone : Nat
    decoded-alone = by (decode text)
      where
      by : Maybe Shared → Nat
      by nothing  = 0
      by (just x) = passes k weight x

    -- And then the header, against the request
    and-the-header : Nat
    and-the-header = by (decode text)
      where
      if-fit : Bool → Nat
      if-fit false = 0
      if-fit true  = 1
      by : Maybe Shared → Nat
      by nothing                                       = 0
      by (just x@(bundle (header _ d h ε) _ , _)) = passes k weight x + if-fit (same-plan c d && same-run f δ h ε)
