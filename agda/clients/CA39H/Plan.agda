{-# OPTIONS --safe --cubical-compatible #-}

module CA39H.Plan where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA37G.Walk

-- A schedule has a final look even when no credit is granted.
data Plan : Set where
  last : Nat → Plan
  more : Nat → Plan → Plan

credit : Plan → Nat
credit (last g) = g
credit (more g p) = g + credit p

grants : Plan → List Nat
grants (last g) = g ∷ []
grants (more g p) = g ∷ grants p

data Pattern : Set where
  fixed double : Pattern

next-size : Pattern → Nat → Nat
next-size fixed n = n
next-size double n = n + n

-- The first size is positive. Stop at the requested total.
build : Pattern → (fuel size total : Nat) → Plan
build way zero k t = last t
build way (suc f) k t with t ≤ᵇ k
... | true = last t
... | false = more k (build way f (next-size way k) (t - k))

schedule : Pattern → (extra total : Nat) → Plan
schedule w a t = build w t (suc a) t

module Watch {X : Set} (meet : X → X → Maybe (X × Nat)) where
  open Walk meet

  -- Same turn boundaries as grants, omitting every turn after closure.
  observe : Plan → State → State × Nat
  observe p s with high s ≤ᵇ low s
  ... | true = s , 0
  ... | false with p
  ...   | last g = go g (work s) (low s) (high s) (paid s) (empty s) , 1
  ...   | more g q with observe q (go g (work s) (low s) (high s) (paid s) (empty s))
  ...     | t , k = t , suc k
