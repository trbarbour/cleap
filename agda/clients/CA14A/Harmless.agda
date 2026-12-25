{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14A, what a certificate for a cut says: no subtree that still waits holds a
-- success, under the decisions that were made on the way to it. A client that only
-- receives such evidence needs this module and the search, and nothing of the proofs.
module CA14A.Harmless where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers

private variable
  A : Set

-- No derivation from these decisions, whatever the value
Barren : Decisions → Tree A → Set
Barren {A} δ t = {v : A} → Derivation δ t v → ⊥

Harmless : Layer A → Set
Harmless []             = ⊤
Harmless (item δ t ∷ F) = Barren δ t × Harmless F

-- A cut has at least one subtree waiting. So the two cases below exclude each other,
-- and the first says more: nothing at all is left, not even a failure.
Waits : Layer A → Set
Waits []      = ⊥
Waits (_ ∷ _) = ⊤

data Settled {A : Set} (s : State A) : Set where
  at-the-end    : Exhausted (finished (waiting s)) → Settled s
  failures-only : Waits (waiting s) → Harmless (waiting s) → Settled s

settled→harmless : (s : State A) → Settled s → Harmless (waiting s)
settled→harmless (state _ []) (at-the-end _)      = tt
settled→harmless s            (failures-only _ h) = h

harmless→settled : (s : State A) → Harmless (waiting s) → Settled s
harmless→settled (state _ [])      h = at-the-end tt
harmless→settled (state _ (_ ∷ _)) h = failures-only tt h
