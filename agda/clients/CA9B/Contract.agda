{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. The interface of a store, and the three laws that say what a client
-- may rely on. Each law speaks of lookup alone, never of the state.
module CA9B.Contract where

open import Kics.Base

record Store (K V : Set) : Set₁ where
  field
    State  : Set
    empty  : State
    lookup : State → K → Maybe V
    update : K → V → State → State

record Lawful {K V : Set} (S : Store K V) : Set where
  open Store S
  field
    empties : (k : K) → lookup empty k ≡ nothing
    same    : (k : K) (v : V) (s : State) → lookup (update k v s) k ≡ just v
    others  : (k : K) (v : V) (s : State) (j : K) → (k ≡ j → ⊥) → lookup (update k v s) j ≡ lookup s j
