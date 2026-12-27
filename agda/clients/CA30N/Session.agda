{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30N, keys that are carried from one call to the next. They belong to one second tree,
-- one fuel and the same decisions of the caller, and the type says to which. So the keys of a
-- changed tree don't fit, whatever name it has. Whoever goes by names has a function from
-- names to trees. If the two names are the same, so are the trees, and the keys are used again.
-- If not, nothing is carried and the call finds its own keys, for its own work. The theorems
-- are in `SessionRight`.
module CA30N.Session where

open import Kics.Base
open import Kics.Bag using (cong ; subst)
open import Kics.Runtime
open import CA13A.Stream using (Stream)
open import CA22K.Condition using (trimmed)
open import CA23R.Serve using (Going)
open import CA27M.Live using (waiting)
open import CA28M.Work using (Paid ; Bought ; survey ; survey-bought ; visits ; collected)
open import CA29M.Scoped using (Event)
open import CA30N.Both

private variable
  A B C : Set

record Known-keys (n : Nat) (δ : Decisions) (u : Tree B) : Set where
  constructor known-keys
  field
    part      : Tree B
    its-keys  : List ID
    same-part : part ≡ trimmed n δ u
    all-keys  : its-keys ≡ collected (trimmed n δ u) []

-- Finding them costs a visit for each node that the fuel can reach, or all of the work.
find-keys : (work n : Nat) (δ : Decisions) (u : Tree B) → Paid (Known-keys n δ u)
find-keys work n δ u = by (survey work n δ u []) (survey-bought work n δ u [])
  where
  v = trimmed n δ u
  -- The proofs are read off here. The program never looks at them.
  bought-part : {p : Tree _} {ks : List ID} {l c : Nat} → Bought (just ((p , ks) , l)) work (v , collected v []) c → (p ≡ v) × (ks ≡ collected v [])
  bought-part (inl (_ , e , _)) = cong (λ r → fst (contents r)) e , cong (λ r → snd (contents r)) e
    where
    contents : Paid (Tree _ × List ID) → Tree _ × List ID
    contents (just (x , _)) = x
    contents nothing        = v , []
  bought-part (inr (() , _))
  by : (r : Paid (Tree _ × List ID)) → Bought r work (v , collected v []) (visits n δ u) → Paid (Known-keys n δ u)
  by (just ((p , ks) , l)) b = just (known-keys p ks (fst (bought-part b)) (snd (bought-part b)) , l)
  by nothing               b = nothing

module _ (allowance budget n : Nat) (δ : Decisions) (u : Tree B) where

  starting : Maybe (Known-keys n δ u) → State B []
  starting (just k) = ready (Known-keys.part k) (Known-keys.its-keys k) tt budget allowance waiting
  starting nothing  = before (untouched budget)

  module _ {A C : Set} (go : Going A B C) where

    carried-on : Maybe (Known-keys n δ u) → Tree A → Stream (Event C)
    carried-on k t = Limited.Run.run-from go allowance n δ u (starting k) t

------------------------------------------------------------------------
-- Trees with names

Decided : Set → Set
Decided P = P ⊎ (P → ⊥)

module Named {L : Set} (same? : (l l′ : L) → Decided (l ≡ l′)) (tree-of : L → Tree B) (n : Nat) (δ : Decisions) where

  record Remembered : Set where
    constructor remembered
    field
      name : L
      keys : Known-keys n δ (tree-of name)

  -- What may be used for the tree that has this name now
  for-name : (l : L) → Remembered → Maybe (Known-keys n δ (tree-of l))
  for-name l (remembered l′ k) = by (same? l′ l)
    where
    by : Decided (l′ ≡ l) → Maybe (Known-keys n δ (tree-of l))
    by (inl e) = just (subst (λ l → Known-keys n δ (tree-of l)) e k)
    by (inr _) = nothing
