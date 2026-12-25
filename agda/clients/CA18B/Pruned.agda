{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18B: step CA15E's theorems for a generated guard with the hints that were read
-- off it. They hold for every sum, target, environment of lifted numbers and pair behind
-- the guard, at every fuel `m` and for every budget `k` of the solver.
module CA18B.Pruned where

open import Kics.Base
open import Kics.Bag using (trans; cong; subst; _≅_)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat)
open import CA15E.Assignments using (Barren)
open import CA15E.Prune
open import CA15E.Sound
open import CA15E.Settled
open import CA18B.Syntax
open import CA18B.Hints
open import CA18B.Justified

module Pruning {Γ : Ctx} (g : Sum Γ) (s : Supply) (t : Nat) (γ : Envᴸ Γ) (p : Pairᴸ) (ks : List ID) (k m : Nat) where

  private
    n = size ks
    h = hinted g t γ p ks
    J = justified g t γ p ks
    E = erased g s t γ p ks

  pruned : Report n (Nat × Nat)
  pruned = begin n (key ks) k m h

  -- The same answers, in order and with repetitions. Nothing is asked of the keys.
  answers-kept : found pruned ≡ answers (search m [] (guarded g s t γ p))
  answers-kept = trans (same-answers n (key ks) k m h J) (cong (λ T → answers (search m [] T)) E)

  -- No skipped subtree has a success, at any fuel.
  nothing-lost : Each (λ u → Barren (decisions u) (erase (subtree u))) (skipped pruned)
  nothing-lost = skipped-barren n (key ks) k m h J

  -- If the walked part wasn't cut, the answers are all there are.
  all-found : Exhausted (walked pruned) → {v : Nat × Nat} → v ∈ found pruned ≅ Derivation [] (guarded g s t γ p) v
  all-found x {v} = subst (λ T → v ∈ found pruned ≅ Derivation [] T v) E (all-there n (key ks) k m h J x)

  -- Settled, the whole outcome. Here the list must have every key.
  outcome-kept : ((x : Var Γ nat) → Coveredᴺ ks (valueᴸ x γ)) → Coveredᵀ ks (observePair p)
               → finish n (key ks) k pruned ≡ search m [] (guarded g s t γ p)
  outcome-kept inside after = trans
    (same-outcome n (key ks) k m h J (items-closed ks γ inside (observePair p) after (just t) (items g)))
    (cong (search m []) E)
