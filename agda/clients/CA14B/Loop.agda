{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14B, the loop. It owns the state of CA11F's machine: it takes the answers
-- out, asks the policy, and goes on from the state that it has. It ends because each
-- round does at least one transition. That argument is an accessibility proof about
-- CA11F's `work`. The number isn't compared with anything while the loop runs.
module CA14B.Loop where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA11F.Machine
open import CA11F.Work using (cost; costC; total; work; work-left)
open import CA14B.Policy
open import Agda.Builtin.Nat using (_-_)

------------------------------------------------------------------------
-- Accessibility of numbers

data Acc (n : Nat) : Set where
  acc : ((m : Nat) → suc m ≤ n → Acc m) → Acc n

private
  below : (n m : Nat) → suc m ≤ n → Acc m
  below (suc n) m p = acc λ k q → below n k (≤-trans (suc k) m n q p)

accessible : (n : Nat) → Acc n
accessible n = acc (below n)

------------------------------------------------------------------------
-- A round makes the work smaller

-- Any pending item costs a transition.
costs  : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) (w : Nat) → 1 ≤ cost n δ t + w
costsC : {A : Set} (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (w : Nat) → 1 ≤ costC d n δ i l r + w
costs n δ (ret _)        w = tt
costs n δ (choice i l r) w = costsC (decided i δ) n δ i l r w
costs n δ fail           w = tt
costsC (just false) n       δ i l r w = tt
costsC (just true)  n       δ i l r w = tt
costsC nothing      zero    δ i l r w = tt
costsC nothing      (suc n) δ i l r w = tt

private
  minus≤ : (w q : Nat) → w - q ≤ w
  minus≤ zero    zero    = tt
  minus≤ zero    (suc q) = tt
  minus≤ (suc w) zero    = ≤-refl w
  minus≤ (suc w) (suc q) = ≤-suc (w - q) w (minus≤ w q)

  less : (w q : Nat) → 1 ≤ w → suc (w - suc q) ≤ w
  less (suc w) q p = minus≤ w q

shrinks : {A : Set} (q : Nat) (s : Status) (i : Item A) (k : List (Item A))
        → suc (work (resume (suc q) (state [] s (i ∷ k)))) ≤ work (state [] s (i ∷ k))
shrinks q s (item n δ t) k =
  subst (λ w → suc w ≤ all) (sym (work-left (suc q) (state [] s (item n δ t ∷ k)))) (less all q (costs n δ t (total k)))
  where all = work (state [] s (item n δ t ∷ k))

------------------------------------------------------------------------
-- The loop

module _ {A P : Set} (π : Policy A P) where

  -- `round` has the policy's reaction to the chunk that was just taken out. Without
  -- work the run is complete, whatever the policy asked for.
  loop  : (σ : State A) → Acc (work σ) → P → Run A P
  round : (vs : List A) (s : Status) (k : List (Item A)) → Acc (work (state [] s k)) → P × Request → Run A P
  loop (state vs s k) h p = round (onto vs []) s k h (react π p (onto vs []) (phase (state vs s k)))
  round vs s []      h       (p , _)      = last vs (completed s) p
  round vs s (_ ∷ _) h       (p , stop)   = last vs stopped p
  round vs s (i ∷ k) (acc h) (p , more q) = vs ,, loop (resume (suc q) (state [] s (i ∷ k))) (h _ (shrinks q s i k)) p

consume : {A P : Set} → Policy A P → Nat → Decisions → Tree A → Run A P
consume π n δ t = loop π (start n δ t) (accessible _) (initial π)
