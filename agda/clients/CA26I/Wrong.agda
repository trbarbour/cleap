{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26I, three callers that are wrong on purpose. Each halves on something that a
-- larger quota can undo.
module CA26I.Wrong where

open import Kics.Base
open import Kics.Bag using (cong; Dec; yes; no; Discrete)
open import Kics.Runtime
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; more-in; state-in)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA26I.Probing

private variable
  A : Set

-- 1. It asks each time for as many answers as transitions, and takes a page with exactly k
-- as the sign. A page with more says no. Its caller gets the same replies as `locate` does
-- from those requests, so the fault is in the test alone.
exactly : (k L : Nat) → Caller (Maybe Nat)
exactly k L = look L λ n → first (same k n)
  where
  same : Nat → Nat → Bool
  same zero    zero    = true
  same (suc a) (suc b) = same a b
  same _       _       = false
  halving  : (depth lo w : Nat) → Caller (Maybe Nat)
  halving′ : (depth lo w half : Nat) → Caller (Maybe Nat)
  on       : (depth lo w half : Nat) → Bool → Caller (Maybe Nat)
  halving zero    lo w = done (just (lo + w))
  halving (suc d) lo w = halving′ d lo w (half w)
  halving′ d lo w zero      = done (just (lo + w))
  halving′ d lo w m@(suc _) = look (lo + m) λ n → on d lo w m (same k n)
  on d lo w m true  = halving d lo m
  on d lo w m false = halving d (lo + m) (half (suc w))
  first : Bool → Caller (Maybe Nat)
  first true  = halving L 0 L
  first false = done nothing

-- 2. It looks for the least quota at which the pages of two sessions differ. This is
-- `locate` itself, for a number that is 1 if they differ. That number doesn't only grow.
module _ (d : Discrete A) (h h′ : Keeping) (x : SessionIn h A) (y : SessionIn h′ A) where

  private
    unlike : {B C : Set} → Dec B → Dec C → Nat
    unlike (yes _) (yes _) = 0
    unlike _       _       = 1

    lists : (vs ws : List A) → Dec (vs ≡ ws)
    lists []       []       = yes refl
    lists []       (_ ∷ _)  = no λ ()
    lists (_ ∷ _)  []       = no λ ()
    lists (v ∷ vs) (w ∷ ws) = on (d v w) (lists vs ws)
      where
      on : Dec (v ≡ w) → Dec (vs ≡ ws) → Dec (_≡_ {A = List A} (v ∷ vs) (w ∷ ws))
      on (yes refl) (yes refl) = yes refl
      on (no n)     _          = no λ e → n (cong (λ { [] → v ; (z ∷ _) → z }) e)
      on (yes _)    (no n)     = no λ e → n (cong (λ { [] → [] ; (_ ∷ zs) → zs }) e)

    states : (p q : Status) → Dec (p ≡ q)
    states exhausted exhausted = yes refl
    states cut       cut       = yes refl
    states exhausted cut       = no λ ()
    states cut       exhausted = no λ ()

  differ : Nat → Nat
  differ w = by (more-in h (w answers-within w) x) (more-in h′ (w answers-within w) y)
    where
    by : List A × SessionIn h A → List A × SessionIn h′ A → Nat
    by (vs , x′) (ws , y′) = unlike (lists vs ws) (states (state-in h x′) (state-in h′ y′))

  by-pages : (L : Nat) → Maybe Nat
  by-pages L = told differ (locate 1 L)
