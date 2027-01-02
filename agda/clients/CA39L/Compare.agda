{-# OPTIONS --safe --cubical-compatible #-}

module CA39L.Compare where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (choose; test-true)
open import CA23F.Numbers using (≤-trans; ≤-refl)
open import CA30R.Ledger using (Limits; lowest; highest; from-to)
open import CA31E.Resume using (meets)
open import CA31R.Client using (narrower)
open import CA35D.Triples using (Verdict; number-is; closed-by)
open import CA37S.Published using (Inside; cut-second)
open import CA37S.Queues using (Queue; by-queues; sum-of)
open import CA39L.Close using (Met)

private variable
  n : Nat

same : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
same zero zero h g = refl
same (suc a) (suc b) h g = cong suc (same a b h g)

point : (k : Limits) (u : Nat) → Inside k u → Met k → from-to u u ≡ k
point (from-to a b) u (p , q) h rewrite same a u p (≤-trans u b a q h) | same b u (≤-trans b a u h p) q = refl

closed : (ws : List (Queue n)) (k : Limits) (v : Verdict n) (u : Nat) →
  v ≡ number-is u → Met (sum-of ws) →
  Inside (choose (meets k) k (narrower k (sum-of ws))) u →
  by-queues ws (choose (meets k) k (closed-by v k)) ≡ choose (meets k) k (narrower k (sum-of ws))
closed ws k ._ u refl h i = by (meets k) refl i
  where
  s = sum-of ws
  l = narrower k s
  by : (b : Bool) → meets k ≡ b → Inside (choose b k l) u →
    by-queues ws (choose b k (from-to u u)) ≡ choose b k l
  by true e p = cong (λ b → choose b k (CA37S.Queues.cut-with ws k)) e
  by false e p = trans (cong (λ b → choose b (from-to u u) (CA37S.Queues.cut-with ws (from-to u u)))
    (test-true u u (≤-refl u))) (point l u p below)
    where
    below : Met l
    below = ≤-trans (highest l) (highest s) (lowest l) (snd (cut-second k s))
      (≤-trans (highest s) (lowest s) (lowest l) h (fst (cut-second k s)))
