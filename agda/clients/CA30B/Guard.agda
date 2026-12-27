{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30B, the guard alone. If its answer is taken away, the converse of CA29S holds
-- without any premise about keys: there is a witness exactly if a search of the guard alone
-- is cut with fuel for all open keys of the evidence but one. So one search decides whether
-- there is a witness at all, and gives one.
module CA30B.Guard where

open import Kics.Base
open import Kics.Bag using (sym; trans; subst)
open import Kics.Runtime using (ID; Decisions; Tree; ret; search; status; Status; cut; exhausted; _≤_)
open import Link.Read using (Envᴸ)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA15E.Prune using (erase)
open import CA18B.Hints using (items; items-tree)
open import CA18B.Justified using (Known-key; Coveredᵀ)
open import CA19F.Program using (Point)
open import CA20F.Enough using (support-reads)
open import CA20F.Support using (support; read)
open import CA22L.Cost using (Once; price; price-listed; distinct-once)
open import CA27B.Numbers using (go-on; go-on-agrees)
open import CA27B.Path using (Open; Asks-all)
open import CA28O.Way using (Decided)
open import CA29S.Exact using (cut-path; path-cuts)
open import CA29S.Meet
open import CA30B.Behind

-- The guard, and nothing behind it
alone : Nat → Point → Tree ⊤
alone t P = erase (items-tree (Point.numbers P) [] (ret tt) (just t) (items (Point.sum P)))

module _ (t : Nat) (P : Point) where

  private
    γ = Point.numbers P
    us = items (Point.sum P)
    ks = support P
    once = distinct-once (read γ us)

  alone-covered : Coveredᵀ ks (alone t P)
  alone-covered = items-covered ks γ (ret tt) tt (just t) us (support-reads P)

  alone-asks : (δ : Decisions) (e : Assignment) → Witness δ e P → Asks-all e δ (alone t P) ks
  alone-asks δ e w i k n = meets-asks e γ [] (ret tt) i us (w i k n) (just t)

  alone-meets : (δ : Decisions) (e : Assignment) → Asks-all e δ (alone t P) ks → Witness δ e P
  alone-meets δ e q i k n = by (asks-split e γ [] (ret tt) i (just t) us (q i k n))
    where
    by : Meets e γ us i ⊎ (_ × ⊥) → Meets e γ us i
    by (inl m)        = m
    by (inr (_ , ()))

  -- Necessary
  alone-witness : (m : Nat) (δ : Decisions) → price ks δ ≤ suc m → status (search m δ (alone t P)) ≡ cut → Σ Assignment λ e → Agrees δ e × Witness δ e P
  alone-witness m δ h x = let e , a , q = cut-path ks once m δ (alone t P) alone-covered h x in e , a , alone-meets δ e q

  -- and sufficient
  witness-alone : (m : Nat) (δ : Decisions) (e : Assignment) → price ks δ ≡ suc m → Agrees δ e → Witness δ e P → status (search m δ (alone t P)) ≡ cut
  witness-alone m δ e p a w = path-cuts ks once m δ (alone t P) p (e , a , alone-asks δ e w)

  -- Is there a witness? With no open key every path is one.
  some-witness? : (δ : Decisions) → Decided (Σ Assignment λ e → Agrees δ e × Witness δ e P)
  some-witness? δ = by (price ks δ) refl
    where
    reflexive : (n : Nat) → n ≤ n
    reflexive zero    = tt
    reflexive (suc n) = reflexive n
    no-zero : {n : Nat} → zero ≡ suc n → ⊥
    no-zero ()
    by : (p : Nat) → price ks δ ≡ p → Decided (Σ Assignment λ e → Agrees δ e × Witness δ e P)
    by zero    p = inl (go-on δ , go-on-agrees δ , λ i k n → ⊥-elim (no-zero (trans (sym p) (price-listed i true δ ks once n k))))
    by (suc m) p = on (status (search m δ (alone t P))) refl
      where
      no-both : cut ≡ exhausted → ⊥
      no-both ()
      on : (s : Status) → status (search m δ (alone t P)) ≡ s → Decided (Σ Assignment λ e → Agrees δ e × Witness δ e P)
      on cut       x = inl (alone-witness m δ (subst (_≤ suc m) (sym p) (reflexive (suc m))) x)
      on exhausted x = inr λ { (e , a , w) → no-both (trans (sym (witness-alone m δ e p a w)) x) }
