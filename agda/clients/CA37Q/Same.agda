{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37Q: the cheap search for a route finds CA37B's: the same names, the same pair and the same names
-- for the rest, or nothing where CA37B has a proof that no one guard works.
module CA37Q.Same where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime using (_≤_)
open import CA34A.Asked using () renaming (Said to Answers)
open import CA35B.Language
open import CA36A.Select using (Selected; select; names-work; guard-works; no-names)
open import CA36A.Wider using (Single; single-guard; or-pair; pair-at) renaming (decide to decide-wide)
open import CA37A.Select
open import CA37A.Table
open import CA37B.Choose using (selected; beside; beyond; choose; widen) renaming (Route to Proved)
open import CA37B.Rows using (sound-at)
open import CA37Q.Hidden
open import CA37Q.Wide

-- A route without its proofs
as-route : {r : Request} {b : Nat} → Proved r b → Route
as-route (selected p)                     = route-of (inl p)
as-route (beside (single-guard u v _ _ n)) = guard u v (list n)
as-route (beyond _)                       = no-route

private
  module _ (H : Condition) (b : Nat) where

    found : {P : Set} → Single H b ⊎ P → Maybe (Nat × Nat × Answers)
    found (inl (single-guard u v _ _ n)) = just (u , v , list n)
    found (inr _)                        = nothing

    -- One pair
    at-pair : (u v : Nat) (u≤ : u ≤ b) (v≤ : v ≤ u) → found (try-pair H b u v u≤ v≤) ≡ beside-at b (table H b) u v (H u v)
    at-pair u v u≤ v≤ = by (H u v) refl
      where
      K = or-pair u v H
      wanted : H u v ≡ false → K u v ≡ true
      wanted e = trans (cong (_|| pair-at u v u v) e) (itself u v)
        where
        same : (n : Nat) → (n == n) ≡ true
        same zero    = refl
        same (suc n) = same n
        itself : (u v : Nat) → pair-at u v u v ≡ true
        itself u v = trans (cong (_&& (v == v)) (same u)) (same v)
      with-names : (e : H u v ≡ false) (n : Named K b ⊎ No-names K b) → found (by-named H b u v u≤ v≤ e n) ≡ with-pair u v (view K b n)
      with-names e (inl n) = refl
      with-names e (inr k) = refl
      by : (h : Bool) (e : H u v ≡ h) → found (by-value H b u v u≤ v≤ h e) ≡ beside-at b (table H b) u v h
      by true  e = refl
      by false e = trans (with-names e (names? K b)) (cong (with-pair u v) (sym (trans (cong (decide b) (marked H K u v (sound-at H u v e) (wanted e) b)) (decide-is K b))))

    -- The first pair with something
    first-is : {P : Nat → Set} (m : Nat) (h : (i : Nat) → i ≤ m → Single H b ⊎ P i) (k : Nat → Maybe (Nat × Nat × Answers))
             → ((i : Nat) (i≤ : i ≤ m) → found (h i i≤) ≡ k i) → found (up-to m h) ≡ first-up m k
    first-is zero h k e with h 0 tt | e 0 tt
    ... | inl _ | d = d
    ... | inr _ | d = d
    first-is (suc m) h k e with h 0 tt | e 0 tt | up-to m (λ i i≤ → h (suc i) i≤) | first-is m (λ i i≤ → h (suc i) i≤) (λ i → k (suc i)) (λ i i≤ → e (suc i) i≤)
    ... | inl _ | d | _     | _ = cong (or-later m (λ i → k (suc i))) d
    ... | inr _ | d | inl _ | l = trans l (cong (or-later m (λ i → k (suc i))) d)
    ... | inr _ | d | inr _ | l = trans l (cong (or-later m (λ i → k (suc i))) d)

wide-is : (r : Request) (b : Nat) → wide r b ≡ as-route (choose r b)
wide-is r b = trans (cong (or-beside r b (table H b)) (quick-is r b)) (by (select r b))
  where
  H = meant r
  by : (q : Selected r b) → or-beside r b (table H b) (route-of q) ≡ as-route (widen q)
  by (inl (_ , names-work _))            = refl
  by (inl (_ , guard-works _ _ _ _ _ _)) = refl
  by (inr n) with names? H b
  ... | inl m  = ⊥-elim (no-names n _ _ (exact m))
  ... | inr un = ends (up-to b λ u u≤ → up-to u λ v v≤ → try-pair H b u v u≤ v≤) (first-is H b b _ _ λ u u≤ → first-is H b u _ _ λ v v≤ → at-pair H b u v u≤ v≤)
    where
    ends : (f : Single H b ⊎ None H b) {m : Maybe (Nat × Nat × Answers)} → found H b f ≡ m → as-guard r b m ≡ as-route (unsaid r b (no-names n) (outcome-of H b un f))
    ends (inl (single-guard u v _ _ m)) e = cong (as-guard r b) (sym e)
    ends (inr _)                        e = cong (as-guard r b) (sym e)
