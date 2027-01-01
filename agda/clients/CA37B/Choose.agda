{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37B: which route does a request get? First CA36A's selection. Only if that refuses, every pair that
-- the search meets is tried as the guard (CA36A.Wider), also one that the request doesn't write.
module CA37B.Choose where

open import Agda.Builtin.Nat using (_-_; _==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (_≤_)
open import CA35B.Depths using (not; keeps)
open import CA35B.Language
open import CA36A.Select
open import CA36A.Wider

-- Neither names nor any one guard with names say it.
Beyond : Condition → Nat → Set
Beyond H b = No-names H b × ((u v : Nat) → Guarded-by H b u v → ⊥)

data Route (r : Request) (b : Nat) : Set where
  selected : Σ (Plan r b) Works → Route r b
  beside   : Single (meant r) b → Route r b
  beyond   : Beyond (meant r) b → Route r b

private
  unsaid : (r : Request) (b : Nat) → No-names (meant r) b → Named (meant r) b ⊎ Single (meant r) b ⊎ Beyond (meant r) b → Route r b
  unsaid r b un (inl n)       = ⊥-elim (un _ _ (exact n))
  unsaid r b un (inr (inl g)) = beside g
  unsaid r b un (inr (inr k)) = beyond k

widen : {r : Request} {b : Nat} → Selected r b → Route r b
widen         (inl p) = selected p
widen {r} {b} (inr n) = unsaid r b (no-names n) (decide (meant r) b)

choose : (r : Request) (b : Nat) → Route r b
choose r b = widen (select r b)

------------------------------------------------------------------------
-- The refusal is about the meaning for the pairs that the search meets, not about how the request is written.

Alike : Nat → Condition → Condition → Set
Alike b H H′ = (x y : Nat) → x ≤ b → y ≤ x → H x y ≡ H′ x y

beyond-alike : (b : Nat) (H H′ : Condition) → Alike b H H′ → Beyond H b → Beyond H′ b
beyond-alike b H H′ e (un , none) =
  (λ f d h → un f d λ x y x≤ y≤ → trans (h x y x≤ y≤) (sym (e x y x≤ y≤))) ,
  λ { u v (M , w , h) → none u v (M , w , λ x y x≤ y≤ → trans (h x y x≤ y≤) (sym (e x y x≤ y≤))) }

-- A guard beside the request is one only where CA36A refuses.
widened : {r : Request} {b : Nat} (q : Selected r b) (g : Single (meant r) b) → widen q ≡ beside g → Refusal r b
widened (inl _) g ()
widened (inr n) g _ = n

------------------------------------------------------------------------
-- A request that no pair fulfils is never refused: a guard at (0 , 0) with names for that pair alone says it.

private
  all-no : (n k : Nat) → k ≤ n → keeps (λ _ → just true) n k ≡ ((n - k) == 0)
  all-no zero    zero    _ = refl
  all-no (suc n) zero    _ = refl
  all-no (suc n) (suc k) h = all-no n k h

  gone : (p : Bool) → (p && not p) ≡ false
  gone true  = refl
  gone false = refl

contradiction : (H : Condition) (b : Nat) → ((x y : Nat) → x ≤ b → y ≤ x → H x y ≡ false) → Beyond H b → ⊥
contradiction H b no-pair (_ , none) = none 0 0 (pair-at 0 0 , ((λ _ → just true) , (λ _ → nothing) , fit) , λ x y x≤ y≤ → trans (gone (pair-at 0 0 x y)) (sym (no-pair x y x≤ y≤)))
  where
  at : (x y : Nat) → y ≤ x → ((x == 0) && keeps (λ _ → nothing) x (x - y)) ≡ pair-at 0 0 x y
  at zero    zero    _ = refl
  at (suc x) y       _ = refl
  fit : Fits (pair-at 0 0) b (λ _ → just true) (λ _ → nothing)
  fit x y x≤ y≤ = trans (cong (_&& keeps (λ _ → nothing) x (x - y)) (trans (all-no b (b - x) (less b x)) (cong (_== 0) (back b x x≤)))) (at x y y≤)
