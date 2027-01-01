{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37B: what a guard beside the request does. The names say "the request, or this one pair", and the
-- guard takes the pair out. The rows are those with the meaning of the request.
module CA37B.Rows where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (exact; run)
open import CA10F.Closed using (single)
open import CA11H.Direct using (when)
open import CA34A.Asked using (names-at)
open import CA34A.Bundle using (x-at; y-at; z-at) renaming (searched to bundle-searched)
open import CA35B.Depths using (not)
open import CA35B.Except using (apart)
open import CA35B.Guarded using (if-apart; except-at) renaming (searched to except-searched)
open import CA35B.Language
open import CA35B.Rows
open import CA35B.Run using (run; apart-is; Ended)
open import CA36A.Select using (Works; names-work; guard-works)
open import CA36A.Wider
open import CA37B.Choose
open import CA37B.Hidden

------------------------------------------------------------------------
-- 1. The guard's test

private
  sum-is : (m n : Nat) → ((m + n) == 0) ≡ ((m == 0) && (n == 0))
  sum-is zero    n = refl
  sum-is (suc m) n = refl

  and≡ : {a a′ c c′ : Bool} → a ≡ a′ → c ≡ c′ → (a && c) ≡ (a′ && c′)
  and≡ refl refl = refl

  -- The test is 0 at the pair only.
  test-is : (u v x y : Nat) → ((apart x u + apart y v) == 0) ≡ pair-at u v x y
  test-is u v x y = trans (sum-is (apart x u) (apart y v)) (and≡ (apart-is x u) (apart-is y v))

  one-row : (n : Nat) (r : Nat × Nat) → Of (when (not (n == 0)) (r ∷ [])) (if-apart n (single r))
  one-row zero    r = of tt λ _ → refl
  one-row (suc n) r = of (⊑-self (r ∷ [])) λ _ → refl

private
  Row-of : Nat × Nat → Nat → Bool → Set
  Row-of r n p = Of (when (not p) (r ∷ [])) (if-apart n (single r))

guard-row : (u v x y z : Nat) → Of (when (not (pair-at u v x y)) ((x + y , z) ∷ [])) (if-apart (apart x u + apart y v) (single (x + y , z)))
guard-row u v x y z = subst (Row-of (x + y , z) (apart x u + apart y v)) (test-is u v x y) (one-row (apart x u + apart y v) (x + y , z))

------------------------------------------------------------------------
-- 2. The rows and the status

-- The names and the guard mean H, for all x and y. (`Wider.sound` has it for the pairs that the search meets.)
sound-at : (H : Condition) (u v : Nat) → H u v ≡ false → (x y : Nat) → (or-pair u v H x y && not (pair-at u v x y)) ≡ H x y
sound-at H u v un x y = by (x == u) refl (y == v) refl
  where
  equal : (m n : Nat) → (m == n) ≡ true → m ≡ n
  equal zero    zero    e = refl
  equal zero    (suc n) ()
  equal (suc m) zero    ()
  equal (suc m) (suc n) e = cong suc (equal m n e)
  at : (h p : Bool) → (p ≡ true → h ≡ false) → ((h || p) && not p) ≡ h
  at true  true  k = sym (k refl)
  at true  false k = refl
  at false true  k = refl
  at false false k = refl
  by : (p : Bool) → (x == u) ≡ p → (q : Bool) → (y == v) ≡ q → (or-pair u v H x y && not (pair-at u v x y)) ≡ H x y
  by p e q d = at (H x y) (pair-at u v x y) λ k → inside p e q d (trans (sym (and≡ e d)) k)
    where
    inside : (p : Bool) → (x == u) ≡ p → (q : Bool) → (y == v) ≡ q → (p && q) ≡ true → H x y ≡ false
    inside true  e true  d _ = trans (cong (λ x → H x y) (equal x u e)) (trans (cong (H u) (equal y v d)) un)
    inside true  e false d ()
    inside false e q     d ()

module _ (s : Supply) (b t c fuel : Nat) where

  -- The ordinary search for a guard beside the request
  beside-search : {H : Condition} → Single H b → Outcome (Nat × Nat)
  beside-search g = search fuel (names-at s b c (list (others g))) (except-at s b t c (u g) (v g))

  beside-right : (H : Condition) (g : Single H b) → Of (wanted H b t c) (beside-search g)
  beside-right H g@(single-guard u v _ un n) = subst (Of (wanted H b t c)) (sym (except-searched s b t c u v fuel _))
    (tested-rows s H (or-pair u v H) (λ x y → not (pair-at u v x y)) b t c fuel n (sound-at H u v un) _ (guard-row u v))

  -- With this much fuel every search ends.
  Enough : Set
  Enough = (b + (b + (c + 0))) ≤ fuel

  beside-ends : {H : Condition} (g : Single H b) → Enough → Exhausted (status (beside-search g))
  beside-ends g h = subst (λ o → Exhausted (status o)) (sym (except-searched s b t c (u g) (v g) fuel _))
    (branches-ended _ (x-at s) (y-at s) (z-at s) b t c fuel _ (λ x y z → if-apart-ended (apart x (u g) + apart y (v g)) _ tt) h)

  selected-ends : {r : Request} (p : Plan r b) → Works p → Enough → Ended (run s p t c fuel)
  selected-ends _ (names-work n) h = subst (λ o → Exhausted (status o)) (sym (bundle-searched s b t c fuel _)) (branches-ended _ (x-at s) (y-at s) (z-at s) b t c fuel _ (λ _ _ _ → tt) h)
  selected-ends _ (guard-works u v l n e un) h = subst (λ o → Exhausted (status o)) (sym (except-searched s b t c u v fuel _))
    (branches-ended _ (x-at s) (y-at s) (z-at s) b t c fuel _ (λ x y z → if-apart-ended (apart x u + apart y v) _ tt) h)

------------------------------------------------------------------------
-- 3. Conditions that are alike for the pairs that the search meets have the same rows.

wanted-alike : (H H′ : Condition) (b t c : Nat) → Alike b H H′ → wanted H b t c ≡ wanted H′ b t c
wanted-alike H H′ b t c e = trans (sym (from-parts (λ _ → true) (λ _ _ → true) H H b t c λ _ _ _ _ → refl)) (from-parts (λ _ → true) (λ _ _ → true) H′ H b t c e)
