{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B: what two guards do. The names say "the request, or one of the two pairs", and the guards take the two out. The rows are those with the
-- meaning of the request.
module CA38B.Rows where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (exact; run)
open import CA10F.Closed using (single)
open import CA11H.Direct using (when)
open import CA34A.Asked using (names-at)
open import CA34A.Bundle using (x-at; y-at; z-at)
open import CA35B.Depths using (not)
open import CA35B.Except using (apart)
open import CA35B.Guarded using (if-apart)
open import CA35B.Language
open import CA35B.Rows
open import CA35B.Run using (apart-is)
open import CA36A.Wider using (pair-at; or-pair)
open import CA37B.Hidden using (tested-rows; branches-ended; if-apart-ended)
open import CA37B.Rows using (sound-at; Enough)
open import CA38B.Choose
open import CA38B.Searched
open import CA38B.Two

private
  sum-is : (m n : Nat) → ((m + n) == 0) ≡ ((m == 0) && (n == 0))
  sum-is zero    n = refl
  sum-is (suc m) n = refl

  and≡ : {a a′ c c′ : Bool} → a ≡ a′ → c ≡ c′ → (a && c) ≡ (a′ && c′)
  and≡ refl refl = refl

  test-is : (u v x y : Nat) → ((apart x u + apart y v) == 0) ≡ pair-at u v x y
  test-is u v x y = trans (sum-is (apart x u) (apart y v)) (and≡ (apart-is x u) (apart-is y v))

  one-row : (m n : Nat) (r : Nat × Nat) → Of (when (not (m == 0) && not (n == 0)) (r ∷ [])) (if-apart m (if-apart n (single r)))
  one-row zero    n       r = of tt λ _ → refl
  one-row (suc m) zero    r = of tt λ _ → refl
  one-row (suc m) (suc n) r = of (⊑-self (r ∷ [])) λ _ → refl

  turned : (m p q : Bool) → (m && (p && q)) ≡ ((m && q) && p)
  turned true  true  true  = refl
  turned true  true  false = refl
  turned true  false true  = refl
  turned true  false false = refl
  turned false p     q     = refl

-- The names and the two guards mean H, for all x and y.
both-sound : (H : Condition) (u v u′ v′ : Nat) → H u v ≡ false → or-pair u v H u′ v′ ≡ false
           → (x y : Nat) → (or-both u v u′ v′ H x y && (not (pair-at u v x y) && not (pair-at u′ v′ x y))) ≡ H x y
both-sound H u v u′ v′ e e′ x y = trans (turned (or-both u v u′ v′ H x y) (not (pair-at u v x y)) (not (pair-at u′ v′ x y)))
  (trans (cong (_&& not (pair-at u v x y)) (sound-at (or-pair u v H) u′ v′ e′ x y)) (sound-at H u v e x y))

-- So what is found is two guards.
both-guard : (H : Condition) (b : Nat) (g : Double H b) → Guarded-by-two H b (u g) (v g) (u′ g) (v′ g)
both-guard H b (double-guard u v u′ v′ e e′ n) = or-both u v u′ v′ H , (about-x (list n) b , about-y (list n) , exact n) , λ x y _ _ →
  trans (joined (or-both u v u′ v′ H x y) (not (pair-at u v x y)) (not (pair-at u′ v′ x y))) (both-sound H u v u′ v′ e e′ x y)
  where
  joined : (m p q : Bool) → ((m && p) && q) ≡ (m && (p && q))
  joined true  p q = refl
  joined false p q = refl

module _ (s : Supply) (b t c fuel : Nat) where

  -- The ordinary search with two guards
  two-search : {H : Condition} → Double H b → Outcome (Nat × Nat)
  two-search g = search fuel (names-at s b c (list (others g))) (two-at s b t c (u g) (v g) (u′ g) (v′ g))

  two-right : (H : Condition) (g : Double H b) → Of (wanted H b t c) (two-search g)
  two-right H (double-guard u v u′ v′ e e′ n) = subst (Of (wanted H b t c)) (sym (two-searched s b t c u v u′ v′ fuel _))
    (tested-rows s H (or-both u v u′ v′ H) (λ x y → not (pair-at u v x y) && not (pair-at u′ v′ x y)) b t c fuel n (both-sound H u v u′ v′ e e′) _ row)
    where
    row : (x y z : Nat) → Of (when (not (pair-at u v x y) && not (pair-at u′ v′ x y)) ((x + y , z) ∷ [])) (unless-two u v u′ v′ x y z)
    row x y z = subst (λ p → Of (when p ((x + y , z) ∷ [])) (unless-two u v u′ v′ x y z)) (and≡ (cong not (test-is u v x y)) (cong not (test-is u′ v′ x y)))
      (one-row (apart x u + apart y v) (apart x u′ + apart y v′) (x + y , z))

  two-ends : {H : Condition} (g : Double H b) → Enough s b t c fuel → Exhausted (status (two-search g))
  two-ends g h = subst (λ o → Exhausted (status o)) (sym (two-searched s b t c (u g) (v g) (u′ g) (v′ g) fuel _))
    (branches-ended _ (x-at s) (y-at s) (z-at s) b t c fuel _ (λ x y z → if-apart-ended (apart x (u g) + apart y (v g)) _ (if-apart-ended (apart x (u′ g) + apart y (v′ g)) _ tt)) h)
