{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28L, for the queries that are generated: CA11H's `change`, x + 2 y = t, CA26L's
-- offer 2 x + 3 y = t with either number drawn first, and CA23N's x + y = t. Each one gives as
-- many answers as CA25L's two draws, at every fuel, so `least` is right for it too.
module CA28L.Generated where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Outcome; outcome; answers; status; both; join; _≤_)
open import CA10F.Closed using (walk; single)
open import CA11H.Closed using (only-if) renaming (closed to change-closed)
open import CA11H.Workload using (tied) renaming (result to change)
open import CA13D.Arithmetic hiding (at)
open import CA13D.Draws using (draw; matching)
open import CA13D.General using (size)
open import CA23N.Closed using () renaming (closed to numbers-closed)
open import CA23N.Query using () renaming (result to numbers)
open import CA25L.Draws using (amount; request₂)
open import CA26L.Closed using () renaming (closed to offer-closed)
open import CA26L.Model using (turn)
open import CA26L.Query using (small-first; large-first) renaming (result to offer)
open import CA26S.Line using (prepare)
open import CA26S.Points using (size-++)
open import CA28L.Least
open import CA28L.Right using (least-right; impossible)

------------------------------------------------------------------------
-- As many answers and the same status

Alike : Outcome (Nat × Nat) → Outcome (Nat × Nat) → Set
Alike o r = (size (answers o) ≡ size (answers r)) × (status o ≡ status r)

private
  joined : (o o′ r r′ : Outcome (Nat × Nat)) → Alike o o′ → Alike r r′ → Alike (join o r) (join o′ r′)
  joined (outcome vs s) (outcome vs′ s′) (outcome ws z) (outcome ws′ z′) (p , q) (p′ , q′) =
    trans (size-++ vs ws) (trans (cong (_+ size ws) p) (trans (cong (size vs′ +_) p′) (sym (size-++ vs′ ws′)))) , trans (cong (λ a → both a z) q) (cong (both s′) q′)

  -- CA10F's walk is CA13D's draw.
  through : (g m : Nat) (K L : Nat → Nat → Outcome (Nat × Nat)) → ((x h : Nat) → Alike (K x h) (L x h)) → Alike (walk g m K) (draw g m L)
  through g       zero    K L h = h 0 g
  through zero    (suc m) K L h = refl , refl
  through (suc g) (suc m) K L h = joined (K (suc m) g) (L (suc m) g) (walk g m K) (draw g m L) (h (suc m) g) (through g m K L h)

  in-test : (t n : Nat) (v w : Nat × Nat) → Alike (only-if t n (single v)) (matching t n w)
  in-test zero    zero    v w = refl , refl
  in-test zero    (suc n) v w = refl , refl
  in-test (suc t) zero    v w = refl , refl
  in-test (suc t) (suc n) v w = in-test t n v w

  -- Two draws and a test for the same worths, whatever is made of the two numbers
  by-worth : (e m t b c fuel : Nat) (worth : Nat → Nat → Nat) (made : Nat → Nat → Nat × Nat) → ((x y : Nat) → worth x y ≡ amount e m x y)
           → Alike (walk fuel b λ x f → walk f c λ y _ → only-if t (worth x y) (single (made x y))) (request₂ e m t b c fuel)
  by-worth e m t b c fuel worth made h = through fuel b _ _ λ x f → through f c _ _ λ y _ →
    subst (λ n → Alike (only-if t n (single (made x y))) (matching t (amount e m x y) (x , y))) (sym (h x y)) (in-test t (amount e m x y) (made x y) (x , y))

  same : (o : Outcome (Nat × Nat)) {r s : Outcome (Nat × Nat)} → o ≡ r → Alike r s → Alike o s
  same o {s = s} q = subst (λ r → Alike r s) (sym q)

  one-each : (x : Nat) → x * 1 ≡ x
  one-each x = trans (turn x 1) (+-zero x)

------------------------------------------------------------------------
-- The queries

change-alike : (t b c fuel : Nat) → Alike (change tied t b c fuel) (request₂ 0 1 t b c fuel)
change-alike t b c fuel = same (change tied t b c fuel) (change-closed tied t b c fuel)
  (by-worth 0 1 t b c fuel (λ x y → x + (y + y)) _,_ λ x y → trans (cong (_+ (y + y)) (sym (one-each x))) (cong (x * 1 +_) (sym (twice y))))

offer-alike : (t b c fuel : Nat) → Alike (offer small-first t b c fuel) (request₂ 1 2 t b c fuel)
offer-alike t b c fuel = same (offer small-first t b c fuel) (offer-closed small-first t b c fuel)
  (by-worth 1 2 t b c fuel (λ x y → 2 * x + 3 * y) _,_ λ x y → trans (cong (_+ 3 * y) (turn 2 x)) (cong (x * 2 +_) (turn 3 y)))

-- With the coin of 3 first the bounds change places as well.
turned-alike : (t b c fuel : Nat) → Alike (offer large-first t b c fuel) (request₂ 2 1 t c b fuel)
turned-alike t b c fuel = same (offer large-first t b c fuel) (offer-closed large-first t b c fuel)
  (by-worth 2 1 t c b fuel (λ y x → 3 * y + 2 * x) (λ y x → x , y) λ y x → trans (cong (_+ 2 * x) (turn 3 y)) (cong (y * 3 +_) (turn 2 x)))

numbers-alike : (t b c fuel : Nat) → Alike (numbers t b c fuel) (request₂ 0 0 t b c fuel)
numbers-alike t b c fuel = same (numbers t b c fuel) (numbers-closed t b c fuel)
  (by-worth 0 0 t b c fuel _+_ _,_ λ x y → trans (cong (_+ y) (sym (one-each x))) (cong (x * 1 +_) (sym (one-each y))))

------------------------------------------------------------------------
-- The least fuel for each of them

module For (e m t b c : Nat) (search : Nat → Outcome (Nat × Nat)) (alike : (fuel : Nat) → Alike (search fuel) (request₂ e m t b c fuel)) where

  -- f is enough, and nothing less is.
  exact : (k f : Nat) → least e m b c (prepare e m t b c) k ≡ just f → (g : Nat) → (f ≤ g → k ≤ size (answers (search g))) × (suc g ≤ f → suc (size (answers (search g))) ≤ k)
  exact k f q g = subst (λ n → (f ≤ g → k ≤ n) × (suc g ≤ f → suc n ≤ k)) (sym (fst (alike g))) (least-right e m t b c k f q g)

  no-fuel : (k : Nat) → least e m b c (prepare e m t b c) k ≡ nothing → (g : Nat) → suc (size (answers (search g))) ≤ k
  no-fuel k q g = subst (λ n → suc n ≤ k) (sym (fst (alike g))) (impossible e m t b c k q g)

module ForChange  (t b c : Nat) = For 0 1 t b c (change tied t b c) (change-alike t b c)
module ForOffer   (t b c : Nat) = For 1 2 t b c (offer small-first t b c) (offer-alike t b c)
module ForTurned  (t b c : Nat) = For 2 1 t c b (offer large-first t b c) (turned-alike t b c)
module ForNumbers (t b c : Nat) = For 0 0 t b c (numbers t b c) (numbers-alike t b c)
