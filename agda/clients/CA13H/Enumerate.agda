{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13H: the delayed store against the enumerator of `Brute`. Read out, the
-- store gives the same list: the same members, order and multiplicity.
module CA13H.Enumerate where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import CA13H.Language
open import CA13H.Store
open import CA13H.Brute

------------------------------------------------------------------------
-- The tests mean what the constraints mean

private
  True : Bool → Set
  True b = b ≡ true

  same-⇔ : (a b : Bool) → True (same a b) ⇔ (a ≡ b)
  same-⇔ true  true  = (λ _ → refl) , λ _ → refl
  same-⇔ true  false = (λ ()) , λ ()
  same-⇔ false true  = (λ ()) , λ ()
  same-⇔ false false = (λ _ → refl) , λ _ → refl

  flip-⇔ : (b : Bool) → True (flip b) ⇔ (True b → ⊥)
  flip-⇔ true  = (λ ()) , λ h → ⊥-elim (h refl)
  flip-⇔ false = (λ _ ()) , λ _ → refl

  &&-⇔ : (a b : Bool) → True (a && b) ⇔ (True a × True b)
  &&-⇔ true  b = (λ e → refl , e) , snd
  &&-⇔ false b = (λ ()) , λ ()

  -- Two tests that pass together are one test.
  agree : (a b : Bool) → True a ⇔ True b → a ≡ b
  agree true  b     h = sym (fst h refl)
  agree false true  h = snd h refl
  agree false false h = refl

passes-⇔ : (n : Nat) (c : Atom n) (ρ : Val n) → (passes n c ρ ≡ true) ⇔ Sat n ρ c
passes-⇔ n (x is b) ρ = same-⇔ _ b
passes-⇔ n (x ≐ y)  ρ = same-⇔ _ _
passes-⇔ n (x ≢ y)  ρ = let f , g = flip-⇔ (same (look n ρ x) (look n ρ y)) ; s = same-⇔ (look n ρ x) (look n ρ y) in
  (λ e q → f e (snd s q)) , λ h → g λ t → h (fst s t)

passes-all-⇔ : (n : Nat) (cs : Problem n) (ρ : Val n) → (passes-all n cs ρ ≡ true) ⇔ All n ρ cs
passes-all-⇔ n []       ρ = (λ _ → tt) , λ _ → refl
passes-all-⇔ n (c ∷ cs) ρ = let s = &&-⇔ (passes n c ρ) (passes-all n cs ρ) ; h = passes-⇔ n c ρ ; t = passes-all-⇔ n cs ρ in
  (λ e → fst h (fst (fst s e)) , fst t (snd (fst s e))) , λ { (a , b) → snd s (snd h a , snd t b) }

------------------------------------------------------------------------
-- Reading the store out, on demand. Only the open unknowns are guessed.

extend : (n : Nat) → Maybe (Form n) → Val n → List (Val (suc n))
extend n nothing  ρ = both-bits ρ
extend n (just f) ρ = (ρ , val n ρ f) ∷ []

listed : (n : Nat) → Store n → List (Val n)
listed zero    σ       = tt ∷ []
listed (suc n) (σ , d) = each (listed n σ) (extend n d)

listed? : (n : Nat) → Maybe (Store n) → List (Val n)
listed? n nothing  = []
listed? n (just σ) = listed n σ

private
  fits : (n : Nat) → Val n → Bool → Maybe (Form n) → Bool
  fits n ρ b nothing  = true
  fits n ρ b (just f) = same b (val n ρ f)

  inside : (n : Nat) → Store n → Val n → Bool
  inside zero    σ       ρ       = true
  inside (suc n) (σ , d) (ρ , b) = inside n σ ρ && fits n ρ b d

  inside-⇔ : (n : Nat) (σ : Store n) (ρ : Val n) → True (inside n σ ρ) ⇔ In n ρ σ
  inside-⇔ zero    σ       ρ       = (λ _ → tt) , λ _ → refl
  inside-⇔ (suc n) (σ , d) (ρ , b) = let s = &&-⇔ (inside n σ ρ) (fits n ρ b d) ; h = inside-⇔ n σ ρ ; t = fit d in
    (λ e → fst h (fst (fst s e)) , fst t (snd (fst s e))) , λ { (m , x) → snd s (snd h m , snd t x) }
    where
    fit : (d : Maybe (Form n)) → True (fits n ρ b d) ⇔ Defined n ρ b d
    fit nothing  = (λ _ → tt) , λ _ → refl
    fit (just f) = same-⇔ b (val n ρ f)

  listed-sift : (n : Nat) (σ : Store n) → listed n σ ≡ sift (inside n σ) (every n)
  listed-sift zero    σ       = refl
  listed-sift (suc n) (σ , d) = trans (cong (λ xs → each xs (extend n d)) (listed-sift n σ)) (step (every n))
    where
    pick : (ρ : Val n) (a : Bool) (xs : List (Val n)) (ys : List (Val (suc n))) → each xs (extend n d) ≡ ys
         → each (put a ρ xs) (extend n d) ≡ put (a && fits n ρ false d) (ρ , false) (put (a && fits n ρ true d) (ρ , true) ys)
    pick ρ false xs ys e = e
    pick ρ true  xs ys e = open-or d e
      where
      bit : (v : Bool) → (ρ , v) ∷ ys ≡ put (same false v) (ρ , false) (put (same true v) (ρ , true) ys)
      bit true  = refl
      bit false = refl
      open-or : (d : Maybe (Form n)) → each xs (extend n d) ≡ ys
              → (extend n d ρ ++ each xs (extend n d)) ≡ put (fits n ρ false d) (ρ , false) (put (fits n ρ true d) (ρ , true) ys)
      open-or nothing  e = cong (λ zs → (ρ , false) ∷ (ρ , true) ∷ zs) e
      open-or (just f) e = trans (cong ((ρ , val n ρ f) ∷_) e) (bit (val n ρ f))
    step : (xs : List (Val n)) → each (sift (inside n σ) xs) (extend n d) ≡ sift (inside (suc n) (σ , d)) (each xs both-bits)
    step []       = refl
    step (ρ ∷ xs) = pick ρ (inside n σ ρ) (sift (inside n σ) xs) _ (step xs)

  sift-cong : {A : Set} (P Q : A → Bool) (xs : List A) → ((x : A) → P x ≡ Q x) → sift P xs ≡ sift Q xs
  sift-cong P Q []       h = refl
  sift-cong P Q (x ∷ xs) h = trans (cong (λ b → put b x (sift P xs)) (h x)) (cong (put (Q x) x) (sift-cong P Q xs h))

  none : {A : Set} (xs : List A) → sift (λ _ → false) xs ≡ []
  none []       = refl
  none (x ∷ xs) = none xs

-- The comparison: one list, for every problem.
same-list : (n : Nat) (cs : Problem n) → listed? n (solve n cs) ≡ brute n cs
same-list n cs = by (solve n cs) (solve-exact n cs)
  where
  by : (r : Maybe (Store n)) → Exact n r (λ ρ → All n ρ cs) → listed? n r ≡ brute n cs
  by nothing  e = trans (sym (none (every n))) (sift-cong _ _ (every n) λ ρ →
    agree false (passes-all n cs ρ) ((λ ()) , λ t → ⊥-elim (e ρ (fst (passes-all-⇔ n cs ρ) t))))
  by (just σ) e = trans (listed-sift n σ) (sift-cong _ _ (every n) λ ρ → let i = inside-⇔ n σ ρ ; p = passes-all-⇔ n cs ρ in
    agree _ _ ((λ t → snd p (fst (e ρ) (fst i t))) , λ t → snd i (snd (e ρ) (fst p t))))

------------------------------------------------------------------------
-- The number of models is a power of two: one factor for each open unknown.

count : {A : Set} → List A → Nat
count []       = zero
count (_ ∷ xs) = suc (count xs)

models : (n : Nat) → Store n → Nat
models zero    σ             = 1
models (suc n) (σ , nothing) = models n σ + models n σ
models (suc n) (σ , just _)  = models n σ

listed-count : (n : Nat) (σ : Store n) → count (listed n σ) ≡ models n σ
listed-count zero    σ            = refl
listed-count (suc n) (σ , nothing) = trans (twice (listed n σ)) (cong (λ k → k + k) (listed-count n σ))
  where
  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)
  twice : (xs : List (Val n)) → count (each xs both-bits) ≡ count xs + count xs
  twice []       = refl
  twice (x ∷ xs) = cong suc (trans (cong suc (twice xs)) (sym (+-suc (count xs) (count xs))))
listed-count (suc n) (σ , just f)  = trans (once (listed n σ)) (listed-count n σ)
  where
  once : (xs : List (Val n)) → count (each xs (extend n (just f))) ≡ count xs
  once []       = refl
  once (x ∷ xs) = cong suc (once xs)
