{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24G, lists only: those members of a list whose price is within a limit. If the price
-- never falls along the list, they are the front of it; if it never rises, they are its end.
module CA24G.Runs where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_; Means; tested; never; choose)

module _ {A : Set} (p : A → Bool) where

  -- All members that pass
  sift : List A → List A
  sift []       = []
  sift (v ∷ vs) = choose (p v) (v ∷ sift vs) (sift vs)

  -- The members before the first one that fails, and what is left
  front beyond : List A → List A
  front []       = []
  front (v ∷ vs) = choose (p v) (v ∷ front vs) []
  beyond []       = []
  beyond (v ∷ vs) = choose (p v) (beyond vs) (v ∷ vs)

  -- The first member that passes and all behind it
  end : List A → List A
  end []       = []
  end (v ∷ vs) = choose (p v) (v ∷ vs) (end vs)

  front-beyond : (vs : List A) → front vs ++ beyond vs ≡ vs
  front-beyond []       = refl
  front-beyond (v ∷ vs) = by (p v)
    where
    by : (d : Bool) → choose d (v ∷ front vs) [] ++ choose d (beyond vs) (v ∷ vs) ≡ v ∷ vs
    by true  = cong (v ∷_) (front-beyond vs)
    by false = refl

module _ {A : Set} (price : A → Nat) where

  Rises Falls : List A → Set
  Rises []       = ⊤
  Rises (v ∷ vs) = ((w : A) → w ∈ vs → price v ≤ price w) × Rises vs
  Falls []       = ⊤
  Falls (v ∷ vs) = ((w : A) → w ∈ vs → price w ≤ price v) × Falls vs

  within : Nat → A → Bool
  within limit v = price v ≤ᵇ limit

  module _ (limit : Nat) where

    in-sift-to : (v : A) (vs : List A) → v ∈ sift (within limit) vs → (v ∈ vs) × (price v ≤ limit)
    in-sift-to v (w ∷ vs) = by (within limit w) (tested (price w) limit)
      where
      later : v ∈ sift (within limit) vs → (v ∈ (w ∷ vs)) × (price v ≤ limit)
      later i = inr (fst (in-sift-to v vs i)) , snd (in-sift-to v vs i)
      by : (d : Bool) → Means (price w) limit d → v ∈ choose d (w ∷ sift (within limit) vs) (sift (within limit) vs) → (v ∈ (w ∷ vs)) × (price v ≤ limit)
      by true  l (inl e) = inl e , subst (λ u → price u ≤ limit) e l
      by true  l (inr i) = later i
      by false l i       = later i

    in-sift-from : (v : A) (vs : List A) → v ∈ vs → price v ≤ limit → v ∈ sift (within limit) vs
    in-sift-from v (w ∷ vs) i k = by (within limit w) (tested (price w) limit) i
      where
      by : (d : Bool) → Means (price w) limit d → v ∈ (w ∷ vs) → v ∈ choose d (w ∷ sift (within limit) vs) (sift (within limit) vs)
      by true  l (inl e) = inl e
      by true  l (inr i) = inr (in-sift-from v vs i k)
      by false l (inl e) = ⊥-elim (never limit (≤-trans (suc limit) (price w) limit l (subst (λ u → price u ≤ limit) (sym e) k)))
      by false l (inr i) = in-sift-from v vs i k

    private
      nothing-in : (vs : List A) → ((w : A) → w ∈ vs → suc limit ≤ price w) → sift (within limit) vs ≡ []
      nothing-in []       h = refl
      nothing-in (v ∷ vs) h = by (within limit v) (tested (price v) limit)
        where
        by : (d : Bool) → Means (price v) limit d → choose d (v ∷ sift (within limit) vs) (sift (within limit) vs) ≡ []
        by true  l = ⊥-elim (never limit (≤-trans (suc limit) (price v) limit (h v (inl refl)) l))
        by false l = nothing-in vs λ w i → h w (inr i)

      all-in : (vs : List A) → ((w : A) → w ∈ vs → price w ≤ limit) → sift (within limit) vs ≡ vs
      all-in []       h = refl
      all-in (v ∷ vs) h = by (within limit v) (tested (price v) limit)
        where
        by : (d : Bool) → Means (price v) limit d → choose d (v ∷ sift (within limit) vs) (sift (within limit) vs) ≡ v ∷ vs
        by true  l = cong (v ∷_) (all-in vs λ w i → h w (inr i))
        by false l = ⊥-elim (never limit (≤-trans (suc limit) (price v) limit l (h v (inl refl))))

    rising : (vs : List A) → Rises vs → sift (within limit) vs ≡ front (within limit) vs
    rising []       r       = refl
    rising (v ∷ vs) (f , r) = by (within limit v) (tested (price v) limit)
      where
      by : (d : Bool) → Means (price v) limit d → choose d (v ∷ sift (within limit) vs) (sift (within limit) vs) ≡ choose d (v ∷ front (within limit) vs) []
      by true  l = cong (v ∷_) (rising vs r)
      by false l = nothing-in vs λ w i → ≤-trans (suc limit) (price v) (price w) l (f w i)

    falling : (vs : List A) → Falls vs → sift (within limit) vs ≡ end (within limit) vs
    falling []       r       = refl
    falling (v ∷ vs) (f , r) = by (within limit v) (tested (price v) limit)
      where
      by : (d : Bool) → Means (price v) limit d → choose d (v ∷ sift (within limit) vs) (sift (within limit) vs) ≡ choose d (v ∷ vs) (end (within limit) vs)
      by true  l = cong (v ∷_) (all-in vs λ w i → ≤-trans (price w) (price v) limit (f w i) l)
      by false l = falling vs r

------------------------------------------------------------------------
-- Read from the other end, a price that never falls never rises.

backwards : {A : Set} → List A → List A
backwards []       = []
backwards (v ∷ vs) = backwards vs ++ (v ∷ [])

module _ {A : Set} (price : A → Nat) where

  private
    in-backwards : (v : A) (vs : List A) → v ∈ backwards vs → v ∈ vs
    in-backwards v (w ∷ vs) i = by (∈-++⁻ (backwards vs) i)
      where
      by : (v ∈ backwards vs) ⊎ (v ∈ (w ∷ [])) → v ∈ (w ∷ vs)
      by (inl j)        = inr (in-backwards v vs j)
      by (inr (inl e))  = inl e
      by (inr (inr ()))

    with-last : (vs : List A) (u : A) → Falls price vs → ((w : A) → w ∈ vs → price u ≤ price w) → Falls price (vs ++ (u ∷ []))
    with-last []       u r       h = (λ w ()) , tt
    with-last (v ∷ vs) u (f , r) h = first , with-last vs u r (λ w i → h w (inr i))
      where
      first : (w : A) → w ∈ (vs ++ (u ∷ [])) → price w ≤ price v
      first w i = by (∈-++⁻ vs i)
        where
        by : (w ∈ vs) ⊎ (w ∈ (u ∷ [])) → price w ≤ price v
        by (inl j)        = f w j
        by (inr (inl e))  = subst (λ z → price z ≤ price v) e (h v (inl refl))
        by (inr (inr ()))

  backwards-falls : (vs : List A) → Rises price vs → Falls price (backwards vs)
  backwards-falls []       r       = tt
  backwards-falls (v ∷ vs) (f , r) = with-last (backwards vs) v (backwards-falls vs r) λ w i → f w (in-backwards w vs i)
