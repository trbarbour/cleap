{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. What another enumeration of the same keys changes in a normal form,
-- and one thing that it leaves alone besides the lookups: the number of entries.
module CA9B.Enumerations where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Stores
open import CA9B.Clients using (sym; _then_)
open import CA9B.Normal

length : {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

------------------------------------------------------------------------
-- The list changes

both : Bindings Key Nat
both = (x , 1) ∷ (y , 2) ∷ []

x-form : normal _≟_ x-first both ≡ (x , 1) ∷ (y , 2) ∷ []
x-form = refl

y-form : normal _≟_ y-first both ≡ (y , 2) ∷ (x , 1) ∷ []
y-form = refl

forms-differ : normal _≟_ x-first both ≡ normal _≟_ y-first both → ⊥
forms-differ ()

-- The invariant belongs to its enumeration.
not-in-the-other : IsNormal _≟_ y-first (normal _≟_ x-first both) → ⊥
not-in-the-other (inl (() , _))
not-in-the-other (inr (inl (_ , ())))
not-in-the-other (inr (inr ()))

------------------------------------------------------------------------
-- The number of entries doesn't

infix 4 _≤_
_≤_ : Nat → Nat → Set
zero  ≤ _     = ⊤
suc _ ≤ zero  = ⊥
suc m ≤ suc n = m ≤ n

antisym : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
antisym zero    zero    _ _ = refl
antisym (suc m) (suc n) p q rewrite antisym m n p q = refl

module _ {K V : Set} (t : Table K V) where

  size : List K → Nat
  size ks = length (entries ks t)

  without : {k : K} (ks : List K) → k ∈ ks → List K
  without (_ ∷ ks) (inl _) = ks
  without (j ∷ ks) (inr m) = j ∷ without ks m

  still-there : {k j : K} (ks : List K) (m : k ∈ ks) → j ∈ ks → (j ≡ k → ⊥) → j ∈ without ks m
  still-there (_ ∷ ks) (inl refl) (inl refl) j≢k = ⊥-elim (j≢k refl)
  still-there (_ ∷ ks) (inl _)    (inr j∈)   j≢k = j∈
  still-there (_ ∷ ks) (inr m)    (inl p)    j≢k = inl p
  still-there (_ ∷ ks) (inr m)    (inr j∈)   j≢k = inr (still-there ks m j∈ j≢k)

  size-without : {k : K} (ks : List K) (m : k ∈ ks) → size ks ≡ size (k ∷ without ks m)
  size-without     (_ ∷ ks) (inl refl) = refl
  size-without {k} (j ∷ ks) (inr m) with t j | t k | size-without ks m
  ... | nothing | nothing | p = p
  ... | nothing | just _  | p = p
  ... | just _  | nothing | p rewrite p = refl
  ... | just _  | just _  | p rewrite p = refl

  grow : (k : K) {ks js : List K} → size ks ≤ size js → size (k ∷ ks) ≤ size (k ∷ js)
  grow k p with t k
  ... | nothing = p
  ... | just _  = p

  size-≤ : (ks js : List K) → Distinct ks → ((k : K) → k ∈ ks → k ∈ js) → size ks ≤ size js
  size-≤ []       js _         _   = tt
  size-≤ (k ∷ ks) js (k∉ , ds) sub rewrite size-without js (sub k (inl refl)) =
    grow k {ks} {without js (sub k (inl refl))}
      (size-≤ ks _ ds λ j j∈ → still-there js (sub k (inl refl)) (sub j (inr j∈)) λ { refl → k∉ j∈ })

  same-size : (e e' : Enumeration K) → size (Enumeration.keys e) ≡ size (Enumeration.keys e')
  same-size e e' = antisym _ _ (size-≤ E.keys E'.keys E.distinct (λ k _ → E'.covers k))
                               (size-≤ E'.keys E.keys E'.distinct (λ k _ → E.covers k))
    where module E = Enumeration e
          module E' = Enumeration e'
