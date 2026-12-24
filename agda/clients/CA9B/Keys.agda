{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. Keys: a decidable equality, and a complete enumeration without
-- duplicates. The two are apart, since only some of the results need the second.
module CA9B.Keys where

open import Kics.Base

data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : (A → ⊥) → Dec A

Decides : Set → Set
Decides K = (j k : K) → Dec (j ≡ k)

-- Branch on a decision. All stores compare keys with this alone.
pick : {A B : Set} → Dec A → B → B → B
pick (yes _) t e = t
pick (no _)  t e = e

Distinct : {K : Set} → List K → Set
Distinct []       = ⊤
Distinct (k ∷ ks) = (k ∈ ks → ⊥) × Distinct ks

record Enumeration (K : Set) : Set where
  field
    keys     : List K
    covers   : (k : K) → k ∈ keys
    distinct : Distinct keys

------------------------------------------------------------------------
-- Two keys, with their two enumerations

data Key : Set where
  x y : Key

_≟_ : Decides Key
x ≟ x = yes refl
x ≟ y = no λ ()
y ≟ x = no λ ()
y ≟ y = yes refl

x-first y-first : Enumeration Key
x-first = record
  { keys     = x ∷ y ∷ []
  ; covers   = λ { x → inl refl ; y → inr (inl refl) }
  ; distinct = (λ { (inl ()) ; (inr ()) }) , (λ ()) , tt
  }
y-first = record
  { keys     = y ∷ x ∷ []
  ; covers   = λ { y → inl refl ; x → inr (inl refl) }
  ; distinct = (λ { (inl ()) ; (inr ()) }) , (λ ()) , tt
  }
