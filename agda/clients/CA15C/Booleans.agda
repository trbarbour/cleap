{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15C: the space of finitely many Boolean unknowns, for any constraints. The
-- first instance has the bindings, equalities and disequalities of CA13H, and the
-- second adds a disjunction.
module CA15C.Booleans where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no; sym; trans)
open import CA13H.Language
open import CA15C.Signature

bits : (Con : Nat → Set) → ((n : Nat) → Val n → Con n → Set) → Space
bits Con Sat = record
  { Cxt = Nat ; Elem = Bool ; Val = Val ; Con = Con ; Sat = Sat
  ; _▹ = suc ; add = λ n ρ b → ρ , b ; restrict = λ n → fst ; restrict-add = λ n ρ b → refl }

------------------------------------------------------------------------
-- The constraints of CA13H

Atoms : Space
Atoms = bits Atom Sat

private
  same : (a b : Bool) → Dec (a ≡ b)
  same true  true  = yes refl
  same false false = yes refl
  same true  false = no λ ()
  same false true  = no λ ()

  negation : {A : Set} → Dec A → Dec (A → ⊥)
  negation (yes a) = no λ n → n a
  negation (no n)  = yes n

  other : Bool → Bool
  other true  = false
  other false = true

  other-law : (a b : Bool) → (a ≡ other b) ⇔ (a ≡ b → ⊥)
  other-law true  true  = (λ ()) , λ n → ⊥-elim (n refl)
  other-law true  false = (λ _ ()) , λ _ → refl
  other-law false true  = (λ _ ()) , λ _ → refl
  other-law false false = (λ ()) , λ n → ⊥-elim (n refl)

sat? : (n : Nat) (ρ : Val n) (c : Atom n) → Dec (Sat n ρ c)
sat? n ρ (x is b) = same (look n ρ x) b
sat? n ρ (x ≐ y)  = same (look n ρ x) (look n ρ y)
sat? n ρ (x ≢ y)  = negation (same (look n ρ x) (look n ρ y))

complement : Complement Atoms
complement = record { against = opposite ; against-law = law ; decide = sat? }
  where
  opposite : (n : Nat) → Atom n → Atom n
  opposite n (x is b) = x is other b
  opposite n (x ≐ y)  = x ≢ y
  opposite n (x ≢ y)  = x ≐ y
  law : (n : Nat) (ρ : Val n) (c : Atom n) → Sat n ρ (opposite n c) ⇔ (Sat n ρ c → ⊥)
  law n ρ (x is b) = other-law (look n ρ x) b
  law n ρ (x ≐ y)  = (λ s → s) , λ s → s
  law n ρ (x ≢ y)  = (λ e n → n e) , back (same (look n ρ x) (look n ρ y))
    where
    back : {A : Set} → Dec A → ((A → ⊥) → ⊥) → A
    back (yes a) _ = a
    back (no n)  h = ⊥-elim (h n)

------------------------------------------------------------------------
-- With one more: at least one of the two is true

data Wider (n : Nat) : Set where
  atom    : Atom n → Wider n
  _or-is_ : Var n → Var n → Wider n

WiderSat : (n : Nat) → Val n → Wider n → Set
WiderSat n ρ (atom c)    = Sat n ρ c
WiderSat n ρ (x or-is y) = (look n ρ x ≡ true) ⊎ (look n ρ y ≡ true)

WithOr : Space
WithOr = bits Wider WiderSat

wider? : (n : Nat) (ρ : Val n) (c : Wider n) → Dec (WiderSat n ρ c)
wider? n ρ (atom c)    = sat? n ρ c
wider? n ρ (x or-is y) = either (same (look n ρ x) true) (same (look n ρ y) true)
  where
  either : {A B : Set} → Dec A → Dec B → Dec (A ⊎ B)
  either (yes a) _       = yes (inl a)
  either (no _)  (yes b) = yes (inr b)
  either (no m)  (no n)  = no λ { (inl a) → m a ; (inr b) → n b }
