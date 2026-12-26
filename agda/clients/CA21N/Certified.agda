{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21N, the check applied to generated programs, for numbers that are variables. A caller
-- says of each argument whether it can hold a choice. `Still` says no for all of them.
module CA21N.Certified where

open import Kics.Base
open import Kics.Runtime
open import Kics.Supplies using (Below)
open import Kics.Types
open import Kics.Examples using (one ; upToᴱ ; oneᴱ ; doubleᴱ ; +ᴱ)
open import Link.Places
open import Link.Read using (Lifted ; Inside ; insideᴺ)
open import Link.Translate
open import Link.Derive using (Certificates ; derive)
open import Meaning.Demand hiding (join)
open import Search.Programs using (numᴸ)
open import Translated using (+ᵗ ; doubleᵗ ; upToᵗ)
open import CA10F.Workload using (looseᴱ ; looseᴸ ; triangleᴱ ; independent ; full ; program ; tree ; firstᴸ ; secondᴸ)
open import CA10F.Linked using (looseᵗ ; triangleᵗ)
open import CA19L.Query using (first-number ; second-number)
open import CA21N.Origin
open import CA21N.Split
open import CA21N.Programs

------------------------------------------------------------------------
-- The translations. `derive` takes them from the source terms, and Agda checks them.

oneᵗ : TranslatesFor registered one
oneᵗ = derive [] registered one

known : Certificates
known = (quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote doubleᴱ , quote doubleᵗ) ∷ (quote oneᴱ , quote oneᵗ) ∷ []

wideᵗ : TranslatesFor registered wide
wideᵗ = derive known registered wide

besideᵗ : TranslatesFor registered beside
besideᵗ = derive known registered beside

capturedᵗ : TranslatesFor registered captured
capturedᵗ = derive ((quote besideᴱ , quote besideᵗ) ∷ known) registered captured

ignoringᵗ : TranslatesFor registered ignoring
ignoringᵗ = derive known registered ignoring

------------------------------------------------------------------------
-- A caller with numbers that hold no choice

Still : (Γ : Ctx) → Known Γ 0
Still ∅       = tt
Still (Γ ▸ τ) = Still Γ , tt

no-key-in : (n : Nat) (i : ID) → insideᴺ i (numᴸ n) → ⊥
no-key-in (suc n) i o = no-key-in n i o

one-number : {e : Exp (∅ ▸ nat) (nat ⊗ nat)} {f : Supply → Natᴸ → Pairᴸ} → Translates {∅ ▸ nat} e f → split 0 e (Still (∅ ▸ nat)) ≡ true
           → (s : Supply) (n : Nat) → Independent (f s (numᴸ n))
one-number t yes s n = certificate (t s) 0 tt (tt , tt) (tt , numᴸ n) tt (tt , λ i o → ⊥-elim (no-key-in n i o)) (λ i ()) yes

two-numbers : {e : Exp (∅ ▸ nat ▸ nat) (nat ⊗ nat)} {f : Supply → Natᴸ → Natᴸ → Pairᴸ} → Translates {∅ ▸ nat ▸ nat} e f → split 0 e (Still (∅ ▸ nat ▸ nat)) ≡ true
            → (s : Supply) (n m : Nat) → Independent (f s (numᴸ n) (numᴸ m))
two-numbers t yes s n m = certificate (t s) 0 tt ((tt , tt) , tt) ((tt , numᴸ n) , numᴸ m) tt
  ((tt , λ i o → ⊥-elim (no-key-in n i o)) , λ i o → ⊥-elim (no-key-in m i o)) (λ i ()) yes

-- Every key that such a program can choose on lies below the supply that it was given.
only-below : {τ : Ty} {e : Exp (∅ ▸ nat) τ} {f : Supply → Natᴸ → Lifted τ} → Translates {∅ ▸ nat} e f → (s : Supply) (n : Nat) (i : ID) → Inside τ i (f s (numᴸ n)) → Below s i
only-below {e = e} t s n i o = from (origin (t s) (tt , numᴸ n) i o)
  where
  from : Origin (loud e) (below s) (∅ ▸ nat) (uses e) (tt , numᴸ n) i → Below s i
  from (inl (_ , b))       = b
  from (inr (inl ()))
  from (inr (inr (_ , p))) = ⊥-elim (no-key-in n i p)

loose-below : (s : Supply) (n : Nat) (i : ID) → Inside (nat ⊗ nat) i (looseᴸ s (numᴸ n)) → Below s i
loose-below = only-below looseᵗ

loose-parts : (s : Supply) (n : Nat) → Independent (looseᴸ s (numᴸ n))
loose-parts = one-number looseᵗ refl

wide-parts : (s : Supply) (n m : Nat) → Independent (wideᴸ s (numᴸ n) (numᴸ m))
wide-parts = two-numbers wideᵗ refl

beside-parts : (s : Supply) (n : Nat) → Independent (besideᴸ s (numᴸ n))
beside-parts = one-number besideᵗ refl

ignoring-parts : (s : Supply) (n : Nat) → Independent (ignoringᴸ s (numᴸ n))
ignoring-parts = one-number ignoringᵗ refl

-- CA19L's two trees of `loose`, for every bound: the certificate has exactly these.
loose-trees : (n : Nat) → Separate (first-number n) (second-number n)
loose-trees n = no-key (loose-parts (left []) n)

------------------------------------------------------------------------
-- An argument that is open is a draw that the caller has met before. `beside` is refused then.

open-argument : Known (∅ ▸ nat) 1
open-argument = tt , (tt , true)

refusals : (split 0 triangleᴱ (Still (∅ ▸ nat)) ≡ false) × (split 1 besideᴱ open-argument ≡ false) × (split 0 capturedᴱ (Still (∅ ▸ nat)) ≡ false)
         × (split 1 looseᴱ open-argument ≡ false) × (split 0 either-pairᴱ (Still (∅ ▸ nat)) ≡ false) × (split 0 renamedᴱ (Still (∅ ▸ nat)) ≡ false)
refusals = refl , refl , refl , refl , refl , refl
