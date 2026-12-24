{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9A, the one principle behind its three examples. Some objects of a kind are given, with the maps between them
-- that preserve what an interface names. If there is such a map between any two, and pointwise only one, then the maps
-- are mutually inverse, compose, and justify any faster route that preserves the same things.
--
-- `Preserves` is chosen by hand for each kind. Nothing here says that it is the right choice.
module CA9A.Canonical where

open import Kics.Base
open import Kics.Bag using (_≅_; iso; sym; trans)

record Canonical (Object : Set₁) (Carrier : Object → Set) : Set₁ where
  field
    Preserves : (P Q : Object) → (Carrier P → Carrier Q) → Set
    preserves-id : (P : Object) → Preserves P P (λ x → x)
    preserves-∘  : (P Q R : Object) {f : Carrier P → Carrier Q} {g : Carrier Q → Carrier R}
                 → Preserves P Q f → Preserves Q R g → Preserves P R (λ x → g (f x))

    compare   : (P Q : Object) → Carrier P → Carrier Q
    preserved : (P Q : Object) → Preserves P Q (compare P Q)
    unique    : (P Q : Object) {f g : Carrier P → Carrier Q}
              → Preserves P Q f → Preserves P Q g → (x : Carrier P) → f x ≡ g x

  -- A route written independently is the canonical one as soon as it preserves the structure.
  justify : (P Q : Object) (fast : Carrier P → Carrier Q)
          → Preserves P Q fast → (x : Carrier P) → fast x ≡ compare P Q x
  justify P Q fast p = unique P Q p (preserved P Q)

  identity : (P : Object) (x : Carrier P) → compare P P x ≡ x
  identity P x = sym (justify P P (λ x → x) (preserves-id P) x)

  -- The direct comparison is the one by way of any third object.
  composite : (P Q R : Object) (x : Carrier P) → compare Q R (compare P Q x) ≡ compare P R x
  composite P Q R = justify P R (λ x → compare Q R (compare P Q x))
    (preserves-∘ P Q R (preserved P Q) (preserved Q R))

  round-trip : (P Q : Object) (x : Carrier P) → compare Q P (compare P Q x) ≡ x
  round-trip P Q x = trans (composite P Q P x) (identity P x)

  comparison : (P Q : Object) → Carrier P ≅ Carrier Q
  comparison P Q = iso (compare P Q) (compare Q P) (round-trip P Q) (round-trip Q P)
