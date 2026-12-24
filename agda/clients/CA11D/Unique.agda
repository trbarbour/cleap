{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11D, the one lemma that all squares of this step use. It speaks of no search,
-- no list and no certificate: two maps into one target, whose positions are told apart
-- by what they are read as, are the same map if they are read alike.
module CA11D.Unique where

open import Kics.Base
open import Kics.Bag

Injective : {Y D : Set} → (Y → D) → Set
Injective {Y} read = (y y′ : Y) → read y ≡ read y′ → y ≡ y′

-- Two maps with one reading, at every point. Not an equation between functions.
Alike Same : {X Y : Set} {D : Set} → (Y → D) → (X → Y) → (X → Y) → Set
Alike {X} read f g = (x : X) → read (f x) ≡ read (g x)
Same  {X} read f g = (x : X) → f x ≡ g x

only-one : {X Y D : Set} (read : Y → D) → Injective read → (f g : X → Y) → Alike read f g → Same read f g
only-one read inj f g alike x = inj (f x) (g x) (alike x)

-- Injectivity is all that is used, and no less would do: a target for which maps from a
-- single point are determined has an injective reader.
no-less : {Y D : Set} (read : Y → D) → ((f g : ⊤ → Y) → Alike read f g → Same read f g) → Injective read
no-less read unique y y′ e = unique (λ _ → y) (λ _ → y′) (λ _ → e) tt

-- What happens when the readings are given by labels of the source: two maps, each of
-- which keeps a label of its own, meet at a point exactly if the two labels there are equal.
module _ {X Y D : Set} (read : Y → D) (label label′ : X → D) (f g : X → Y)
         (keeps : (x : X) → read (f x) ≡ label x) (keeps′ : (x : X) → read (g x) ≡ label′ x) where

  meet : Injective read → (x : X) → label x ≡ label′ x → f x ≡ g x
  meet inj x e = inj (f x) (g x) (trans (keeps x) (trans e (sym (keeps′ x))))

  met : (x : X) → f x ≡ g x → label x ≡ label′ x
  met x e = trans (sym (keeps x)) (trans (cong read e) (keeps′ x))
