{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9A, part 2. A comparison of products that composes, and what is lost when a representation holds more than its
-- projections show.
module CA9A.Products where

open import Kics.Base
open import Kics.Bag using (_≅_; iso; sym; trans; cong)
open import CA9A.Canonical

-- A product, by what its clients may do. The context `X` is arbitrary; uniqueness is pointwise.
record Product (A B : Set) : Set₁ where
  field
    Carrier : Set
    p₁ : Carrier → A
    p₂ : Carrier → B
    pair  : {X : Set} → (X → A) → (X → B) → X → Carrier
    pair₁ : {X : Set} (f : X → A) (g : X → B) (x : X) → p₁ (pair f g x) ≡ f x
    pair₂ : {X : Set} (f : X → A) (g : X → B) (x : X) → p₂ (pair f g x) ≡ g x
    only  : {X : Set} (f : X → A) (g : X → B) (h : X → Carrier)
          → ((x : X) → p₁ (h x) ≡ f x) → ((x : X) → p₂ (h x) ≡ g x) → (x : X) → h x ≡ pair f g x
open Product

PreservesProjections : {A B : Set} (P Q : Product A B) → (Carrier P → Carrier Q) → Set
PreservesProjections P Q f = ((x : Carrier P) → p₁ Q (f x) ≡ p₁ P x) × ((x : Carrier P) → p₂ Q (f x) ≡ p₂ P x)

products : (A B : Set) → Canonical (Product A B) Carrier
products A B = record
  { Preserves    = PreservesProjections
  ; preserves-id = λ P → (λ _ → refl) , (λ _ → refl)
  ; preserves-∘  = λ P Q R {f} {g} p q →
      (λ x → trans (fst q (f x)) (fst p x)) , (λ x → trans (snd q (f x)) (snd p x))
  ; compare      = λ P Q → pair Q (p₁ P) (p₂ P)
  ; preserved    = λ P Q → pair₁ Q (p₁ P) (p₂ P) , pair₂ Q (p₁ P) (p₂ P)
  ; unique       = λ P Q {f} {g} p q x →
      trans (only Q (p₁ P) (p₂ P) f (fst p) (snd p) x) (sym (only Q (p₁ P) (p₂ P) g (fst q) (snd q) x))
  }

module _ {A B : Set} where
  open Canonical (products A B) public using () renaming
    (compare to repair; justify to repair-justify; identity to repair-identity; composite to repair-composite;
     round-trip to repair-round-trip; comparison to repairing)

module _ {A B X : Set} where
  -- Pairing commutes with a change of context, and comparing after pairing is pairing in the other product.
  pair-context : (P : Product A B) (f : X → A) (g : X → B) {Y : Set} (u : Y → X) (y : Y)
               → pair P f g (u y) ≡ pair P (λ y → f (u y)) (λ y → g (u y)) y
  pair-context P f g u = only P _ _ (λ y → pair P f g (u y)) (λ y → pair₁ P f g (u y)) (λ y → pair₂ P f g (u y))

  repair-pair : (P Q : Product A B) (f : X → A) (g : X → B) (x : X) → repair P Q (pair P f g x) ≡ pair Q f g x
  repair-pair P Q f g = only Q f g (λ x → repair P Q (pair P f g x))
    (λ x → trans (pair₁ Q (p₁ P) (p₂ P) (pair P f g x)) (pair₁ P f g x))
    (λ x → trans (pair₂ Q (p₁ P) (p₂ P) (pair P f g x)) (pair₂ P f g x))

------------------------------------------------------------------------
-- Three implementations

record Entry (A B : Set) : Set where
  constructor entry
  field first : A
        second : B
open Entry public

data Reversed (A B : Set) : Set where
  stored : B → A → Reversed A B       -- the second component comes first

front : {A B : Set} → Reversed A B → A
front (stored b a) = a

back : {A B : Set} → Reversed A B → B
back (stored b a) = b

entries : (A B : Set) → Product A B
entries A B = record
  { Carrier = Entry A B ; p₁ = first ; p₂ = second ; pair = λ f g x → entry (f x) (g x)
  ; pair₁ = λ _ _ _ → refl ; pair₂ = λ _ _ _ → refl
  ; only = λ f g h p q x → both (p x) (q x) }
  where
  both : {e : Entry A B} {a : A} {b : B} → first e ≡ a → second e ≡ b → e ≡ entry a b
  both refl refl = refl

reversed : (A B : Set) → Product A B
reversed A B = record
  { Carrier = Reversed A B ; p₁ = front ; p₂ = back ; pair = λ f g x → stored (g x) (f x)
  ; pair₁ = λ _ _ _ → refl ; pair₂ = λ _ _ _ → refl
  ; only = λ f g h p q x → both (h x) (p x) (q x) }
  where
  both : (r : Reversed A B) {a : A} {b : B} → front r ≡ a → back r ≡ b → r ≡ stored b a
  both (stored b a) refl refl = refl

sigmas : (A B : Set) → Product A B
sigmas A B = record
  { Carrier = A × B ; p₁ = fst ; p₂ = snd ; pair = λ f g x → f x , g x
  ; pair₁ = λ _ _ _ → refl ; pair₂ = λ _ _ _ → refl
  ; only = λ f g h p q x → both (p x) (q x) }
  where
  both : {e : A × B} {a : A} {b : B} → fst e ≡ a → snd e ≡ b → e ≡ (a , b)
  both refl refl = refl

three-agree : {A B : Set} (e : Entry A B)
            → repair (reversed A B) (sigmas A B) (repair (entries A B) (reversed A B) e) ≡ repair (entries A B) (sigmas A B) e
three-agree {A} {B} = repair-composite (entries A B) (reversed A B) (sigmas A B)

-- A fast path, written without the derived one and checked by its projections alone.
reverse : {A B : Set} → Entry A B → Reversed A B
reverse (entry a b) = stored b a

reverse-derived : {A B : Set} (e : Entry A B) → reverse e ≡ repair (entries A B) (reversed A B) e
reverse-derived {A} {B} = repair-justify (entries A B) (reversed A B) reverse ((λ _ → refl) , (λ _ → refl))

------------------------------------------------------------------------
-- With fields of one type a swap has the right type and an inverse, and is wrong on unequal fields.

swapped : {A : Set} → Entry A A → Reversed A A
swapped (entry a b) = stored a b

swapped-invertible : {A : Set} → Entry A A ≅ Reversed A A
swapped-invertible = iso swapped (λ { (stored a b) → entry a b }) (λ _ → refl) (λ { (stored a b) → refl })

swapped-equal-fields : {A : Set} (a : A) → swapped (entry a a) ≡ repair (entries A A) (reversed A A) (entry a a)
swapped-equal-fields a = refl

swapped-only-equal : {A : Set} (a b : A) → front (swapped (entry a b)) ≡ a → a ≡ b
swapped-only-equal a b p = sym p

swapped-fails : PreservesProjections (entries Nat Nat) (reversed Nat Nat) swapped → ⊥
swapped-fails (p , _) with p (entry 0 1)
... | ()

------------------------------------------------------------------------
-- A cache that no projection shows. Everything but uniqueness of maps INTO it survives.

data Cached (A B : Set) : Set where
  cached : Bool → A → B → Cached A B

module _ {A B : Set} where
  cached₁ : Cached A B → A
  cached₁ (cached _ a b) = a

  cached₂ : Cached A B → B
  cached₂ (cached _ a b) = b

  fill : Bool → {X : Set} → (X → A) → (X → B) → X → Cached A B
  fill c f g x = cached c (f x) (g x)

  -- Pairing exists, for either value of the cache, with both projection equations.
  fill₁ : (c : Bool) {X : Set} (f : X → A) (g : X → B) (x : X) → cached₁ (fill c f g x) ≡ f x
  fill₁ c f g x = refl

  fill₂ : (c : Bool) {X : Set} (f : X → A) (g : X → B) (x : X) → cached₂ (fill c f g x) ≡ g x
  fill₂ c f g x = refl

  fills-differ : (e : Entry A B) → fill true first second e ≡ fill false first second e → ⊥
  fills-differ e ()

  -- Exactly the field `only` is lost: whatever pairing is chosen, it is refuted wherever there is a pair at all.
  Only : ({X : Set} → (X → A) → (X → B) → X → Cached A B) → Set₁
  Only pairing = {X : Set} (f : X → A) (g : X → B) (h : X → Cached A B)
               → ((x : X) → cached₁ (h x) ≡ f x) → ((x : X) → cached₂ (h x) ≡ g x) → (x : X) → h x ≡ pairing f g x

  no-only : Entry A B → (pairing : {X : Set} → (X → A) → (X → B) → X → Cached A B) → Only pairing → ⊥
  no-only e pairing only = fills-differ e (trans
    (only first second (fill true  first second) (λ _ → refl) (λ _ → refl) e)
    (sym (only first second (fill false first second) (λ _ → refl) (λ _ → refl) e)))

  -- Into a real product the comparison is still unique, and dropping the cache undoes filling it.
  drop-unique : (Q : Product A B) (h : Cached A B → Carrier Q)
              → ((x : Cached A B) → p₁ Q (h x) ≡ cached₁ x) → ((x : Cached A B) → p₂ Q (h x) ≡ cached₂ x)
              → (x : Cached A B) → h x ≡ pair Q cached₁ cached₂ x
  drop-unique Q = only Q cached₁ cached₂

  drop : Cached A B → Entry A B
  drop = pair (entries A B) cached₁ cached₂

  drop-fill : (c : Bool) (e : Entry A B) → drop (fill c first second e) ≡ e
  drop-fill c e = refl

  -- The other round trip holds for the projections, and not for the cache.
  fill-drop₁ : (c : Bool) (x : Cached A B) → cached₁ (fill c first second (drop x)) ≡ cached₁ x
  fill-drop₁ c x = refl

  fill-drop₂ : (c : Bool) (x : Cached A B) → cached₂ (fill c first second (drop x)) ≡ cached₂ x
  fill-drop₂ c x = refl

  no-encoder : Entry A B → (enc : Entry A B → Cached A B) → ((x : Cached A B) → enc (drop x) ≡ x) → ⊥
  no-encoder (entry a b) enc back = distinct (trans (sym (back (cached true a b))) (back (cached false a b)))
    where
    distinct : cached true a b ≡ cached false a b → ⊥
    distinct ()
