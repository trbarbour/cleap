{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31G, members that bring weights of their own. Their masses may be put together only if all give
-- the same weight to each thing that they share. That is decided here, and the answer carries its reason:
-- one weight for all, or a thing with two weights. Nothing combines on its own.
module CA31G.Combine where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; _≟_ ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA18H.Lists using (total ; total-same)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using (member?)
open import CA29D.Forest using (Family ; at ; Forest ; module Sums)
open import CA30D.Triples using (Plan ; module Corrected)
open import CA31G.Exact using (Every ; every-at ; module Same ; module Weighed)

private variable
  n : Nat

-- A member with its weights
record Weighted (A X : Set) : Set where
  constructor weighted
  field
    shape : X
    gives : A → Nat
open Weighted public

module Common {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a)) where

  Of : Set
  Of = Weighted A X

  Has : Of → A → Set
  Has x = Shows (shape x)

  -- What two have in common, with the weights of the first
  together : Of → Of → Of
  together (weighted x g) (weighted y _) = weighted (meet x y) g

  -- The mass of a member by its own weights
  own-mass : Of → Nat
  own-mass (weighted x g) = total g (fst (listed x))

  -- One weight for each thing, for all members that show it
  Fits : (A → Nat) → Of → Set
  Fits w x = (a : A) → Has x a → gives x a ≡ w a

  -- Two members show it, and give it different weights.
  Clash : Family Of n → Set
  Clash {n} xs = Σ (Var n) λ i → Σ (Var n) λ k → Σ A λ a → (Has (at xs i) a × Has (at xs k) a) × (gives (at xs i) a ≡ gives (at xs k) a → ⊥)

  -- With a clash there is no common weight, whatever one looks for.
  no-common : (xs : Family Of n) → Clash xs → (w : A → Nat) → Every (Fits w) xs → ⊥
  no-common xs (i , k , a , (p , q) , e) w h = e (trans (every-at xs h i a p) (sym (every-at xs h k a q)))

  -- The first thing of a list on which two weights differ
  differ : (f g : A → Nat) (as : List A) → ((a : A) → a ∈ as → f a ≡ g a) ⊎ Σ A (λ a → (a ∈ as) × (f a ≡ g a → ⊥))
  differ f g []       = inl λ _ ()
  differ f g (a ∷ as) = by (f a ≟ g a)
    where
    by : Dec (f a ≡ g a) → ((b : A) → b ∈ a ∷ as → f b ≡ g b) ⊎ Σ A (λ b → (b ∈ a ∷ as) × (f b ≡ g b → ⊥))
    by (no e)  = inr (a , inl refl , e)
    by (yes e) = later (differ f g as)
      where
      later : ((b : A) → b ∈ as → f b ≡ g b) ⊎ Σ A (λ b → (b ∈ as) × (f b ≡ g b → ⊥)) → ((b : A) → b ∈ a ∷ as → f b ≡ g b) ⊎ Σ A (λ b → (b ∈ a ∷ as) × (f b ≡ g b → ⊥))
      later (inl h)           = inl λ { b (inl r) → subst (λ b → f b ≡ g b) r e ; b (inr m) → h b m }
      later (inr (b , m , k)) = inr (b , inr m , k)

  -- The new member against each earlier one: only the things of what the two have in common are looked at.
  Agrees : Family Of n → Of → Set
  Agrees {n} xs x = (i : Var n) (a : A) → Has (at xs i) a → Has x a → gives (at xs i) a ≡ gives x a

  Against : Family Of n → Of → Set
  Against {n} xs x = Σ (Var n) λ i → Σ A λ a → (Has (at xs i) a × Has x a) × (gives (at xs i) a ≡ gives x a → ⊥)

  against : (xs : Family Of n) (x : Of) → Agrees xs x ⊎ Against xs x
  against {zero}  _        x = inl λ ()
  against {suc n} (xs , y) x = first (differ (gives y) (gives x) (fst both))
    where
    both = listed (meet (shape y) (shape x))
    earlier : ((a : A) → a ∈ fst both → gives y a ≡ gives x a) → Agrees xs x ⊎ Against xs x → Agrees (xs , y) x ⊎ Against (xs , y) x
    earlier e (inl h)           = inl λ { (inl _) a p q → e a (snd (snd (snd both) a) (snd (meet-exact (shape y) (shape x) a) (p , q))) ; (inr i) → h i }
    earlier e (inr (i , a , k)) = inr (inr i , a , k)
    first : ((a : A) → a ∈ fst both → gives y a ≡ gives x a) ⊎ Σ A (λ a → (a ∈ fst both) × (gives y a ≡ gives x a → ⊥)) → Agrees (xs , y) x ⊎ Against (xs , y) x
    first (inl e)           = earlier e (against xs x)
    first (inr (a , m , e)) = inr (inl tt , a , fst (meet-exact (shape y) (shape x) a) (fst (snd (snd both) a) m) , e)

  -- The newest member that shows a thing tells its weight. No member: 0
  weight-of : Family Of n → A → Nat
  weight-of {zero}  _        a = 0
  weight-of {suc n} (xs , x) a = by (member? d a (fst (listed (shape x))))
    where
    by : (a ∈ fst (listed (shape x))) ⊎ (a ∈ fst (listed (shape x)) → ⊥) → Nat
    by (inl _) = gives x a
    by (inr _) = weight-of xs a

  newest : (xs : Family Of n) (x : Of) → Fits (weight-of (xs , x)) x
  newest xs x a p with member? d a (fst (listed (shape x)))
  ... | inl _ = refl
  ... | inr k = ⊥-elim (k (snd (snd (snd (listed (shape x))) a) p))

  older-fits : (xs : Family Of n) (x : Of) → Agrees xs x → (i : Var n) → Fits (weight-of xs) (at xs i) → Fits (weight-of (xs , x)) (at xs i)
  older-fits xs x h i f a p with member? d a (fst (listed (shape x)))
  ... | inl m = h i a p (fst (snd (snd (listed (shape x))) a) m)
  ... | inr _ = f a p

  every-from : (P : Of → Set) (xs : Family Of n) → ((i : Var n) → P (at xs i)) → Every P xs
  every-from {zero}  P _        h = tt
  every-from {suc n} P (xs , x) h = every-from P xs (λ i → h (inr i)) , h (inl tt)

  -- One weight for all, or a thing that says why not
  combine : (xs : Family Of n) → Every (Fits (weight-of xs)) xs ⊎ Clash xs
  combine {zero}  _        = inl tt
  combine {suc n} (xs , x) = by (combine xs)
    where
    new : Every (Fits (weight-of xs)) xs → Agrees xs x ⊎ Against xs x → Every (Fits (weight-of (xs , x))) (xs , x) ⊎ Clash (xs , x)
    new h (inl g)               = inl (every-from _ xs (λ i → older-fits xs x g i (every-at xs h i)) , newest xs x)
    new h (inr (i , a , p , e)) = inr (inr i , inl tt , a , p , e)
    by : Every (Fits (weight-of xs)) xs ⊎ Clash xs → Every (Fits (weight-of (xs , x))) (xs , x) ⊎ Clash (xs , x)
    by (inl h)                   = new h (against xs x)
    by (inr (i , k , a , p , e)) = inr (inr i , inr k , a , p , e)

  -- By its own weights a member has the mass that the common ones give.
  own-right : (w : A → Nat) (x : Of) → Fits w x → own-mass x ≡ total w (fst (listed (shape x)))
  own-right w (weighted x g) h = total-same g w (fst (listed x)) λ a m → h a (fst (snd (snd (listed x)) a) m)

  -- The limits by the members' own weights are right for every common weight.
  module _ (w : A → Nat) where
    private
      has-both : (x y : Of) (a : A) → Has (together x y) a ⇔ (Has x a × Has y a)
      has-both x y = meet-exact (shape x) (shape y)

      kept : (x y : Of) → Fits w x → Fits w (together x y)
      kept x y h a p = h a (fst (fst (has-both x y a) p))

    module W = Weighed d Has (λ x → listed (shape x)) together has-both w
    private
      module S  = Sums together own-mass
      module S′ = Sums together W.mass
      module C  = Corrected together own-mass
      module C′ = Corrected together W.mass
      module E  = Same together own-mass W.mass (Fits w) kept (own-right w)

    own-limits : (xs : Family Of n) → Every (Fits w) xs → (us : List A) → Listing d (W.Some xs) us → (F : Forest n) (Q : Plan n)
               → (C.corrected Q xs ≤ total w us) × (total w us ≤ S.at-most F xs)
    own-limits xs h us U F Q = subst (_≤ total w us) (sym same-corrected) (fst (snd L)) , subst (total w us ≤_) (sym same-most) (snd (snd L))
      where
      L = W.mass-between xs us U F Q
      minus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a - b ≡ a′ - b′
      minus refl refl = refl
      plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
      plus refl refl = refl
      same-corrected : C.corrected Q xs ≡ C′.corrected Q xs
      same-corrected = minus (plus (E.singles-same xs h) (E.triples-same Q xs h)) (E.pairs-same xs h)
      same-most : S.at-most F xs ≡ S′.at-most F xs
      same-most = minus (E.singles-same xs h) (E.edges-same F xs h)
