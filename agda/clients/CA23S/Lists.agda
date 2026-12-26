{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23S, about lists: one list inside another in the same order, what this says of
-- lengths and of places, and that a list without repetition is no longer than one that has
-- all its members, whatever the orders.
module CA23S.Lists where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-suc)
open import CA15C.Finite using (Once ; size ; inl≢inr ; inr-same)
open import CA15D.Rows using (map)

private variable
  A B : Set

------------------------------------------------------------------------
-- Numbers

≤-step : (l m n : Nat) → l ≤ m → m ≤ n → l ≤ n
≤-step zero    m       n       p q = tt
≤-step (suc l) (suc m) (suc n) p q = ≤-step l m n p q

both-ways : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
both-ways zero    zero    p q = refl
both-ways (suc m) (suc n) p q = cong suc (both-ways m n p q)

not-below-itself : (n : Nat) → suc n ≤ n → ⊥
not-below-itself (suc n) p = not-below-itself n p

------------------------------------------------------------------------
-- The left list is the right one with some elements left out.

infix 4 _⊑_
data _⊑_ {A : Set} : List A → List A → Set where
  end  : [] ⊑ []
  skip : {x : A} {xs ys : List A} → xs ⊑ ys → xs ⊑ (x ∷ ys)
  keep : {x : A} {xs ys : List A} → xs ⊑ ys → (x ∷ xs) ⊑ (x ∷ ys)

none-of : (ys : List A) → [] ⊑ ys
none-of []       = end
none-of (y ∷ ys) = skip (none-of ys)

⊑-map : (f : A → B) {xs ys : List A} → xs ⊑ ys → map f xs ⊑ map f ys
⊑-map f end      = end
⊑-map f (skip h) = skip (⊑-map f h)
⊑-map f (keep h) = keep (⊑-map f h)

⊑-++ : {xs xs′ ys ys′ : List A} → xs ⊑ xs′ → ys ⊑ ys′ → (xs ++ ys) ⊑ (xs′ ++ ys′)
⊑-++ end      k = k
⊑-++ (skip h) k = skip (⊑-++ h k)
⊑-++ (keep h) k = keep (⊑-++ h k)

-- Lengths
shorter : {xs ys : List A} → xs ⊑ ys → size xs ≤ size ys
shorter end                          = tt
shorter {xs = xs} (skip {ys = ys} h) = ≤-suc (size xs) (size ys) (shorter h)
shorter (keep h)                     = shorter h

-- Equal lengths: then nothing was left out.
whole-list : {xs ys : List A} → xs ⊑ ys → size ys ≤ size xs → xs ≡ ys
whole-list end                            p = refl
whole-list {xs = xs} (skip {ys = ys} h)   p = ⊥-elim (not-below-itself (size ys) (≤-step (suc (size ys)) (size xs) (size ys) p (shorter h)))
whole-list (keep {x = x} h)               p = cong (x ∷_) (whole-list h p)

-- A member that was left out: then the list is shorter.
strictly : {xs ys : List A} {y : A} → xs ⊑ ys → y ∈ ys → (y ∈ xs → ⊥) → suc (size xs) ≤ size ys
strictly end                          ()      n
strictly (skip h)                     m       n = shorter h
strictly (keep h)                     (inl e) n = ⊥-elim (n (inl e))
strictly (keep h)                     (inr m) n = strictly h m λ i → n (inr i)

------------------------------------------------------------------------
-- Places. A place in the smaller list becomes one in the larger.

moved : {xs ys : List A} {y : A} → xs ⊑ ys → y ∈ xs → y ∈ ys
moved end      ()
moved (skip h) m       = inr (moved h m)
moved (keep h) (inl e) = inl e
moved (keep h) (inr m) = inr (moved h m)

place-of : (xs : List A) {y : A} → y ∈ xs → Nat
place-of (x ∷ xs) (inl _) = zero
place-of (x ∷ xs) (inr m) = suc (place-of xs m)

-- It never gets smaller, and two places keep their order.
place-grows : {xs ys : List A} {y : A} (h : xs ⊑ ys) (m : y ∈ xs) → place-of xs m ≤ place-of ys (moved h m)
place-grows end ()
place-grows {xs = xs} (skip {ys = ys} h) m = ≤-suc (place-of xs m) (place-of ys (moved h m)) (place-grows h m)
place-grows (keep h) (inl _)               = tt
place-grows (keep h) (inr m)               = place-grows h m

order-kept : {xs ys : List A} {y z : A} (h : xs ⊑ ys) (m : y ∈ xs) (l : z ∈ xs) → suc (place-of xs m) ≤ place-of xs l → suc (place-of ys (moved h m)) ≤ place-of ys (moved h l)
order-kept end      ()      l       p
order-kept (skip h) m       l       p = order-kept h m l p
order-kept (keep h) (inl _) (inl _) ()
order-kept (keep h) (inl _) (inr l) p = tt
order-kept (keep h) (inr m) (inl _) ()
order-kept (keep h) (inr m) (inr l) p = order-kept h m l p

------------------------------------------------------------------------
-- Any order: a list without repetition isn't longer than one that has all its members. For
-- each member one element is taken out of the other list.

private
  without : {a : A} (ys : List A) → a ∈ ys → List A
  without (y ∷ ys) (inl _) = ys
  without (y ∷ ys) (inr m) = y ∷ without ys m

  without-size : {a : A} (ys : List A) (m : a ∈ ys) → size ys ≡ suc (size (without ys m))
  without-size (y ∷ ys) (inl _) = refl
  without-size (y ∷ ys) (inr m) = cong suc (without-size ys m)

  still : {a b : A} (ys : List A) (m : a ∈ ys) → b ∈ ys → (b ≡ a → ⊥) → b ∈ without ys m
  still (y ∷ ys) (inl e) (inl f) n = ⊥-elim (n (trans (sym f) e))
  still (y ∷ ys) (inl e) (inr k) n = k
  still (y ∷ ys) (inr m) (inl f) n = inl f
  still (y ∷ ys) (inr m) (inr k) n = inr (still ys m k n)

no-longer : (xs ys : List A) → Once xs → ((a : A) → a ∈ xs → a ∈ ys) → size xs ≤ size ys
no-longer []       ys o f = tt
no-longer (x ∷ xs) ys o f = subst (suc (size xs) ≤_) (sym (without-size ys m))
  (no-longer xs (without ys m) (λ a p q → inr-same (o a (inr p) (inr q))) λ a k → still ys m (f a (inr k)) λ e → inl≢inr (o a (inl (sym e)) (inr k)))
  where m = f x (inl refl)
