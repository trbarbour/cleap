{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26C, lists of visits: the same visits in another order, some of the visits, and
-- visits that never come twice.
module CA26C.Lists where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA15E.Sound using (Each; each-++)

private variable
  A B : Set

map : (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

length : List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f []       ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

map-map : {C : Set} (f : B → C) (g : A → B) (h : A → C) → ((x : A) → f (g x) ≡ h x) → (xs : List A) → map f (map g xs) ≡ map h xs
map-map f g h e []       = refl
map-map f g h e (x ∷ xs) = trans (cong (f (g x) ∷_) (map-map f g h e xs)) (cong (_∷ map h xs) (e x))

length-map : (f : A → B) (xs : List A) → length (map f xs) ≡ length xs
length-map f []       = refl
length-map f (x ∷ xs) = cong suc (length-map f xs)

length-++ : (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-nil : (xs : List A) → xs ++ [] ≡ xs
++-nil []       = refl
++-nil (x ∷ xs) = cong (x ∷_) (++-nil xs)

------------------------------------------------------------------------
-- The same list in another order

infix 4 _~_
data _~_ {A : Set} : List A → List A → Set where
  done   : [] ~ []
  keep   : {x : A} {xs ys : List A} → xs ~ ys → (x ∷ xs) ~ (x ∷ ys)
  swap   : {x y : A} {xs : List A} → (x ∷ y ∷ xs) ~ (y ∷ x ∷ xs)
  _then_ : {xs ys zs : List A} → xs ~ ys → ys ~ zs → xs ~ zs
infixl 5 _then_

same : (xs : List A) → xs ~ xs
same []       = done
same (_ ∷ xs) = keep (same xs)

equal-so : {xs ys : List A} → xs ≡ ys → xs ~ ys
equal-so {xs = xs} refl = same xs

beside-~ : {xs ys us ws : List A} → xs ~ ys → us ~ ws → (xs ++ us) ~ (ys ++ ws)
beside-~ {us = us} {ws} p q = left-~ p us then right-~ _ q
  where
  left-~ : {xs ys : List _} → xs ~ ys → (us : List _) → (xs ++ us) ~ (ys ++ us)
  left-~ done       us = same us
  left-~ (keep p)   us = keep (left-~ p us)
  left-~ swap       us = swap
  left-~ (p then q) us = left-~ p us then left-~ q us
  right-~ : (xs : List _) {us ws : List _} → us ~ ws → (xs ++ us) ~ (xs ++ ws)
  right-~ []       q = q
  right-~ (x ∷ xs) q = keep (right-~ xs q)

private
  to-front : (x : A) (xs ys : List A) → (xs ++ (x ∷ ys)) ~ (x ∷ (xs ++ ys))
  to-front x []       ys = same (x ∷ ys)
  to-front x (z ∷ xs) ys = keep (to-front x xs ys) then swap

  change-over : (xs ys zs : List A) → (xs ++ (ys ++ zs)) ~ (ys ++ (xs ++ zs))
  change-over []       ys zs = same (ys ++ zs)
  change-over (x ∷ xs) ys zs = keep (change-over xs ys zs) then flip (to-front x ys (xs ++ zs))
    where
    flip : {xs ys : List _} → xs ~ ys → ys ~ xs
    flip done       = done
    flip (keep p)   = keep (flip p)
    flip swap       = swap
    flip (p then q) = flip q then flip p

-- Two halves, each with a part of its own
regroup : (as bs cs ds : List A) → ((as ++ bs) ++ (cs ++ ds)) ~ ((as ++ cs) ++ (bs ++ ds))
regroup as bs cs ds = equal-so (++-assoc as bs (cs ++ ds)) then beside-~ (same as) (change-over bs cs ds) then equal-so (sym (++-assoc as cs (bs ++ ds)))

map-~ : (f : A → B) {xs ys : List A} → xs ~ ys → map f xs ~ map f ys
map-~ f done       = done
map-~ f (keep p)   = keep (map-~ f p)
map-~ f swap       = swap
map-~ f (p then q) = map-~ f p then map-~ f q

length-~ : {xs ys : List A} → xs ~ ys → length xs ≡ length ys
length-~ done       = refl
length-~ (keep p)   = cong suc (length-~ p)
length-~ swap       = refl
length-~ (p then q) = trans (length-~ p) (length-~ q)

------------------------------------------------------------------------
-- Some of a list, in its order

infix 4 _⊆_
data _⊆_ {A : Set} : List A → List A → Set where
  none : [] ⊆ []
  skip : {x : A} {xs ys : List A} → xs ⊆ ys → xs ⊆ (x ∷ ys)
  take : {x : A} {xs ys : List A} → xs ⊆ ys → (x ∷ xs) ⊆ (x ∷ ys)

all-of : (xs : List A) → xs ⊆ xs
all-of []       = none
all-of (_ ∷ xs) = take (all-of xs)

nothing-of : (xs : List A) → [] ⊆ xs
nothing-of []       = none
nothing-of (_ ∷ xs) = skip (nothing-of xs)

beside-⊆ : {xs ys us ws : List A} → xs ⊆ ys → us ⊆ ws → (xs ++ us) ⊆ (ys ++ ws)
beside-⊆ none     q = q
beside-⊆ (skip p) q = skip (beside-⊆ p q)
beside-⊆ (take p) q = take (beside-⊆ p q)

private
  ≤-up : (a b : Nat) → a ≤ b → a ≤ suc b
  ≤-up zero    b       p = tt
  ≤-up (suc a) (suc b) p = ≤-up a b p
  ≤-up (suc a) zero    ()

length-⊆ : {xs ys : List A} → xs ⊆ ys → length xs ≤ length ys
length-⊆ none                          = tt
length-⊆ (skip {xs = xs} {ys = ys} p) = ≤-up (length xs) (length ys) (length-⊆ p)
length-⊆ (take p)                      = length-⊆ p

------------------------------------------------------------------------
-- No element twice

Unique : List A → Set
Unique []       = ⊤
Unique (x ∷ xs) = Each (λ y → x ≡ y → ⊥) xs × Unique xs

private
  each-⊆ : {P : A → Set} {xs ys : List A} → xs ⊆ ys → Each P ys → Each P xs
  each-⊆ none     h       = tt
  each-⊆ (skip p) (_ , h) = each-⊆ p h
  each-⊆ (take p) (x , h) = x , each-⊆ p h

  each-~ : {P : A → Set} {xs ys : List A} → xs ~ ys → Each P xs → Each P ys
  each-~ done       h           = tt
  each-~ (keep p)   (x , h)     = x , each-~ p h
  each-~ swap       (x , y , h) = y , x , h
  each-~ (p then q) h           = each-~ q (each-~ p h)

unique-⊆ : {xs ys : List A} → xs ⊆ ys → Unique ys → Unique xs
unique-⊆ none     u       = tt
unique-⊆ (skip p) (_ , u) = unique-⊆ p u
unique-⊆ (take p) (h , u) = each-⊆ p h , unique-⊆ p u

unique-~ : {xs ys : List A} → xs ~ ys → Unique xs → Unique ys
unique-~ done       u                         = tt
unique-~ (keep p)   (h , u)                   = each-~ p h , unique-~ p u
unique-~ swap       ((d , h) , (g , u))       = ((λ e → d (sym e)) , g) , (h , u)
unique-~ (p then q) u                         = unique-~ q (unique-~ p u)

flip-~ : {xs ys : List A} → xs ~ ys → ys ~ xs
flip-~ done       = done
flip-~ (keep p)   = keep (flip-~ p)
flip-~ swap       = swap
flip-~ (p then q) = flip-~ q then flip-~ p

unique-map : (f : A → B) → ((x y : A) → f x ≡ f y → x ≡ y) → (xs : List A) → Unique xs → Unique (map f xs)
unique-map f inj []       u       = tt
unique-map f inj (x ∷ xs) (h , u) = apart xs h , unique-map f inj xs u
  where
  apart : (ys : List _) → Each (λ y → x ≡ y → ⊥) ys → Each (λ y → f x ≡ y → ⊥) (map f ys)
  apart []       _       = tt
  apart (y ∷ ys) (n , h) = (λ e → n (inj x y e)) , apart ys h

unique-++ : (xs ys : List A) → Unique xs → Unique ys → Each (λ x → Each (λ y → x ≡ y → ⊥) ys) xs → Unique (xs ++ ys)
unique-++ []       ys u       w _       = w
unique-++ (x ∷ xs) ys (h , u) w (a , b) = each-++ xs h a , unique-++ xs ys u w b
