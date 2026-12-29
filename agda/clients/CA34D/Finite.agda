{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34D: finite sets that are as simple as can be. An element is a tag and a number. A set says for
-- each tag how many numbers it has, and these are the first ones. So two sets share for each tag the smaller
-- number of the two, and the size of a set is a sum. Elements can be compared, and the elements of a set can
-- be listed. That is all the theorems about families of blocks ask for.
module CA34D.Finite where

open import Kics.Base
open import Kics.Bag using (Dec ; yes ; no ; Discrete ; unique ; _≟_ ; subst ; sym ; trans ; cong)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA13D.Arithmetic using (smaller ; smaller-fits ; smaller-greatest ; never ; splits ; +-zero)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (Once ; size ; inl≢inr ; inr-same)
open import CA15D.Rows using (map)
open import CA28P.Lists using (Listing ; united ; either-and-both ; as-long)
open import CA29D.Forest using (Family ; at)

private variable
  n : Nat

Element Sizes : Nat → Set
Element n = Var n × Nat
Sizes     = Family Nat

Has : Sizes n → Element n → Set
Has x (tag , i) = suc i ≤ at x tag

shared : Sizes n → Sizes n → Sizes n
shared {zero}  _        _        = tt
shared {suc n} (xs , k) (ys , l) = shared xs ys , smaller k l

-- The newest tag first, so that a tag without elements leaves no trace in the sum
number : Sizes n → Nat
number {zero}  _        = 0
number {suc n} (xs , k) = k + number xs

------------------------------------------------------------------------
-- 1. What two sets share

at-shared : (x y : Sizes n) (tag : Var n) → at (shared x y) tag ≡ smaller (at x tag) (at y tag)
at-shared {suc n} (xs , k) (ys , l) (inl _) = refl
at-shared {suc n} (xs , k) (ys , l) (inr i) = at-shared xs ys i

shared-exact : (x y : Sizes n) (a : Element n) → Has (shared x y) a ⇔ (Has x a × Has y a)
shared-exact x y (tag , i) = (λ p → smaller-fits (at x tag) (at y tag) (suc i) (subst (suc i ≤_) (at-shared x y tag) p))
                           , λ (p , q) → subst (suc i ≤_) (sym (at-shared x y tag)) (smaller-greatest (at x tag) (at y tag) (suc i) p q)

------------------------------------------------------------------------
-- 2. Elements can be compared.

tag-discrete : (n : Nat) → Discrete (Var n)
tag-discrete (suc n) (inl _) (inl _) = yes refl
tag-discrete (suc n) (inl _) (inr _) = no λ e → inl≢inr e
tag-discrete (suc n) (inr _) (inl _) = no λ e → inl≢inr (sym e)
tag-discrete (suc n) (inr i) (inr j) = by (tag-discrete n i j)
  where
  by : Dec (i ≡ j) → Dec (_≡_ {A = Var (suc n)} (inr i) (inr j))
  by (yes e) = yes (cong inr e)
  by (no m)  = no λ e → m (inr-same e)

element-discrete : (n : Nat) → Discrete (Element n)
element-discrete n (s , i) (t , j) = by (tag-discrete n s t) (i ≟ j)
  where
  by : Dec (s ≡ t) → Dec (i ≡ j) → Dec (_≡_ {A = Element n} (s , i) (t , j))
  by (yes refl) (yes refl) = yes refl
  by (yes _)    (no m)     = no λ e → m (cong (λ (a : Element n) → snd a) e)
  by (no m)     _          = no λ e → m (cong (λ (a : Element n) → fst a) e)

------------------------------------------------------------------------
-- 3. The elements of a set, each once, and their number

private
  from-map : {A B : Set} (f : A → B) (xs : List A) {b : B} → b ∈ map f xs → Σ A λ a → (a ∈ xs) × (f a ≡ b)
  from-map f (x ∷ xs) (inl e) = x , inl refl , e
  from-map f (x ∷ xs) (inr m) = let a , k , e = from-map f xs m in a , inr k , e

  to-map : {A B : Set} (f : A → B) (xs : List A) {a : A} → a ∈ xs → f a ∈ map f xs
  to-map f (x ∷ xs) (inl e) = inl (cong f e)
  to-map f (x ∷ xs) (inr m) = inr (to-map f xs m)

  map-once : {A B : Set} → Discrete B → (f : A → B) → ((x y : A) → f x ≡ f y → x ≡ y) → (xs : List A) → Once xs → Once (map f xs)
  map-once d f i (x ∷ xs) o b (inl p) (inl q) = cong inl (unique d p q)
  map-once d f i (x ∷ xs) o b (inl p) (inr m) = let a , k , e = from-map f xs m in ⊥-elim (inl≢inr (o a (inl (i x a (trans p (sym e)))) (inr k)))
  map-once d f i (x ∷ xs) o b (inr m) (inl p) = let a , k , e = from-map f xs m in ⊥-elim (inl≢inr (o a (inl (i x a (trans p (sym e)))) (inr k)))
  map-once d f i (x ∷ xs) o b (inr m) (inr k) = cong inr (map-once d f i xs (λ a p q → inr-same (o a (inr p) (inr q))) b m k)

  size-map : {A B : Set} (f : A → B) (xs : List A) → size (map f xs) ≡ size xs
  size-map f []       = refl
  size-map f (_ ∷ xs) = cong suc (size-map f xs)

  below : Nat → List Nat
  below zero    = []
  below (suc k) = k ∷ below k

  in-below : (k i : Nat) → i ∈ below k ⇔ (suc i ≤ k)
  in-below zero    i = (λ ()) , λ ()
  in-below (suc k) i = (λ { (inl e) → subst (_≤ k) e (≤-refl k) ; (inr m) → less (fst (in-below k i) m) }) , λ p → by (splits i k p)
    where
    less : suc i ≤ k → i ≤ k
    less p = down i k p
      where
      down : (i k : Nat) → suc i ≤ k → i ≤ k
      down zero    k       _ = tt
      down (suc i) (suc k) p = down i k p
    by : (i ≡ k) ⊎ (suc i ≤ k) → i ∈ (k ∷ below k)
    by (inl e) = inl (sym e)
    by (inr p) = inr (snd (in-below k i) p)

  below-once : (k : Nat) → Once (below k)
  below-once (suc k) i (inl p) (inl q) = cong inl (unique _≟_ p q)
  below-once (suc k) i (inl p) (inr m) = ⊥-elim (never k (subst (λ i → suc i ≤ k) (sym p) (fst (in-below k i) m)))
  below-once (suc k) i (inr m) (inl p) = ⊥-elim (never k (subst (λ i → suc i ≤ k) (sym p) (fst (in-below k i) m)))
  below-once (suc k) i (inr p) (inr q) = cong inr (below-once k i p q)

  size-below : (k : Nat) → size (below k) ≡ k
  size-below zero    = refl
  size-below (suc k) = cong suc (size-below k)

  newest : Nat → Element (suc n)
  newest i = inl tt , i

  older : Element n → Element (suc n)
  older (tag , i) = inr tag , i

  older-same : (a b : Element n) → older a ≡ older b → a ≡ b
  older-same (s , i) (t , j) e = pair (inr-same (cong (λ (a : Element _) → fst a) e)) (cong (λ (a : Element _) → snd a) e)
    where
    pair : {s t : Var n} {i j : Nat} → s ≡ t → i ≡ j → _≡_ {A = Element n} (s , i) (t , j)
    pair refl refl = refl

  -- With its size, which is computed with the list
  counted : (x : Sizes n) → Σ (List (Element n)) λ as → Listing (element-discrete n) (Has x) as × (size as ≡ number x)
  counted {zero}  x        = [] , ((λ _ ()) , λ { (() , _) }) , refl
  counted {suc n} (xs , k) = fst W , (fst (snd W) , whole) ,
    trans (sym (+-zero (size (fst W)))) (trans (either-and-both D new old (fst W) [] N O (snd W) ((λ _ ()) , apart)) (sums (trans (size-map newest (below k)) (size-below k)) (trans (size-map older (fst rec)) (snd (snd rec)))))
    where
    D = element-discrete (suc n)
    rec = counted xs
    new = map newest (below k)
    old = map older (fst rec)
    N : Listing D (_∈ new) new
    N = map-once D newest (λ i j e → cong (λ (a : Element (suc n)) → snd a) e) (below k) (below-once k) , λ a → (λ m → m) , λ m → m
    O : Listing D (_∈ old) old
    O = map-once D older older-same (fst rec) (fst (fst (snd rec))) , λ a → (λ m → m) , λ m → m
    W : Σ (List (Element (suc n))) (Listing D (λ a → (a ∈ new) ⊎ (a ∈ old)))
    W = united D new old N O
    sums : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
    sums refl refl = refl
    apart : (a : Element (suc n)) → a ∈ [] ⇔ ((a ∈ new) × (a ∈ old))
    apart a = (λ ()) , λ (p , q) → let i , _ , e = from-map newest (below k) p ; b , _ , f = from-map older (fst rec) q in
      ⊥-elim (inl≢inr (cong (λ (a : Element (suc n)) → fst a) (trans e (sym f))))
    whole : (a : Element (suc n)) → a ∈ fst W ⇔ Has (xs , k) a
    whole a = (λ m → into a (fst (snd (snd W) a) m)) , λ h → snd (snd (snd W) a) (back a h)
      where
      into : (a : Element (suc n)) → (a ∈ new) ⊎ (a ∈ old) → Has (xs , k) a
      into a (inl p) = let i , m , e = from-map newest (below k) p in subst (Has (xs , k)) e (fst (in-below k i) m)
      into a (inr q) = let b , m , e = from-map older (fst rec) q in subst (Has (xs , k)) e (fst (snd (fst (snd rec)) b) m)
      back : (a : Element (suc n)) → Has (xs , k) a → (a ∈ new) ⊎ (a ∈ old)
      back (inl _ , i) h = inl (to-map newest (below k) (snd (in-below k i) h))
      back (inr t , i) h = inr (to-map older (fst rec) (snd (snd (fst (snd rec)) (t , i)) h))

elements : (x : Sizes n) → Σ (List (Element n)) (Listing (element-discrete n) (Has x))
elements x = fst (counted x) , fst (snd (counted x))

number-right : (x : Sizes n) (as : List (Element n)) → Listing (element-discrete n) (Has x) as → size as ≡ number x
number-right {n} x as L = trans (as-long (element-discrete n) as (fst (counted x)) L (fst (snd (counted x))) λ a → (λ h → h) , λ h → h) (snd (snd (counted x)))
