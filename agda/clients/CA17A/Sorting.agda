{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17A, the reference for an order: sorting by a number so that what has the same
-- number stays as it was. `sort` is an insertion sort. `only-one` shows that its text
-- doesn't matter: any list that is ordered, and has for each number the same elements in
-- the same order, is that list. No search occurs here.
module CA17A.Sorting where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA11E.Price using (≤-antisym)

private variable
  A B : Set

infix 4 _≤ᵇ_ _==_
_≤ᵇ_ _==_ : Nat → Nat → Bool
zero  ≤ᵇ n     = true
suc m ≤ᵇ zero  = false
suc m ≤ᵇ suc n = m ≤ᵇ n
zero  == zero  = true
zero  == suc n = false
suc m == zero  = false
suc m == suc n = m == n

==-refl : (n : Nat) → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

map : (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
map-++ f []       ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

-- The elements that pass a test, in their order.
put : Bool → A → List A → List A
put true  x xs = x ∷ xs
put false x xs = xs

select : (A → Bool) → List A → List A
select p []       = []
select p (x ∷ xs) = put (p x) x (select p xs)

select-++ : (p : A → Bool) (xs ys : List A) → select p (xs ++ ys) ≡ select p xs ++ select p ys
select-++ p []       ys = refl
select-++ p (x ∷ xs) ys with p x
... | true  = cong (x ∷_) (select-++ p xs ys)
... | false = select-++ p xs ys

select-map : (p : B → Bool) (f : A → B) (xs : List A) → select p (map f xs) ≡ map f (select (λ x → p (f x)) xs)
select-map p f []       = refl
select-map p f (x ∷ xs) with p (f x)
... | true  = cong (f x ∷_) (select-map p f xs)
... | false = select-map p f xs

select-same : (p q : A → Bool) → ((x : A) → p x ≡ q x) → (xs : List A) → select p xs ≡ select q xs
select-same p q h []       = refl
select-same p q h (x ∷ xs) = trans (cong (λ b → put b x (select p xs)) (h x)) (cong (put (q x) x) (select-same p q h xs))

select-all : (p : A → Bool) → ((x : A) → p x ≡ true) → (xs : List A) → select p xs ≡ xs
select-all p h []       = refl
select-all p h (x ∷ xs) = trans (cong (λ b → put b x (select p xs)) (h x)) (cong (x ∷_) (select-all p h xs))

-- One test after another.
select-twice : (p q : A → Bool) (xs : List A) → select p (select q xs) ≡ select (λ x → q x && p x) xs
select-twice p q []       = refl
select-twice p q (x ∷ xs) with q x
... | true  = cong (put (p x) x) (select-twice p q xs)
... | false = select-twice p q xs

------------------------------------------------------------------------
-- The two ways in which numbers compare

Compared : Nat → Nat → Bool → Set
Compared m n true  = m ≤ n
Compared m n false = suc n ≤ m

compare : (m n : Nat) → Compared m n (m ≤ᵇ n)
compare zero    n       = tt
compare (suc m) zero    = tt
compare (suc m) (suc n) with m ≤ᵇ n | compare m n
... | true  | p = p
... | false | p = p

true≢false : true ≡ false → ⊥
true≢false ()

==-reads : (m n : Nat) → (m == n) ≡ true → m ≡ n
==-reads zero    zero    e = refl
==-reads zero    (suc n) ()
==-reads (suc m) zero    ()
==-reads (suc m) (suc n) e = cong suc (==-reads m n e)

≤ᵇ-true : (m n : Nat) → m ≤ n → (m ≤ᵇ n) ≡ true
≤ᵇ-true zero    n       p = refl
≤ᵇ-true (suc m) (suc n) p = ≤ᵇ-true m n p

≤ᵇ-false : (m n : Nat) → suc n ≤ m → (m ≤ᵇ n) ≡ false
≤ᵇ-false (suc m) zero    p = refl
≤ᵇ-false (suc m) (suc n) p = ≤ᵇ-false m n p

==-below : (m n : Nat) → suc m ≤ n → (m == n) ≡ false
==-below zero    (suc n) p = refl
==-below (suc m) (suc n) p = ==-below m n p

==-above : (m n : Nat) → suc n ≤ m → (m == n) ≡ false
==-above (suc m) zero    p = refl
==-above (suc m) (suc n) p = ==-above m n p

------------------------------------------------------------------------

module _ {A : Set} (key : A → Nat) where

  -- Before the first element whose number isn't smaller.
  insert  : A → List A → List A
  insertC : Bool → A → A → List A → List A
  insert x []       = x ∷ []
  insert x (y ∷ ys) = insertC (key x ≤ᵇ key y) x y ys
  insertC true  x y ys = x ∷ y ∷ ys
  insertC false x y ys = y ∷ insert x ys

  sort : List A → List A
  sort []       = []
  sort (x ∷ xs) = insert x (sort xs)

  -- The elements with the number c, in their order.
  class : Nat → List A → List A
  class c = select λ x → key x == c

  AtLeast : Nat → List A → Set
  AtLeast n []       = ⊤
  AtLeast n (y ∷ ys) = (n ≤ key y) × AtLeast n ys

  Ordered : List A → Set
  Ordered []       = ⊤
  Ordered (x ∷ xs) = AtLeast (key x) xs × Ordered xs

  private
    weaker : (m n : Nat) → m ≤ n → (ys : List A) → AtLeast n ys → AtLeast m ys
    weaker m n p []       h       = tt
    weaker m n p (y ∷ ys) (h , k) = ≤-trans m n (key y) p h , weaker m n p ys k

    insert-least : (n : Nat) (x : A) (ys : List A) → n ≤ key x → AtLeast n ys → AtLeast n (insert x ys)
    insert-least n x []       p h       = p , tt
    insert-least n x (y ∷ ys) p (h , k) with key x ≤ᵇ key y
    ... | true  = p , h , k
    ... | false = h , insert-least n x ys p k

    insert-ordered : (x : A) (ys : List A) → Ordered ys → Ordered (insert x ys)
    insert-ordered x []       o       = tt , tt
    insert-ordered x (y ∷ ys) (h , o) with key x ≤ᵇ key y | compare (key x) (key y)
    ... | true  | p = (p , weaker (key x) (key y) p ys h) , h , o
    ... | false | p = insert-least (key y) x ys (≤-trans (key y) (suc (key y)) (key x) (≤-suc (key y) (key y) (≤-refl (key y))) p) h , insert-ordered x ys o

    -- Two elements change places only if their numbers differ.
    past : (c m n : Nat) → suc n ≤ m → (x y : A) (zs : List A) → put (n == c) y (put (m == c) x zs) ≡ put (m == c) x (put (n == c) y zs)
    past zero    (suc m) zero    p x y zs = refl
    past zero    (suc m) (suc n) p x y zs = refl
    past (suc c) (suc m) zero    p x y zs = refl
    past (suc c) (suc m) (suc n) p x y zs = past c m n p x y zs

    insert-class : (c : Nat) (x : A) (ys : List A) → class c (insert x ys) ≡ put (key x == c) x (class c ys)
    insert-class c x []       = refl
    insert-class c x (y ∷ ys) with key x ≤ᵇ key y | compare (key x) (key y)
    ... | true  | p = refl
    ... | false | p = trans (cong (put (key y == c) y) (insert-class c x ys)) (past c (key x) (key y) p x y (class c ys))

  sort-ordered : (xs : List A) → Ordered (sort xs)
  sort-ordered []       = tt
  sort-ordered (x ∷ xs) = insert-ordered x (sort xs) (sort-ordered xs)

  -- Stable, and with nothing lost or added.
  sort-class : (c : Nat) (xs : List A) → class c (sort xs) ≡ class c xs
  sort-class c []       = refl
  sort-class c (x ∷ xs) = trans (insert-class c x (sort xs)) (cong (put (key x == c) x) (sort-class c xs))

  ----------------------------------------------------------------------
  -- These two properties leave no choice

  private
    head-of : {x y : A} {xs ys : List A} → x ∷ xs ≡ y ∷ ys → x ≡ y
    head-of {x} = cong λ { [] → x ; (z ∷ _) → z }

    tail-of : {x y : A} {xs ys : List A} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
    tail-of = cong λ { [] → [] ; (_ ∷ zs) → zs }

    something : {x : A} {xs : List A} → [] ≡ x ∷ xs → ⊥
    something ()

    -- What has the number c is no lower than the bound.
    bounded : (n c : Nat) (ys : List A) → AtLeast n ys → {x : A} {zs : List A} → class c ys ≡ x ∷ zs → n ≤ c
    bounded n c []       h       e = ⊥-elim (something e)
    bounded n c (y ∷ ys) (h , k) e with key y == c | ==-reads (key y) c
    ... | true  | f = subst (n ≤_) (f refl) h
    ... | false | f = bounded n c ys k e

    first-class : (x : A) (xs : List A) → class (key x) (x ∷ xs) ≡ x ∷ class (key x) xs
    first-class x xs = cong (λ b → put b x (class (key x) xs)) (==-refl (key x))

    without : (b : Bool) (x : A) {xs ys : List A} → put b x xs ≡ put b x ys → xs ≡ ys
    without true  x e = tail-of e
    without false x e = e

  only-one : (xs ys : List A) → Ordered xs → Ordered ys → ((c : Nat) → class c xs ≡ class c ys) → xs ≡ ys
  only-one []       []       o       o′       h = refl
  only-one []       (y ∷ ys) o       o′       h = ⊥-elim (something (trans (h (key y)) (first-class y ys)))
  only-one (x ∷ xs) []       o       o′       h = ⊥-elim (something (trans (sym (h (key x))) (first-class x xs)))
  only-one (x ∷ xs) (y ∷ ys) (p , o) (p′ , o′) h = joined same (only-one xs ys o o′ λ c → without (key x == c) x (trans (h c) (cong (λ z → put (key z == c) z (class c ys)) (sym same))))
    where
    joined : {x y : A} {xs ys : List A} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    joined refl refl = refl
    level : key x ≡ key y
    level = ≤-antisym (key x) (key y)
      (bounded (key x) (key y) (x ∷ xs) (≤-refl (key x) , p) (trans (h (key y)) (first-class y ys)))
      (bounded (key y) (key x) (y ∷ ys) (≤-refl (key y) , p′) (trans (sym (h (key x))) (first-class x xs)))
    same : x ≡ y
    same = head-of (trans (sym (first-class x xs)) (trans (h (key x)) (trans (cong (λ c → class c (y ∷ ys)) level) (first-class y ys))))

  ----------------------------------------------------------------------
  -- One class after another, for rising numbers that include all that occur

  classes : List Nat → List A → List A
  classes []       xs = []
  classes (c ∷ cs) xs = class c xs ++ classes cs xs

  Above : Nat → List Nat → Set
  Above c []       = ⊤
  Above c (d ∷ ds) = (suc c ≤ d) × Above c ds

  Rising : List Nat → Set
  Rising []       = ⊤
  Rising (c ∷ cs) = Above c cs × Rising cs

  All : (A → Set) → List A → Set
  All P []       = ⊤
  All P (x ∷ xs) = P x × All P xs

  private
    -- An element below all these numbers changes nothing.
    unseen : (x : A) (xs : List A) (cs : List Nat) → Above (key x) cs → classes cs (x ∷ xs) ≡ classes cs xs
    unseen x xs []       a       = refl
    unseen x xs (c ∷ cs) (p , a) = trans (cong (λ b → put b x (class c xs) ++ classes cs (x ∷ xs)) (==-below (key x) c p)) (cong (class c xs ++_) (unseen x xs cs a))

    above-class : (c d : Nat) → c ≤ d → (xs zs : List A) → AtLeast c zs → AtLeast c (class d xs ++ zs)
    above-class c d p []       zs h = h
    above-class c d p (x ∷ xs) zs h with key x == d | ==-reads (key x) d
    ... | true  | e = subst (c ≤_) (sym (e refl)) p , above-class c d p xs zs h
    ... | false | e = above-class c d p xs zs h

    above-classes : (c : Nat) (cs : List Nat) → Above c cs → (xs : List A) → AtLeast c (classes cs xs)
    above-classes c []       a       xs = tt
    above-classes c (d ∷ cs) (p , a) xs = above-class c d (≤-trans c (suc c) d (≤-suc c c (≤-refl c)) p) xs (classes cs xs) (above-classes c cs a xs)

    at-front : (x : A) (zs : List A) → AtLeast (key x) zs → insert x zs ≡ x ∷ zs
    at-front x []       h       = refl
    at-front x (z ∷ zs) (h , _) = cong (λ b → insertC b x z zs) (≤ᵇ-true (key x) (key z) h)

    -- It passes a class with a lower number.
    passes : (x : A) (c : Nat) → suc c ≤ key x → (xs zs : List A) → insert x (class c xs ++ zs) ≡ class c xs ++ insert x zs
    passes x c p []       zs = refl
    passes x c p (y ∷ xs) zs with key y == c | ==-reads (key y) c
    ... | true  | e = trans (cong (λ b → insertC b x y (class c xs ++ zs)) (≤ᵇ-false (key x) (key y) (subst (λ n → suc n ≤ key x) (sym (e refl)) p))) (cong (y ∷_) (passes x c p xs zs))
    ... | false | e = passes x c p xs zs

  Among : Nat → List Nat → Set
  Among n []       = ⊥
  Among n (c ∷ cs) = (n ≡ c) ⊎ ((suc c ≤ n) × Among n cs)

  private
    one-more : (cs : List Nat) → Rising cs → (x : A) (xs : List A) → Among (key x) cs → classes cs (x ∷ xs) ≡ insert x (classes cs xs)
    one-more (c ∷ cs) (a , r) x xs (inl refl) =
      trans (cong (λ b → put b x (class c xs) ++ classes cs (x ∷ xs)) (==-refl c))
        (trans (cong (λ zs → x ∷ (class c xs ++ zs)) (unseen x xs cs a))
          (sym (at-front x (class c xs ++ classes cs xs) (above-class c c (≤-refl c) xs (classes cs xs) (above-classes c cs a xs)))))
    one-more (c ∷ cs) (a , r) x xs (inr (p , m)) =
      trans (cong (λ b → put b x (class c xs) ++ classes cs (x ∷ xs)) (==-above (key x) c p))
        (trans (cong (class c xs ++_) (one-more cs r x xs m)) (sym (passes x c p xs (classes cs xs))))

  classes-sort : (cs : List Nat) → Rising cs → (xs : List A) → All (λ x → Among (key x) cs) xs → classes cs xs ≡ sort xs
  classes-sort cs r []       h       = none cs
    where
    none : (cs : List Nat) → classes cs [] ≡ []
    none []       = refl
    none (c ∷ cs) = none cs
  classes-sort cs r (x ∷ xs) (m , h) = trans (one-more cs r x xs m) (cong (insert x) (classes-sort cs r xs h))

  -- One number for all: nothing moves.
  level-sort : (c : Nat) (xs : List A) → All (λ x → key x ≡ c) xs → sort xs ≡ xs
  level-sort c []       h       = refl
  level-sort c (x ∷ xs) (e , h) = trans (cong (insert x) (level-sort c xs h)) (at-front x xs (least xs h))
    where
    least : (ys : List A) → All (λ y → key y ≡ c) ys → AtLeast (key x) ys
    least []       _       = tt
    least (y ∷ ys) (f , k) = subst (key x ≤_) (trans e (sym f)) (≤-refl (key x)) , least ys k

-- Only the numbers of the elements in the list matter.
sort-same : (key key′ : A → Nat) (xs : List A) → All key (λ x → key x ≡ key′ x) xs → sort key xs ≡ sort key′ xs
sort-same key key′ []       h       = refl
sort-same {A} key key′ (x ∷ xs) (e , h) = trans (cong (insert key x) (sort-same key key′ xs h)) (insert-same (sort key′ xs) (sorted-all xs h))
  where
  P : A → Set
  P x = key x ≡ key′ x
  insert-all : (x : A) (ys : List A) → P x → All key P ys → All key P (insert key′ x ys)
  insert-all x []       p h       = p , tt
  insert-all x (y ∷ ys) p (q , h) with key′ x ≤ᵇ key′ y
  ... | true  = p , q , h
  ... | false = q , insert-all x ys p h
  sorted-all : (ys : List A) → All key P ys → All key P (sort key′ ys)
  sorted-all []       h       = tt
  sorted-all (y ∷ ys) (p , h) = insert-all y (sort key′ ys) p (sorted-all ys h)
  test : {a b c d : Nat} → a ≡ b → c ≡ d → (a ≤ᵇ c) ≡ (b ≤ᵇ d)
  test refl refl = refl
  insert-same : (ys : List A) → All key P ys → insert key x ys ≡ insert key′ x ys
  insert-same []       h       = refl
  insert-same (y ∷ ys) (f , h) = trans (cong (λ b → insertC key b x y ys) (test e f)) (rest (key′ x ≤ᵇ key′ y))
    where
    rest : (b : Bool) → insertC key b x y ys ≡ insertC key′ b x y ys
    rest true  = refl
    rest false = cong (y ∷_) (insert-same ys h)

-- A change of the elements that keeps their numbers may come before or after.
sort-map : (key : B → Nat) (f : A → B) (xs : List A) → sort key (map f xs) ≡ map f (sort (λ x → key (f x)) xs)
sort-map key f []       = refl
sort-map {A = A} key f (x ∷ xs) = trans (cong (insert key (f x)) (sort-map key f xs)) (insert-map (sort (λ x → key (f x)) xs))
  where
  insert-map : (ys : List A) → insert key (f x) (map f ys) ≡ map f (insert (λ x → key (f x)) x ys)
  insert-map []       = refl
  insert-map (y ∷ ys) with key (f x) ≤ᵇ key (f y)
  ... | true  = refl
  ... | false = cong (f y ∷_) (insert-map ys)
