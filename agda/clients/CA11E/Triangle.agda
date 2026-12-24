{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11E, CA10F's `triangle` with both fields: the price of each pair for every
-- number, and how many pairs a fuel returns.
module CA11E.Triangle where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _*_)
open import Link.Statement using (flip≅)
open import Meaning.Demand using (_yields_)
open import Search.Certificate using (source)
open import CA10E.Budgets using (read)
open import CA10E.Fuel using (searched; need; enough; needed)
open import CA10F.Workload
open import CA10F.Closed
open import CA10F.Exact using (pairs; pairs≅; pairs-found; triangular; pairs-size; size; full-needs-one-more; twice-triangular)
open import CA10F.Linked using (source-of; translation-of; certified)
open import CA11E.Price
open import CA11E.Source using (module Through)

------------------------------------------------------------------------
-- The price by cases. `n - y` is only used for y ≤ n.

priced-at : (n x y : Nat) → Nat
priced-at n zero    zero    = n
priced-at n (suc x) zero    = suc n
priced-at n x       (suc y) = suc (n - y)       -- the second field is y + 1: n - (y + 1) + 2

private
  -- Drawing x from m: one choice for each number passed, and 0 comes free with 1.
  draw : Nat → Nat → Nat
  draw m zero    = m
  draw m (suc x) = m - x

  cost : Nat → Nat → Nat → Nat
  cost n x y = draw n x + draw x y

  +-zero : (m : Nat) → m + zero ≡ m
  +-zero zero    = refl
  +-zero (suc m) = cong suc (+-zero m)

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  suc-minus : (m x : Nat) → x ≤ m → suc m - x ≡ suc (m - x)
  suc-minus m       zero    p = refl
  suc-minus (suc m) (suc x) p = suc-minus m x p

  minus-plus : (m x : Nat) → x ≤ m → (m - x) + x ≡ m
  minus-plus m       zero    p = +-zero m
  minus-plus (suc m) (suc x) p = trans (+-suc (m - x) x) (cong suc (minus-plus m x p))

  chain-minus : (n x y : Nat) → x ≤ n → y ≤ x → (n - x) + (x - y) ≡ n - y
  chain-minus n       x       zero    p q = minus-plus n x p
  chain-minus (suc n) (suc x) (suc y) p q = chain-minus n x y p q

  below : (x m : Nat) → suc x ≤ m → x ≤ m
  below zero    m       p = tt
  below (suc x) (suc m) p = below x m p

  draw-all : (m : Nat) → draw (suc m) (suc m) ≡ 1
  draw-all zero    = refl
  draw-all (suc m) = draw-all m

  draw-step : (m x : Nat) → x ≤ m → draw (suc m) x ≡ suc (draw m x)
  draw-step m zero    p = refl
  draw-step m (suc x) p = suc-minus m x (below x m p)

  cost-by-cases : (n x y : Nat) → y ≤ x → x ≤ n → cost n x y ≡ priced-at n x y
  cost-by-cases n       zero    zero    q p = +-zero n
  cost-by-cases (suc n) (suc x) zero    q p =
    trans (cong (_+ suc x) (suc-minus n x p)) (cong suc (trans (+-suc (n - x) x) (cong suc (minus-plus n x p))))
  cost-by-cases (suc n) (suc x) (suc y) q p =
    trans (cong ((suc n - x) +_) (suc-minus x y q)) (trans (+-suc (suc n - x) (x - y)) (cong suc (chain-minus (suc n) x y (≤-suc x n p) q)))

------------------------------------------------------------------------
-- The answers of a walk, with the fuel that is left for the rest

private
  walked : {A : Set} {v : A} (m f : Nat) (K : Nat → Nat → Outcome A) → v ∈ answers (walk f m K)
         → Σ Nat λ x → (x ≤ m) × Σ Nat λ g → (draw m x + g ≡ f) × (v ∈ answers (K x g))
  walked zero    f       K i = zero , tt , f , refl , i
  walked (suc m) (suc f) K i with ∈-++⁻ (answers (K (suc m) f)) i
  ... | inl k = suc m , ≤-refl m , f , cong (_+ f) (draw-all m) , k
  ... | inr w = let x , p , g , e , k = walked m f K w in x , ≤-suc x m p , g , trans (cong (_+ g) (draw-step m x p)) (cong suc e) , k

  top-or-below : (x m : Nat) → x ≤ suc m → (x ≡ suc m) ⊎ (x ≤ m)
  top-or-below zero    m       p = inr tt
  top-or-below (suc zero)    zero    p = inl refl
  top-or-below (suc x) (suc m) p with top-or-below x m p
  ... | inl e = inl (cong suc e)
  ... | inr q = inr q

  walk-to : {A : Set} {v : A} (m x f g : Nat) (K : Nat → Nat → Outcome A) → x ≤ m → draw m x + g ≡ f → v ∈ answers (K x g) → v ∈ answers (walk f m K)
  walk-to zero    zero f g K p refl k = k
  walk-to {v = v} (suc m) x f g K p e k = branch (top-or-below x m p)
    where
    branch : (x ≡ suc m) ⊎ (x ≤ m) → v ∈ answers (walk f (suc m) K)
    branch (inl refl) = subst (λ f → v ∈ answers (walk f (suc m) K)) (trans (cong (_+ g) (sym (draw-all m))) e) (∈-++ˡ (answers (K (suc m) g)) k)
    branch (inr q)    = subst (λ f → v ∈ answers (walk f (suc m) K)) (trans (cong (_+ g) (sym (draw-step m x q))) e)
      (∈-++ʳ (answers (K (suc m) (draw m x + g))) (walk-to m x (draw m x + g) g K q refl k))

  rest≤ : (a b f : Nat) → a + b ≡ f → a ≤ f
  rest≤ a b f e = subst (a ≤_) e (part a)
    where
    part : (a : Nat) → a ≤ (a + b)
    part zero    = tt
    part (suc a) = part a

  the-rest : (a f : Nat) → a ≤ f → Σ Nat λ g → a + g ≡ f
  the-rest zero    f       p = f , refl
  the-rest (suc a) (suc f) p = let g , e = the-rest a f p in g , cong suc e

  found→cost : (n f x y : Nat) → (x , y) ∈ answers (expected full n f) → cost n x y ≤ f
  found→cost n f x y i with walked n f _ i
  ... | x′ , _ , g , e , j with walked x′ g _ j
  ... | y′ , _ , h , e′ , inr ()
  ... | y′ , _ , h , e′ , inl k =
    subst (λ { (x , y) → cost n x y ≤ f }) k
      (rest≤ (cost n x′ y′) h f (trans (+-assoc (draw n x′) (draw x′ y′) h) (trans (cong (draw n x′ +_) e′) e)))

  cost→found : (n f x y : Nat) → y ≤ x → x ≤ n → cost n x y ≤ f → (x , y) ∈ answers (expected full n f)
  cost→found n f x y q p c = let h , e = the-rest (cost n x y) f c in
    walk-to n x f (draw x y + h) _ p (trans (sym (+-assoc (draw n x) (draw x y) h)) e) (walk-to x y (draw x y + h) h _ q refl (inl refl))

------------------------------------------------------------------------
-- The derivations of the generated tree, and their price

Pairs : Nat → Nat → Nat → Set
Pairs n x y = Derivation [] (tree full n) (x , y)

-- One for each pair with y ≤ x ≤ n.
one-each : (n x y : Nat) → Pairs n x y ≅ (y ≤ x) × (x ≤ n)
one-each n x y = flip≅ (exact (suc n) [] (tree full n) (subst (λ o → Exhausted (status o)) (sym found) tt))
  ∘≅ subst (λ o → (x , y) ∈ answers (result full n (suc n)) ≅ (x , y) ∈ answers o) found id≅ ∘≅ pairs≅ n x y
  where found = pairs-found n (suc n) (≤-refl n)

private
  Only : Set → Set
  Only A = (x y : A) → x ≡ y

  Σ-only : {A : Set} {B : A → Set} → Only A → ((x : A) → Only (B x)) → Only (Σ A B)
  Σ-only {A} {B} f g (x , b) (y , c) = same (f x y) b c
    where
    same : {x y : A} → x ≡ y → (b : B x) (c : B y) → _≡_ {A = Σ A B} (x , b) (y , c)
    same {x} refl b c = cong (x ,_) (g x b c)

  only≅ : {A B : Set} → Only A → Only B → (A → B) → (B → A) → A ≅ B
  only≅ f g h k = iso h k (λ a → f _ a) (λ b → g _ b)

  bounds-prop : (n x y : Nat) → Only ((y ≤ x) × (x ≤ n))
  bounds-prop n x y = Σ-only (≤-prop y x) (λ _ → ≤-prop x n)

only-derivation : (n x y : Nat) (d d′ : Pairs n x y) → d ≡ d′
only-derivation n x y d d′ = trans (sym (from-to (one-each n x y) d))
  (trans (cong (from (one-each n x y)) (bounds-prop n x y _ _)) (from-to (one-each n x y) d′))

private
  price→cost : (n f x y : Nat) (d : Pairs n x y) → price [] (tree full n) d ≤ f → cost n x y ≤ f
  price→cost n f x y d p = found→cost n f x y (subst (λ o → (x , y) ∈ answers o) (closed full n f) (fst (bought f [] (tree full n) d p)))

  cost→price : (n f x y : Nat) (d : Pairs n x y) → cost n x y ≤ f → price [] (tree full n) d ≤ f
  cost→price n f x y d c = subst (λ d → price [] (tree full n) d ≤ f) (only-derivation n x y _ d)
    (paid f [] (tree full n) (subst (λ o → (x , y) ∈ answers o) (sym (closed full n f)) (cost→found n f x y (fst b) (snd b) c)))
    where b = to (one-each n x y) d

triangle-price : (n x y : Nat) (d : Pairs n x y) → price [] (tree full n) d ≡ priced-at n x y
triangle-price n x y d = trans
  (≤-antisym _ (cost n x y) (cost→price n (cost n x y) x y d (≤-refl (cost n x y))) (price→cost n _ x y d (≤-refl (price [] (tree full n) d))))
  (cost-by-cases n x y (fst b) (snd b))
  where b = to (one-each n x y) d

-- The same of the source derivations, with CA10F's one translation at every fuel.
module OfSource (n : Nat) = Through {e = source-of full n} (tree full n) (translation-of full n)

triangle-source-price : (n x y : Nat) (d : _yields_ {type full} (source-of full n) (x , y)) → OfSource.source-price n (x , y) d ≡ priced-at n x y
triangle-source-price n x y d = triangle-price n x y (to (translation-of full n (x , y)) d)

-- The reader is that of CA10F's certificates.
triangle-reader : (n f : Nat) {v : Nat × Nat} (m : v ∈ answers (result full n f)) → read (OfSource.sourced n) f m ≡ source (certified full n f) m
triangle-reader n = OfSource.same-reader n

-- Which pairs a fuel returns, cut or not, without mention of a search on the right.
triangle-returns : (n f x y : Nat) → (x , y) ∈ answers (result full n f) ≅ ((y ≤ x) × (x ≤ n)) × (priced-at n x y ≤ f)
triangle-returns n f x y = admitted (searched-priced [] (tree full n)) f ∘≅ only≅
  (Σ-only (only-derivation n x y) λ d → ≤-prop (price [] (tree full n) d) f)
  (Σ-only (bounds-prop n x y) λ _ → ≤-prop (priced-at n x y) f)
  (λ { (d , p) → to (one-each n x y) d , subst (_≤ f) (triangle-price n x y d) p })
  (λ { (b , p) → from (one-each n x y) b , subst (_≤ f) (sym (triangle-price n x y (from (one-each n x y) b))) p })

------------------------------------------------------------------------
-- How many

-- The numbers below f added up, f (f - 1) / 2.
lower : Nat → Nat
lower zero    = zero
lower (suc f) = f + lower f

-- 1 if the two are equal, else 0.
same? : Nat → Nat → Nat
same? zero    zero    = 1
same? zero    (suc _) = 0
same? (suc _) zero    = 0
same? (suc f) (suc n) = same? f n

private
  size-++ : {A : Set} (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  plus : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  plus refl refl = refl

  -- A row that isn't finished has one answer for each unit of fuel.
  row : {A : Set} (k : Nat → A) (f x : Nat) → suc f ≤ x → size (answers (walk f x λ y _ → single (k y))) ≡ f
  row k zero    (suc x) p = refl
  row k (suc f) (suc x) p = cong suc (row k f x p)

  cut-count : (n f : Nat) → f ≤ n → size (answers (expected full n f)) ≡ lower f + same? f n
  cut-count zero    zero    p = refl
  cut-count (suc n) zero    p = refl
  cut-count (suc n) (suc f) p =
    trans (size-++ (answers (walk f (suc n) λ y _ → single (suc n , y))) (answers (expected full n f)))
      (trans (plus (row (suc n ,_) f (suc n) p) (cut-count n f p)) (sym (+-assoc f (lower f) (same? f n))))

-- At fuel f ≤ n: f (f - 1) / 2 pairs, and one more at f = n, which is (0 , 0).
triangle-count : (n f : Nat) → f ≤ n → size (answers (result full n f)) ≡ lower f + same? f n
triangle-count n f p = trans (cong (λ o → size (answers o)) (closed full n f)) (cut-count n f p)

private
  same-sum : (n : Nat) → lower (suc (suc n)) ≡ triangular n
  same-sum zero    = refl
  same-sum (suc n) = cong (suc (suc n) +_) (same-sum n)

-- Above n: all (n + 1) (n + 2) / 2.
triangle-count-all : (n f : Nat) → suc n ≤ f → size (answers (result full n f)) ≡ lower (suc (suc n))
triangle-count-all n f p = trans (cong (λ o → size (answers o)) (pairs-found n f p)) (trans (pairs-size n) (sym (same-sum n)))

-- `lower` is the formula: twice it is f (f - 1).
twice-lower : (f : Nat) → lower (suc f) + lower (suc f) ≡ suc f * f
twice-lower zero          = refl
twice-lower (suc zero)    = refl
twice-lower (suc (suc n)) = trans (plus (same-sum (suc n)) (same-sum (suc n))) (trans (twice-triangular (suc n)) (*-comm (suc (suc n)) (suc (suc (suc n)))))
  where
  *-comm : (a b : Nat) → a * b ≡ b * a
  *-comm zero    b       = zeros b
    where
    zeros : (b : Nat) → 0 ≡ b * 0
    zeros zero    = refl
    zeros (suc b) = zeros b
  *-comm (suc a) b = trans (cong (b +_) (*-comm a b)) (more b a)
    where
    swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
    swap zero    b c = refl
    swap (suc a) b c = trans (cong suc (swap a b c)) (sym (+-suc b (a + c)))
    more : (b a : Nat) → b + b * a ≡ b * suc a
    more zero    a = refl
    more (suc b) a = cong suc (trans (swap b a (b * a)) (cong (a +_) (more b a)))

-- The review's three numbers, for 128.
_ : size (answers (result full 128 64)) ≡ 2016
_ = triangle-count 128 64 tt
_ : size (answers (result full 128 128)) ≡ 8129
_ = triangle-count 128 128 tt
_ : size (answers (result full 128 129)) ≡ 8385
_ = triangle-count-all 128 129 tt

-- The boundary: at n = 0 one pair for nothing, which `f = n` counts.
_ : result full 0 0 ≡ outcome ((0 , 0) ∷ []) exhausted
_ = refl

------------------------------------------------------------------------
-- The whole tree, kept apart: n + 1, but 0 when n is 0

tree-need : Nat → Nat
tree-need zero    = zero
tree-need (suc n) = suc (suc n)

triangle-need : (n : Nat) → need [] (tree full n) ≡ tree-need n
triangle-need zero    = refl
triangle-need (suc n) = ≤-antisym _ (suc (suc n))
  (needed (suc (suc n)) [] t (subst (λ o → Exhausted (status o)) (sym (pairs-found (suc n) (suc (suc n)) (≤-refl n))) tt))
  (not-less (need [] t) (suc n) λ p → subst Exhausted (full-needs-one-more n) (enough (suc n) [] t p))
  where
  t = tree full (suc n)
  not-less : (a b : Nat) → (a ≤ b → ⊥) → suc b ≤ a
  not-less zero    b       h = h tt
  not-less (suc a) zero    h = tt
  not-less (suc a) (suc b) h = not-less a b h
