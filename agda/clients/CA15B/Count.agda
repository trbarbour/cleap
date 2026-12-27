{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15B, sizes. A region has two rows for each bit that its path didn't read, so
-- twice as many for each further one. Counts of rows are sums over the paths.
module CA15B.Count where

open import Kics.Base
open import Kics.Bag
open import CA15B.Program
open import CA15B.Regions

private variable
  A B : Set

map : (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- The rows of a region, `false` first
fill : (n : Nat) → Partial n → List (Bits n)
fill zero    _             = tt ∷ []
fill (suc n) (nothing , σ) = map (false ,_) (fill n σ) ++ map (true ,_) (fill n σ)
fill (suc n) (just b , σ)  = map (b ,_) (fill n σ)

private
  ∈-with : (n : Nat) (b : Bool) (xs : List (Bits n)) (c : Bool) (ρ : Bits n)
         → _≅_ ((c , ρ) ∈ map (b ,_) xs) ((b ≡ c) × (ρ ∈ xs))
  ∈-with n b []       c ρ = iso (λ ()) (λ { (_ , ()) }) (λ ()) (λ { (_ , ()) })
  ∈-with n b (x ∷ xs) c ρ = (one-row ⊎≅ ∈-with n b xs c ρ) ∘≅ iso
    (λ { (inl (e , p)) → e , inl p ; (inr (e , m)) → e , inr m }) (λ { (e , inl p) → inl (e , p) ; (e , inr m) → inr (e , m) })
    (λ { (inl _) → refl ; (inr _) → refl }) (λ { (_ , inl _) → refl ; (_ , inr _) → refl })
    where
    one-row : ((b , x) ≡ (c , ρ)) ≅ (b ≡ c) × (x ≡ ρ)
    one-row = iso (λ e → cong fst e , cong snd e) (λ { (e , f) → pair e f }) again (λ { (refl , refl) → refl })
      where
      again : {u v : Bool × Bits n} (e : u ≡ v) → pair (cong fst e) (cong snd e) ≡ e
      again refl = refl

-- `fill` has every row of the region at one place, and no other row.
filled : (n : Nat) (σ : Partial n) (ρ : Bits n) → ρ ∈ fill n σ ≅ Extends n σ ρ
filled zero    σ             ρ       = iso (λ _ → tt) (λ _ → inl refl) (λ { (inl p) → cong inl (still p) }) (λ _ → refl)
  where
  still : (p : tt ≡ tt) → refl ≡ p
  still = unique {A = ⊤} (λ _ _ → yes refl) refl
filled (suc n) (just b , σ)  (c , ρ) = ∈-with n b _ c ρ ∘≅ ×≅ id≅ (filled n σ ρ)
filled (suc n) (nothing , σ) (c , ρ) = ∈-++ (map (false ,_) (fill n σ)) ∘≅ (∈-with n false _ c ρ ⊎≅ ∈-with n true _ c ρ) ∘≅ either c ∘≅ ×≅ id≅ (filled n σ ρ)
  where
  either : {P : Set} (c : Bool) → ((false ≡ c) × P) ⊎ ((true ≡ c) × P) ≅ ⊤ × P
  either false = iso (λ { (inl (_ , p)) → tt , p ; (inr (() , _)) }) (λ { (_ , p) → inl (refl , p) })
    (λ { (inl (e , p)) → cong (λ e → inl (e , p)) (unique _≟ᵇ_ refl e) ; (inr (() , _)) }) (λ _ → refl)
  either true  = iso (λ { (inl (() , _)) ; (inr (_ , p)) → tt , p }) (λ { (_ , p) → inr (refl , p) })
    (λ { (inl (() , _)) ; (inr (e , p)) → cong (λ e → inr (e , p)) (unique _≟ᵇ_ refl e) }) (λ _ → refl)

------------------------------------------------------------------------
-- Counting

tally : (A → Bool) → List A → Nat
tally p []       = zero
tally p (x ∷ xs) = if (p x) (tally p xs) (suc (tally p xs))

-- The rows of a region that pass a test
count : (n : Nat) → (Bits n → Bool) → Partial n → Nat
count n p σ = tally p (fill n σ)

-- The smaller power is computed once and added to itself (CA28G). As twice^ k + twice^ k it would be two calls, and
-- 2^k additions. The two sides are equal by computation, so proofs may use either.
private
  double : Nat → Nat
  double n = n + n

twice^ : Nat → Nat
twice^ zero    = 1
twice^ (suc k) = double (twice^ k)

private
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm zero    zero    = refl
  +-comm zero    (suc b) = cong suc (+-comm zero b)
  +-comm (suc a) b       = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  _+≡_ : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  refl +≡ refl = refl

  inner : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  inner a b c d = trans (+-assoc a b (c + d)) (trans (refl {x = a} +≡ trans (sym (+-assoc b c d))
    (trans (+-comm b c +≡ refl {x = d}) (+-assoc c b d))) (sym (+-assoc a c (b + d))))

tally-++ : (p : A → Bool) (xs ys : List A) → tally p (xs ++ ys) ≡ tally p xs + tally p ys
tally-++ p []       ys = refl
tally-++ p (x ∷ xs) ys with p x
... | false = tally-++ p xs ys
... | true  = cong suc (tally-++ p xs ys)

tally-map : (p : B → Bool) (f : A → B) (xs : List A) → tally p (map f xs) ≡ tally (λ x → p (f x)) xs
tally-map p f []       = refl
tally-map p f (x ∷ xs) with p (f x)
... | false = tally-map p f xs
... | true  = cong suc (tally-map p f xs)

tally-same : (p q : A → Bool) (xs : List A) → ({x : A} → x ∈ xs → p x ≡ q x) → tally p xs ≡ tally q xs
tally-same p q []       e = refl
tally-same p q (x ∷ xs) e with p x | q x | e (inl refl)
... | false | _ | refl = tally-same p q xs (λ m → e (inr m))
... | true  | _ | refl = cong suc (tally-same p q xs (λ m → e (inr m)))

count-known : (n : Nat) (p : Bits (suc n) → Bool) (b : Bool) (σ : Partial n) → count (suc n) p (just b , σ) ≡ count n (λ ρ → p (b , ρ)) σ
count-known n p b σ = tally-map p (b ,_) (fill n σ)

count-open : (n : Nat) (p : Bits (suc n) → Bool) (σ : Partial n)
           → count (suc n) p (nothing , σ) ≡ count n (λ ρ → p (false , ρ)) σ + count n (λ ρ → p (true , ρ)) σ
count-open n p σ = trans (tally-++ p (map (false ,_) (fill n σ)) _) (count-known n p false σ +≡ count-known n p true σ)

-- Dividing a region at a bit that isn't known divides every count.
count-split : (n : Nat) (p : Bits n → Bool) (σ : Partial n) (i : Var n) → known n i σ ≡ nothing
            → count n p σ ≡ count n p (put n i false σ) + count n p (put n i true σ)
count-split (suc n) p (.nothing , σ) (inl _) refl = tally-++ p (map (false ,_) (fill n σ)) _
count-split (suc n) p (just b , σ)   (inr i) e    = trans (count-known n p b σ)
  (trans (count-split n _ σ i e) (sym (count-known n p b _ +≡ count-known n p b _)))
count-split (suc n) p (nothing , σ)  (inr i) e    = trans (count-open n p σ)
  (trans (count-split n _ σ i e +≡ count-split n _ σ i e) (trans
    (inner (count n (λ ρ → p (false , ρ)) (put n i false σ)) (count n (λ ρ → p (false , ρ)) (put n i true σ))
           (count n (λ ρ → p (true , ρ)) (put n i false σ)) (count n (λ ρ → p (true , ρ)) (put n i true σ)))
    (sym (count-open n p _ +≡ count-open n p _))))

always : A → Bool
always _ = true

-- The size of a region comes from the bits that aren't read, and from nothing else.
region-size : (n : Nat) (σ : Partial n) → count n always σ ≡ twice^ (free n σ)
region-size zero    σ             = refl
region-size (suc n) (nothing , σ) = trans (count-open n always σ) (region-size n σ +≡ region-size n σ)
region-size (suc n) (just b , σ)  = trans (count-known n always b σ) (region-size n σ)

------------------------------------------------------------------------
-- The rows of the whole search, counted over its paths

sum : (A → Nat) → List A → Nat
sum g []       = zero
sum g (x ∷ xs) = g x + sum g xs

sum-++ : (g : A → Nat) (xs ys : List A) → sum g (xs ++ ys) ≡ sum g xs + sum g ys
sum-++ g []       ys = refl
sum-++ g (x ∷ xs) ys = trans (cong (g x +_) (sum-++ g xs ys)) (sym (+-assoc (g x) (sum g xs) (sum g ys)))

-- Does the program return a value that passes?
hit : (A → Bool) → Maybe A → Bool
hit p nothing  = false
hit p (just a) = p a

-- An answer that passes has its whole region, a failure nothing. A path that was stopped
-- has the rows for which the rest of the program returns such a value.
share : (n : Nat) → (A → Bool) → Path n A → Nat
share n p (σ , answer a)  = if (p a) zero (twice^ (free n σ))
share n p (σ , failure)   = zero
share n p (σ , waiting u) = count n (λ ρ → hit p (run n u ρ)) σ

private
  count-all : (n : Nat) (σ : Partial n) (b : Bool) → count n (λ _ → b) σ ≡ if b zero (twice^ (free n σ))
  count-all n σ true  = region-size n σ
  count-all n σ false = no-one (fill n σ)
    where
    no-one : (xs : List A) → tally (λ _ → false) xs ≡ zero
    no-one []       = refl
    no-one (_ ∷ xs) = no-one xs

  alone : (a : Nat) → a ≡ a + zero
  alone zero    = refl
  alone (suc a) = cong suc (alone a)

module _ (n : Nat) (p : A → Bool) where

  passing : Lazy n A → Bits n → Bool
  passing t ρ = hit p (run n t ρ)

  counted  : (f : Nat) (σ : Partial n) (t : Lazy n A) → count n (passing t) σ ≡ sum (share n p) (paths n f σ t)
  countedC : (m : Maybe Bool) (f : Nat) (σ : Partial n) (i : Var n) (l r : Lazy n A) → known n i σ ≡ m
           → count n (passing (read i l r)) σ ≡ sum (share n p) (pathsC m n f σ i l r)

  private
    turned : (i : Var n) (l r : Lazy n A) (b : Bool) (σ : Partial n) → ((ρ : Bits n) → Extends n σ ρ → at n i ρ ≡ b)
           → count n (passing (read i l r)) σ ≡ count n (passing (if b l r)) σ
    turned i l r b σ e = tally-same _ _ (fill n σ) λ {ρ} m → go b (e ρ (to (filled n σ ρ) m))
      where
      go : {ρ : Bits n} (b : Bool) → at n i ρ ≡ b → passing (read i l r) ρ ≡ passing (if b l r) ρ
      go {ρ} false h = cong (λ b → hit p (if b (run n l ρ) (run n r ρ))) h
      go {ρ} true  h = cong (λ b → hit p (if b (run n l ρ) (run n r ρ))) h

  counted f σ (leaf a)     = trans (count-all n σ (p a)) (alone _)
  counted f σ dead         = trans (count-all n σ false) (alone _)
  counted f σ (read i l r) = countedC (known n i σ) f σ i l r refl
  countedC (just false) f       σ i l r e = trans (turned i l r false σ λ ρ → agrees n σ ρ i e) (counted f σ l)
  countedC (just true)  f       σ i l r e = trans (turned i l r true  σ λ ρ → agrees n σ ρ i e) (counted f σ r)
  countedC nothing      zero    σ i l r e = alone _
  countedC nothing      (suc f) σ i l r e = trans (count-split n (passing (read i l r)) σ i e) (trans
    (trans (turned i l r false _ λ ρ → put-at n σ ρ i false) (counted f _ l) +≡
     trans (turned i l r true  _ λ ρ → put-at n σ ρ i true)  (counted f _ r))
    (sym (sum-++ (share n p) (paths n f (put n i false σ) l) _)))

-- All rows, however the paths end: the regions add up to the region of the start.
size-of : (n : Nat) → Path n A → Nat
size-of n (σ , _) = twice^ (free n σ)

all-counted  : (n f : Nat) (σ : Partial n) (t : Lazy n A) → sum (size-of n) (paths n f σ t) ≡ twice^ (free n σ)
all-countedC : (m : Maybe Bool) (n f : Nat) (σ : Partial n) (i : Var n) (l r : Lazy n A) → known n i σ ≡ m
             → sum (size-of n) (pathsC m n f σ i l r) ≡ twice^ (free n σ)
all-counted n f σ (leaf a)     = sym (alone _)
all-counted n f σ dead         = sym (alone _)
all-counted n f σ (read i l r) = all-countedC (known n i σ) n f σ i l r refl
all-countedC (just false) n f       σ i l r e = all-counted n f σ l
all-countedC (just true)  n f       σ i l r e = all-counted n f σ r
all-countedC nothing      n zero    σ i l r e = sym (alone _)
all-countedC nothing      n (suc f) σ i l r e = trans (sum-++ (size-of n) (paths n f (put n i false σ) l) _) (trans
  (all-counted n f _ l +≡ all-counted n f _ r) (halves (free-put n σ i false e) (free-put n σ i true e)))
  where
  less : Nat → Nat
  less zero    = zero
  less (suc k) = k
  halves : {k a b : Nat} → k ≡ suc a → k ≡ suc b → twice^ a + twice^ b ≡ twice^ k
  halves {k} {a} {b} g h = trans (refl {x = twice^ a} +≡ cong twice^ (trans (sym (cong less h)) (cong less g))) (sym (cong twice^ g))
