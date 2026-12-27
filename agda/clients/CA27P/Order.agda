{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27P, the theorems about `Merge`, for any solved blocks. Picking is indexing into the
-- table of all rows, in their order, each with the blocks that have it. A row's number and the
-- pick are inverse to each other. Blocks that share rows are included.
module CA27P.Order where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (each ; sym ; trans ; cong ; subst)
open import CA13H.Brute using (same ; every ; both-bits)
open import CA13H.Language using (Val)
open import CA13H.Store using (Form ; Store ; val)
open import CA14C.Program using (map)
open import CA27P.Merge

private variable
  A B X : Set
  n : Nat

------------------------------------------------------------------------
-- 1. The specification

has : (n : Nat) → Store n → Val n → Bool
has zero    σ       θ       = true
has (suc n) (σ , h) (θ , b) = has n σ θ && allows n h θ b

-- The labels of the blocks that have the row, in the order of the blocks
having : (n : Nat) → List (Solved n X) → Val n → List X
having n []             θ = []
having n ((σ , x) ∷ bs) θ = put-if (has n σ θ) x (having n bs θ)

Table : Nat → Set → Set
Table n X = List (Val n × List (Weighed X))

table-of : (n : Nat) → List (Solved n (Weighed X)) → List (Val n) → Table n X
table-of n bs = map (λ θ → θ , having n bs θ)

table : (n : Nat) → List (Solved n (Weighed X)) → Table n X
table n bs = table-of n bs (every n)

-- The row that the number falls in, if each row takes as many numbers as it weighs
at     : Table n X → Nat → Maybe (Spot n X)
at-one : Bool → Val n → List (Weighed X) → Table n X → Nat → Maybe (Spot n X)
at []             k = nothing
at ((θ , xs) ∷ t) k = at-one (k < weight xs) θ xs t k
at-one true  θ xs t k = just (spot θ xs k)
at-one false θ xs t k = at t (k - weight xs)

------------------------------------------------------------------------
-- 2. Numbers

private
  two : (f : A → A → B) {a a′ b b′ : A} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  same-just : {a b : A} → just a ≡ just b → a ≡ b
  same-just {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

  or-else : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  or-else true  = inl refl
  or-else false = inr refl

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  +-swap zero    b c = refl
  +-swap (suc a) b c = trans (cong suc (+-swap a b c)) (sym (+-suc b (a + c)))

  below-more : (f t k : Nat) → (k < f) ≡ true → (k < f + t) ≡ true
  below-more (suc f) t zero    e = refl
  below-more (suc f) t (suc k) e = below-more f t k e

  above : (f t k : Nat) → (k < f) ≡ false → (k < f + t) ≡ (k - f < t)
  above zero    t k       e = refl
  above (suc f) t (suc k) e = above f t k e

  less-both : (f t k : Nat) → (k - f) - t ≡ k - (f + t)
  less-both zero    t       k       = refl
  less-both (suc f) t       (suc k) = less-both f t k
  less-both (suc f) zero    zero    = refl
  less-both (suc f) (suc t) zero    = refl

  over : (f k : Nat) → (k < f) ≡ false → f + (k - f) ≡ k
  over zero    k       e = refl
  over (suc f) (suc k) e = cong suc (over f k e)

  add-below : (f t j : Nat) → (j < t) ≡ true → (f + j < f + t) ≡ true
  add-below zero    t j e = e
  add-below (suc f) t j e = add-below f t j e

  not-below : (f j : Nat) → (f + j < f) ≡ false
  not-below zero    j = refl
  not-below (suc f) j = not-below f j

  taken-back : (f j : Nat) → (f + j) - f ≡ j
  taken-back zero    j = refl
  taken-back (suc f) j = taken-back f j

------------------------------------------------------------------------
-- 3. One more unknown

-- What is left with a bit is what the blocks with that row carry.
going-having : (n : Nat) (bs : List (Solved (suc n) (Weighed X))) (θ : Val n) (b : Bool) → going n θ b (having n (map aside bs) θ) ≡ having (suc n) bs (θ , b)
going-having n []                       θ b = refl
going-having n (((σ , h) , w , x) ∷ bs) θ b = by (has n σ θ)
  where
  by : (c : Bool) → going n θ b (put-if c (heavier h w , h , w , x) (having n (map aside bs) θ)) ≡ put-if (c && allows n h θ b) (w , x) (having (suc n) bs (θ , b))
  by true  = cong (put-if (allows n h θ b) (w , x)) (going-having n bs θ b)
  by false = going-having n bs θ b

-- The two bits share the weight.
shared : (n : Nat) (bs : List (Solved (suc n) (Weighed X))) (θ : Val n)
       → weight (having n (map aside bs) θ) ≡ weight (having (suc n) bs (θ , false)) + weight (having (suc n) bs (θ , true))
shared n []                       θ = refl
shared n (((σ , h) , w , x) ∷ bs) θ = by (has n σ θ)
  where
  F = having (suc n) bs (θ , false)
  T = having (suc n) bs (θ , true)
  given : (h : Maybe (Form n)) → heavier h w + (weight F + weight T) ≡ weight (put-if (allows n h θ false) (w , x) F) + weight (put-if (allows n h θ true) (w , x) T)
  given nothing  = trans (+-assoc w w (weight F + weight T)) (trans (cong (w +_) (+-swap w (weight F) (weight T))) (sym (+-assoc w (weight F) (w + weight T))))
  given (just h) = one (val n θ h)
    where
    one : (c : Bool) → w + (weight F + weight T) ≡ weight (put-if (same false c) (w , x) F) + weight (put-if (same true c) (w , x) T)
    one false = sym (+-assoc w (weight F) (weight T))
    one true  = +-swap w (weight F) (weight T)
  by : (c : Bool) → weight (put-if c (heavier h w , h , w , x) (having n (map aside bs) θ))
     ≡ weight (put-if (c && allows n h θ false) (w , x) F) + weight (put-if (c && allows n h θ true) (w , x) T)
  by true  = trans (cong (heavier h w +_) (shared n bs θ)) (given h)
  by false = shared n bs θ

labels-having : (bs : List (Solved zero X)) → labels bs ≡ having zero bs tt
labels-having []       = refl
labels-having (b ∷ bs) = cong (snd b ∷_) (labels-having bs)

------------------------------------------------------------------------
-- 4. Picking is indexing.

pick-is : (n : Nat) (bs : List (Solved n (Weighed X))) (k : Nat) → pick n bs k ≡ at (table n bs) k
pick-is zero bs k = trans (cong (λ xs → if-below (k < weight xs) (spot tt xs k)) (labels-having bs)) (by (k < weight (having zero bs tt)))
  where
  by : (c : Bool) → if-below c (spot tt (having zero bs tt) k) ≡ at-one c tt (having zero bs tt) [] k
  by true  = refl
  by false = refl
pick-is {X = X} (suc n) bs k = trans (cong (narrow n) (pick-is n (map aside bs) k)) (all (every n) k)
  where
  all : (θs : List (Val n)) (k : Nat) → narrow n (at (table-of n (map aside bs) θs) k) ≡ at (table-of (suc n) bs (each θs both-bits)) k
  all []       k = refl
  all (θ ∷ θs) k = trans (cong (λ w → narrow n (at-one (k < w) θ S (table-of n (map aside bs) θs) k)) (shared n bs θ)) (by (or-else (k < f)))
    where
    S = having n (map aside bs) θ
    F = having (suc n) bs (θ , false)
    T = having (suc n) bs (θ , true)
    f = weight F
    t = weight T
    U = table-of n (map aside bs) θs
    rest : Table (suc n) X
    rest = table-of (suc n) bs (each θs both-bits)
    split : just (halves n θ S (going n θ false S) (weight (going n θ false S)) k) ≡ just (halves n θ S F f k)
    split = cong (λ xs → just (halves n θ S xs (weight xs) k)) (going-having n bs θ false)
    by : ((k < f) ≡ true) ⊎ ((k < f) ≡ false)
       → narrow n (at-one (k < f + t) θ S (table-of n (map aside bs) θs) k) ≡ at-one (k < f) (θ , false) F ((((θ , true) , T)) ∷ rest) k
    by (inl e) = trans (cong (λ c → narrow n (at-one c θ S U k)) (below-more f t k e)) (trans split
      (trans (cong (λ c → just (half c n θ S F f k)) e) (cong (λ c → at-one c (θ , false) F (((θ , true) , T) ∷ rest) k) (sym e))))
    by (inr e) = trans (cong (λ c → narrow n (at-one c θ S U k)) (above f t k e)) (trans (second (or-else (k - f < t)))
      (cong (λ c → at-one c (θ , false) F (((θ , true) , T) ∷ rest) k) (sym e)))
      where
      second : ((k - f < t) ≡ true) ⊎ ((k - f < t) ≡ false) → narrow n (at-one (k - f < t) θ S (table-of n (map aside bs) θs) k) ≡ at-one (k - f < t) (θ , true) T rest (k - f)
      second (inl d) = trans (cong (λ c → narrow n (at-one c θ S U k)) d) (trans split (trans (cong (λ c → just (half c n θ S F f k)) e)
        (trans (cong (λ xs → just (spot (θ , true) xs (k - f))) (going-having n bs θ true)) (cong (λ c → at-one c (θ , true) T rest (k - f)) (sym d)))))
      second (inr d) = trans (cong (λ c → narrow n (at-one c θ S U k)) d) (trans (cong (λ w → narrow n (at (table-of n (map aside bs) θs) (k - w))) (shared n bs θ))
        (trans (all θs (k - (f + t))) (trans (cong (at rest) (sym (less-both f t k))) (cong (λ c → at-one c (θ , true) T rest (k - f)) (sym d)))))

------------------------------------------------------------------------
-- 5. Numbers and rows are inverse to each other. A row that several blocks have takes several
-- numbers in a row, one for each block.

before-has : (n : Nat) (bs : List (Solved n (Weighed X))) (θ : Val n) → snd (before n bs θ) ≡ having n bs θ
before-has zero    bs θ       = labels-having bs
before-has (suc n) bs (θ , b) = trans (by b) (trans (cong (going n θ b) (before-has n (map aside bs) θ)) (going-having n bs θ b))
  where
  by : (b : Bool) → snd (further n θ b (before n (map aside bs) θ)) ≡ going n θ b (snd (before n (map aside bs) θ))
  by false = refl
  by true  = refl

private
  further-low : (n : Nat) (bs : List (Solved (suc n) (Weighed X))) (θ : Val n) → fst (before (suc n) bs (θ , true)) ≡ fst (before n (map aside bs) θ) + weight (having (suc n) bs (θ , false))
  further-low n bs θ = cong (λ xs → fst (before n (map aside bs) θ) + weight xs) (trans (cong (going n θ false) (before-has n (map aside bs) θ)) (going-having n bs θ false))

-- From the row's number on, as many numbers as the row weighs give the row.
number-row : (n : Nat) (bs : List (Solved n (Weighed X))) (θ : Val n) (j : Nat) → (j < weight (having n bs θ)) ≡ true
           → pick n bs (fst (before n bs θ) + j) ≡ just (spot θ (having n bs θ) j)
number-row zero    bs θ j e = trans (cong (λ xs → if-below (j < weight xs) (spot tt xs j)) (labels-having bs)) (cong (λ c → if-below c (spot tt (having zero bs tt) j)) e)
number-row (suc n) bs (θ , false) j e = trans (cong (narrow n) (number-row n (map aside bs) θ j (trans (cong (j <_) (shared n bs θ)) (below-more (weight (having (suc n) bs (θ , false))) (weight (having (suc n) bs (θ , true))) j e))))
  (trans (cong (λ xs → just (halves n θ (having n (map aside bs) θ) xs (weight xs) j)) (going-having n bs θ false))
    (cong (λ c → just (half c n θ (having n (map aside bs) θ) (having (suc n) bs (θ , false)) (weight (having (suc n) bs (θ , false))) j)) e))
number-row (suc n) bs (θ , true) j e = trans (cong (λ i → narrow n (pick n (map aside bs) i)) (trans (cong (_+ j) (further-low n bs θ)) (+-assoc (fst (before n (map aside bs) θ)) f j)))
  (trans (cong (narrow n) (number-row n (map aside bs) θ (f + j) (trans (cong (f + j <_) (shared n bs θ)) (add-below f _ j e))))
  (trans (cong (λ xs → just (halves n θ S xs (weight xs) (f + j))) (going-having n bs θ false))
  (trans (cong (λ c → just (half c n θ S F f (f + j))) (not-below f j))
  (cong just (trans (cong (λ xs → spot (θ , true) xs ((f + j) - f)) (going-having n bs θ true)) (cong (spot (θ , true) (having (suc n) bs (θ , true))) (taken-back f j)))))))
  where
  S = having n (map aside bs) θ
  F = having (suc n) bs (θ , false)
  f = weight F

-- What a pick gives: the row has these blocks, and the number is the row's own plus `left`.
record Right (n : Nat) (bs : List (Solved n (Weighed X))) (k : Nat) (s : Spot n X) : Set where
  field
    blocks : there s ≡ having n bs (bits s)
    inside : (left s < weight (there s)) ≡ true
    number : fst (before n bs (bits s)) + left s ≡ k
open Right public

pick-right : (n : Nat) (bs : List (Solved n (Weighed X))) (k : Nat) (s : Spot n X) → pick n bs k ≡ just s → Right n bs k s
pick-right {X = X} zero bs k s = by (or-else (k < weight (labels bs)))
  where
  by : ((k < weight (labels bs)) ≡ true) ⊎ ((k < weight (labels bs)) ≡ false) → pick zero bs k ≡ just s → Right zero bs k s
  by (inl c) e = subst (Right zero bs k) (same-just (trans (sym (cong (λ b → if-below b (spot tt (labels bs) k)) c)) e))
    record { blocks = labels-having bs ; inside = c ; number = refl }
  by (inr c) e with trans (sym (cong (λ b → if-below b (spot tt (labels bs) k)) c)) e
  ... | ()
pick-right {X = X} (suc n) bs k s = go (pick n (map aside bs) k) refl
  where
  go : (o : Maybe (Spot n (Later n X))) → pick n (map aside bs) k ≡ o → narrow n o ≡ just s → Right (suc n) bs k s
  go (just (spot θ S i)) q e = by (or-else (i < f′))
    where
    r = pick-right n (map aside bs) k (spot θ S i) q
    F = having (suc n) bs (θ , false)
    T = having (suc n) bs (θ , true)
    f′ = weight (going n θ false S)
    low : going n θ false S ≡ F
    low = trans (cong (going n θ false) (blocks r)) (going-having n bs θ false)
    high : going n θ true S ≡ T
    high = trans (cong (going n θ true) (blocks r)) (going-having n bs θ true)
    inside-both : (i < weight F + weight T) ≡ true
    inside-both = trans (cong (i <_) (sym (trans (cong weight (blocks r)) (shared n bs θ)))) (inside r)
    by : ((i < f′) ≡ true) ⊎ ((i < f′) ≡ false) → Right (suc n) bs k s
    by (inl c) = subst (Right (suc n) bs k) (trans (sym (cong (λ b → half b n θ S (going n θ false S) f′ i) c)) (same-just e)) record { blocks = low ; inside = c ; number = number r }
    by (inr c) = subst (Right (suc n) bs k) (trans (sym (cong (λ b → half b n θ S (going n θ false S) f′ i) c)) (same-just e)) record
      { blocks = high
      ; inside = trans (two (λ a b → a < b) (cong (i -_) (cong weight low)) (cong weight high)) (trans (sym (above (weight F) (weight T) i (trans (cong (λ xs → i < weight xs) (sym low)) c))) inside-both)
      ; number = trans (cong (_+ (i - f′)) (trans (further-low n bs θ) (cong (λ xs → fst (before n (map aside bs) θ) + weight xs) (sym low))))
          (trans (+-assoc (fst (before n (map aside bs) θ)) f′ (i - f′)) (trans (cong (fst (before n (map aside bs) θ) +_) (over f′ i c)) (number r))) }

------------------------------------------------------------------------
-- 6. How many numbers there are

in-all : Table n X → Nat
in-all []             = 0
in-all ((_ , xs) ∷ t) = weight xs + in-all t

total-is : (n : Nat) (bs : List (Solved n (Weighed X))) → total n bs ≡ in-all (table n bs)
total-is zero    bs = trans (cong weight (labels-having bs)) (end (weight (having zero bs tt)))
  where
  end : (a : Nat) → a ≡ a + 0
  end zero    = refl
  end (suc a) = cong suc (end a)
total-is (suc n) bs = trans (total-is n (map aside bs)) (all (every n))
  where
  all : (θs : List (Val n)) → in-all (table-of n (map aside bs) θs) ≡ in-all (table-of (suc n) bs (each θs both-bits))
  all []       = refl
  all (θ ∷ θs) = trans (two _+_ (shared n bs θ) (all θs)) (+-assoc (weight (having (suc n) bs (θ , false))) _ _)
