{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29F, the theorems, for all conditions, selections and weights, zero included. The product
-- is the sum of the row weights over CA27E's extensions, and so over the satisfying rows that show
-- the tuple. Its hidden factor is the same for every tuple.
module CA29F.Exact where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong)
open import Agda.Builtin.Nat using (_*_)
open import CA10C.Polynomials using (+-zero ; +-assoc ; *-distribˡ ; *-distribʳ ; *-assoc ; *-comm)
open import CA13H.Brute using (every ; both-bits)
open import CA13H.Enumerate using (listed ; extend)
open import CA13H.Language using (Val ; Problem ; All ; _⇔_)
open import CA13H.Store using (Store ; solve ; start)
open import CA15B.Count using (twice^)
open import CA15D.Rows using (Row ; map)
open import CA18H.Lists using (total)
open import CA21J.Tuples using (Selection ; picked)
open import CA24K.Classes using (as-row ; older ; mentions)
open import CA24K.Exact using (Attainable)
open import CA24K.Image using (nought)
open import CA27E.Exact using (weight-of ; extensions-exact)
open import CA27E.Extend using (extension ; extension′ ; extensions ; hidden ; unless-seen ; shown-bit ; turn-if)
open import CA29F.Weights

private variable
  A B : Set

private
  two : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  two refl refl = refl

  product : {a b c d : Nat} → a ≡ b → c ≡ d → a * c ≡ b * d
  product refl refl = refl

  total-map : (f : B → Nat) (g : A → B) (xs : List A) → total f (map g xs) ≡ total (λ x → f (g x)) xs
  total-map f g []       = refl
  total-map f g (x ∷ xs) = cong (f (g x) +_) (total-map f g xs)

  total-times : (f : A → Nat) (k : Nat) (xs : List A) → total (λ x → f x * k) xs ≡ total f xs * k
  total-times f k []       = refl
  total-times f k (x ∷ xs) = trans (cong (f x * k +_) (total-times f k xs)) (sym (*-distribʳ (f x) (total f xs) k))

  -- A sum over a list and a further bit, if the bit's weight is a factor
  total-bits : (g : A × Bool → Nat) (f : A → Nat) (p : Pair) → ((x : A) (b : Bool) → g (x , b) ≡ f x * chosen p b) → (xs : List A) → total g (each xs both-bits) ≡ total f xs * both p
  total-bits g f p h []       = refl
  total-bits g f p h (x ∷ xs) = trans (two (h x false) (two (h x true) (total-bits g f p h xs))) (trans (sym (+-assoc (f x * fst p) (f x * snd p) (total f xs * both p)))
    (trans (cong (_+ total f xs * both p) (sym (*-distribˡ (f x) (fst p) (snd p)))) (sym (*-distribʳ (f x) (total f xs) (both p)))))

  total-cong : (f g : A → Nat) → ((x : A) → f x ≡ g x) → (xs : List A) → total f xs ≡ total g xs
  total-cong f g h []       = refl
  total-cong f g h (x ∷ xs) = two (h x) (total-cong f g h xs)

------------------------------------------------------------------------
-- 1. THE PRODUCT IS THE SUM OVER ALL CHOICES of the hidden bits, for every tuple.

over-choices : (w j : Nat) (σ : Store w) (r : Row w j) (W : Weights w σ) (v : Val j) → total (λ c → row-weight w σ W (extension w j σ r v c)) (every (hidden w j σ r)) ≡ fibre w j σ r W v
over-choices zero    j σ             r W       v = refl
over-choices (suc w) j (σ , just h)  r W       v = over-choices w j σ (older w j h r) W v
over-choices (suc w) j (σ , nothing) r (W , p) v = by (mentions w j r)
  where
  o = older w j nought r
  of-bit : (b : Bool) → total (λ c → row-weight w σ W (extension w j σ o (turn-if b w j r v) c) * chosen p b) (every (hidden w j σ o)) ≡ seen b w j σ r W p v
  of-bit b = trans (total-times (λ c → row-weight w σ W (extension w j σ o (turn-if b w j r v) c)) (chosen p b) (every (hidden w j σ o))) (cong (_* chosen p b) (over-choices w j σ o W (turn-if b w j r v)))
  by : (m : Bool) → total (λ c → row-weight (suc w) (σ , nothing) (W , p) (extension′ m w j σ r v c)) (every (unless-seen m (hidden w j σ o))) ≡ fibre′ m w j σ r W p v
  by true  = of-bit (shown-bit w j r v)
  by false = trans (total-bits (λ c → row-weight (suc w) (σ , nothing) (W , p) (extension′ false w j σ r v c)) (λ c → row-weight w σ W (extension w j σ o v c)) p (λ _ _ → refl) (every (hidden w j σ o)))
    (cong (_* both p) (over-choices w j σ o W v))

-- The same as CA27E's sum over its list of extensions
fibre-right : (w j : Nat) (σ : Store w) (r : Row w j) (W : Weights w σ) (v : Val j) → fibre w j σ r W v ≡ weight-of w j σ r (row-weight w σ W) v
fibre-right w j σ r W v = trans (sym (over-choices w j σ r W v)) (sym (total-map (row-weight w σ W) (extension w j σ r v) (every (hidden w j σ r))))

------------------------------------------------------------------------
-- 2. The two factors. Two tuples differ in the first one only.

parted : (w j : Nat) (σ : Store w) (r : Row w j) (W : Weights w σ) (v : Val j) → fibre w j σ r W v ≡ fixed w j σ r W v * hidden-sum w j σ r W
parted zero    j σ             r W       v = refl
parted (suc w) j (σ , just h)  r W       v = parted w j σ (older w j h r) W v
parted (suc w) j (σ , nothing) r (W , p) v = by (mentions w j r)
  where
  o = older w j nought r
  H = hidden-sum w j σ o W
  to-the-front : (a b c : Nat) → (a * b) * c ≡ (a * c) * b
  to-the-front a b c = trans (*-assoc a b c) (trans (cong (a *_) (*-comm b c)) (sym (*-assoc a c b)))
  of-bit : (b : Bool) → seen b w j σ r W p v ≡ bit-of b w j σ r W p v * H
  of-bit b = trans (cong (_* chosen p b) (parted w j σ o W (turn-if b w j r v))) (to-the-front (fixed w j σ o W (turn-if b w j r v)) H (chosen p b))
  by : (m : Bool) → fibre′ m w j σ r W p v ≡ fixed′ m w j σ r W p v * if-hidden m p H
  by true  = of-bit (shown-bit w j r v)
  by false = trans (cong (_* both p) (parted w j σ o W v)) (*-assoc (fixed w j σ o W v) H (both p))

------------------------------------------------------------------------
-- 3. All rows of the store, and weights that are all one

whole-right : (w : Nat) (σ : Store w) (W : Weights w σ) → total (row-weight w σ W) (listed w σ) ≡ whole w σ W
whole-right zero    σ             W       = refl
whole-right (suc w) (σ , just h)  W       = trans (go (listed w σ)) (whole-right w σ W)
  where
  go : (xs : List (Val w)) → total (row-weight (suc w) (σ , just h) W) (each xs (extend w (just h))) ≡ total (row-weight w σ W) xs
  go []       = refl
  go (x ∷ xs) = cong (row-weight w σ W x +_) (go xs)
whole-right (suc w) (σ , nothing) (W , p) = trans (total-bits (row-weight (suc w) (σ , nothing) (W , p)) (row-weight w σ W) p (λ _ _ → refl) (listed w σ)) (cong (_* both p) (whole-right w σ W))

ones : (w : Nat) (σ : Store w) → Weights w σ
ones zero    σ             = tt
ones (suc w) (σ , just _)  = ones w σ
ones (suc w) (σ , nothing) = ones w σ , (1 , 1)

-- Then a tuple weighs as much as it has rows.
ones-count : (w j : Nat) (σ : Store w) (r : Row w j) (v : Val j) → fibre w j σ r (ones w σ) v ≡ twice^ (hidden w j σ r)
ones-count zero    j σ             r v = refl
ones-count (suc w) j (σ , just h)  r v = ones-count w j σ (older w j h r) v
ones-count (suc w) j (σ , nothing) r v = by (mentions w j r)
  where
  o = older w j nought r
  times-one : (n : Nat) → n * 1 ≡ n
  times-one n = trans (*-comm n 1) (+-zero n)
  of-bit : (b : Bool) → seen b w j σ r (ones w σ) (1 , 1) v ≡ twice^ (hidden w j σ o)
  of-bit true  = trans (times-one _) (ones-count w j σ o (turn-if true w j r v))
  of-bit false = trans (times-one _) (ones-count w j σ o v)
  by : (m : Bool) → fibre′ m w j σ r (ones w σ) (1 , 1) v ≡ twice^ (unless-seen m (hidden w j σ o))
  by true  = of-bit (shown-bit w j r v)
  by false = trans (*-distribˡ (fibre w j σ o (ones w σ) v) 1 1) (two (trans (times-one _) (ones-count w j σ o v)) (trans (times-one _) (ones-count w j σ o v)))

------------------------------------------------------------------------
-- 4. Against the conditions: `ds` are any conditions whose store is `σ`.

module _ (w j : Nat) (s : Selection w j) (ds : Problem w) (σ : Store w) (e : solve w ds ≡ just σ) (T : Table w) where

  -- What `tuple-weight` answers is the sum of the row weights over the extensions,
  tuple-weight-right : (v : Val j) → tuple-weight w j s ds T v ≡ just (total (row-weight w σ (taken w σ T)) (extensions w j σ (as-row w j s) v))
  tuple-weight-right v = trans (cong (in-store w j s T v) e) (cong just (fibre-right w j σ (as-row w j s) (taken w σ T) v))

  -- which are exactly the satisfying rows that show the tuple, if any row does. By CA27E each is there once.
  over-rows : (v : Val j) → Attainable w j s ds v → (θ : Val w) → θ ∈ extensions w j σ (as-row w j s) v ⇔ (All w θ ds × (picked w j s θ ≡ v))
  over-rows = extensions-exact w j s ds σ e

------------------------------------------------------------------------
-- 5. What such weights can't say. For two free names the products over the two diagonals are equal.

two-bits : Bool → Bool → Val 2
two-bits x y = (tt , x) , y

diagonals : (W : Weights 2 (start 2)) → let f = λ x y → row-weight 2 (start 2) W (two-bits x y) in f false false * f true true ≡ f false true * f true false
diagonals ((_ , (p , q)) , (r , s)) = trans (rearrange (1 * p) r (1 * q) s) (trans (cong ((1 * p) * (1 * q) *_) (*-comm r s)) (sym (rearrange (1 * p) s (1 * q) r)))
  where
  rearrange : (a b c d : Nat) → (a * b) * (c * d) ≡ (a * c) * (b * d)
  rearrange a b c d = trans (*-assoc a b (c * d)) (trans (cong (a *_) (trans (sym (*-assoc b c d)) (trans (cong (_* d) (*-comm b c)) (*-assoc c b d)))) (sym (*-assoc a c (b * d))))
