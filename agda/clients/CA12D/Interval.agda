{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12D, the payment relation and its direct solution. `Solution` is the whole
-- specification: x coins of one unit and y of two units pay t, with at most b and c
-- of them. Neither a search nor fuel occurs in this module.
module CA12D.Interval where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; _≅_; iso; to; from; Discrete; Dec; yes; no; unique; _≟_)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA11E.Price using (≤-prop)
open import CA12D.Numbers

------------------------------------------------------------------------
-- The specification

Payment : Set
Payment = Nat × Nat

Solution : (t b c : Nat) → Payment → Set
Solution t b c (x , y) = (x ≤ b) × (y ≤ c) × (x + twice y ≡ t)

------------------------------------------------------------------------
-- The solver. The second counts that solve it are an interval, so none is tried in vain.

-- The least y for which x = t - 2 y is at most b; and the greatest that c and t allow.
lowest : (t b : Nat) → Nat
lowest t b = halve (suc (t - b))

smaller : Bool → Nat → Nat → Nat
smaller true  m n = m
smaller false m n = n

highest : (t c : Nat) → Nat
highest t c = smaller (leq c (halve t)) c (halve t)

-- `n` payments, for y, y + 1, ...
payments : (t y n : Nat) → List Payment
payments t y zero    = []
payments t y (suc n) = (t - twice y , y) ∷ payments t (suc y) n

-- Whether there is a y at all is asked before anything is subtracted from t.
span : (t : Nat) (feasible : Bool) (low high : Nat) → List Payment
span t false low high = []
span t true  low high = payments t low (suc (high - low))

interval : (t b c : Nat) → List Payment
interval t b c = span t (leq (lowest t b) (highest t c)) (lowest t b) (highest t c)

------------------------------------------------------------------------
-- Both bounds, by what they are for

lowest-least : (t b y : Nat) → t ≤ b + twice y → lowest t b ≤ y
lowest-least t b y p = halve-least (t - b) y (minus-least t b (twice y) p)

lowest-covers : (t b y : Nat) → lowest t b ≤ y → t ≤ b + twice y
lowest-covers t b y p = minus-bounds t b (twice y) (halve-covers (t - b) y p)

private
  smaller-greatest : (m n y : Nat) → y ≤ m → y ≤ n → y ≤ smaller (leq m n) m n
  smaller-greatest m n y p q with leq m n
  ... | true  = p
  ... | false = q

  smaller-fits : (m n : Nat) → (smaller (leq m n) m n ≤ m) × (smaller (leq m n) m n ≤ n)
  smaller-fits m n with or-less m n
  ... | inl p = subst (λ b → (smaller b m n ≤ m) × (smaller b m n ≤ n)) (sym (leq-yes m n p)) (≤-refl m , p)
  ... | inr q = subst (λ b → (smaller b m n ≤ m) × (smaller b m n ≤ n)) (sym (leq-no m n q))
                  (≤-trans n (suc n) m (≤-suc n n (≤-refl n)) q , ≤-refl n)

highest-greatest : (t c y : Nat) → y ≤ c → twice y ≤ t → y ≤ highest t c
highest-greatest t c y p q = smaller-greatest c (halve t) y p (halve-greatest y t q)

highest-fits : (t c y : Nat) → y ≤ highest t c → (y ≤ c) × (twice y ≤ t)
highest-fits t c y p = let l , r = smaller-fits c (halve t) in
  ≤-trans y (highest t c) c p l , halve-fits y t (≤-trans y (highest t c) (halve t) p r)

-- The test only saves work: without it the count would come out as 0.
unguarded : (t low high : Nat) → span t (leq low high) low high ≡ payments t low (suc high - low)
unguarded t low high with or-less low high
... | inl p = trans (cong (λ g → span t g low high) (leq-yes low high p)) (cong (payments t low) (sym (suc-minus high low p)))
... | inr q = trans (cong (λ g → span t g low high) (leq-no low high q)) (cong (payments t low) (sym (none-left (suc high) low q)))

------------------------------------------------------------------------
-- Each solution, once

Only : Set → Set
Only A = (p q : A) → p ≡ q

private
  both≡ : {a b c d : Nat} → a ≡ c → b ≡ d → (a , b) ≡ (c , d)
  both≡ refl refl = refl

  _≟²_ : Discrete Payment
  (a , b) ≟² (c , d) with a ≟ c | b ≟ d
  ... | yes e | yes f = yes (both≡ e f)
  ... | no ¬e | _     = no λ e → ¬e (cong fst e)
  ... | _     | no ¬f = no λ e → ¬f (cong snd e)

  listed : (t y₀ n x y : Nat) → (x , y) ∈ payments t y₀ n → (y₀ ≤ y) × (suc y ≤ y₀ + n) × (t - twice y ≡ x)
  listed t y₀ (suc n) x y (inl e) =
    reflexive (cong snd e) ,
    subst (λ y → suc y ≤ y₀ + suc n) (cong snd e) (subst (suc y₀ ≤_) (sym (+-suc y₀ n)) (subst (_≤ y₀ + n) (+-zero y₀) (+-mono y₀ y₀ 0 n (≤-refl y₀) tt))) ,
    trans (cong (λ y → t - twice y) (sym (cong snd e))) (cong fst e)
  listed t y₀ (suc n) x y (inr m) = let p , q , e = listed t (suc y₀) n x y m in
    ≤-trans y₀ (suc y₀) y (≤-suc y₀ y₀ (≤-refl y₀)) p , subst (suc y ≤_) (sym (+-suc y₀ n)) q , e

  lists : (t y₀ n y : Nat) → y₀ ≤ y → suc y ≤ y₀ + n → (t - twice y , y) ∈ payments t y₀ n
  lists t y₀ zero    y p q = ⊥-elim (not-above y (≤-trans (suc y) y₀ y (subst (suc y ≤_) (+-zero y₀) q) p))
  lists t y₀ (suc n) y p q with y₀ ≟ y
  ... | yes e = inl (cong (λ y → t - twice y , y) e)
  ... | no ¬e = inr (lists t (suc y₀) n y (strict y₀ y p ¬e) (subst (suc y ≤_) (+-suc y₀ n) q))

  once : (t y₀ n : Nat) {v : Payment} → Only (v ∈ payments t y₀ n)
  once t y₀ (suc n) (inl p) (inl q) = cong inl (unique _≟²_ p q)
  once t y₀ (suc n) (inl p) (inr q) = ⊥-elim (not-above y₀ (subst (suc y₀ ≤_) (sym (cong snd p)) (fst (listed t (suc y₀) n _ _ q))))
  once t y₀ (suc n) (inr p) (inl q) = ⊥-elim (not-above y₀ (subst (suc y₀ ≤_) (sym (cong snd q)) (fst (listed t (suc y₀) n _ _ p))))
  once t y₀ (suc n) (inr p) (inr q) = cong inr (once t (suc y₀) n p q)

  up-to-high : (low high y : Nat) → low ≤ y → suc y ≤ low + (suc high - low) → y ≤ high
  up-to-high low high y p q with or-less low (suc high)
  ... | inl l = subst (suc y ≤_) (trans (+-comm low (suc high - low)) (minus-restores (suc high) low l)) q
  ... | inr g = ⊥-elim (not-above y (≤-trans (suc y) low y
                  (subst (suc y ≤_) (trans (cong (low +_) (none-left (suc high) low (≤-trans (suc high) (suc (suc high)) low (≤-suc high high (≤-refl high)) g))) (+-zero low)) q) p))

  from-low : (low high y : Nat) → low ≤ y → y ≤ high → suc y ≤ low + (suc high - low)
  from-low low high y p q = subst (suc y ≤_)
    (sym (trans (+-comm low (suc high - low)) (minus-restores (suc high) low (≤-suc low high (≤-trans low y high p q))))) q

solution-prop : (t b c : Nat) (v : Payment) → Only (Solution t b c v)
solution-prop t b c (x , y) (p , q , e) (p′ , q′ , e′) = three (≤-prop x b p p′) (≤-prop y c q q′) (unique _≟_ e e′)
  where
  three : {A B C : Set} {a a′ : A} {b b′ : B} {c c′ : C} → a ≡ a′ → b ≡ b′ → c ≡ c′ → (a , b , c) ≡ (a′ , b′ , c′)
  three refl refl refl = refl

found : (t b c : Nat) {v : Payment} → v ∈ interval t b c → Solution t b c v
found t b c {x , y} m =
  let l , u , e = listed t _ _ x y (subst (λ vs → (x , y) ∈ vs) (unguarded t (lowest t b) (highest t c)) m)
      fits-c , fits-t = highest-fits t c y (up-to-high (lowest t b) (highest t c) y l u)
  in subst (_≤ b) e (minus-least t (twice y) b (subst (t ≤_) (+-comm b (twice y)) (lowest-covers t b y l))) ,
     fits-c ,
     trans (cong (_+ twice y) (sym e)) (minus-restores t (twice y) fits-t)

finds : (t b c : Nat) {v : Payment} → Solution t b c v → v ∈ interval t b c
finds t b c {x , y} (p , q , e) = subst (λ vs → (x , y) ∈ vs) (sym (unguarded t low high))
  (subst (λ x → (x , y) ∈ payments t low (suc high - low)) back
    (lists t low (suc high - low) y above (from-low low high y above (highest-greatest t c y q fits))))
  where
  low = lowest t b
  high = highest t c
  above = lowest-least t b y (subst (_≤ b + twice y) e (+-mono x b (twice y) (twice y) p (≤-refl (twice y))))
  fits  = subst (twice y ≤_) e (+-mono 0 x (twice y) (twice y) tt (≤-refl (twice y)))
  back : t - twice y ≡ x
  back = trans (cong (_- twice y) (trans (sym e) (+-comm x (twice y)))) (plus-minus (twice y) x)

listed-once : (t b c : Nat) {v : Payment} → Only (v ∈ interval t b c)
listed-once t b c {v} = subst (λ vs → Only (v ∈ vs)) (sym (unguarded t (lowest t b) (highest t c))) (once t (lowest t b) _)

-- One position for each solution, and none for anything else.
interval≅ : (t b c : Nat) {v : Payment} → v ∈ interval t b c ≅ Solution t b c v
interval≅ t b c {v} = iso (found t b c) (finds t b c) (λ m → listed-once t b c _ m) (λ s → solution-prop t b c v _ s)

------------------------------------------------------------------------
-- What a client gets that asks for the mathematics: all solutions, the least number
-- of two-unit coins first, or a proof that there is none. There is no third case.

data Solved (t b c : Nat) : Set where
  solutions  : (v : Payment) (vs : List Payment) → ({w : Payment} → w ∈ (v ∷ vs) ≅ Solution t b c w) → Solved t b c
  impossible : ((v : Payment) → Solution t b c v → ⊥) → Solved t b c

classify : {t b c : Nat} (vs : List Payment) → ({w : Payment} → w ∈ vs ≅ Solution t b c w) → Solved t b c
classify []       h = impossible λ v s → from (h {v}) s
classify (v ∷ vs) h = solutions v vs h

solve : (t b c : Nat) → Solved t b c
solve t b c = classify (interval t b c) (interval≅ t b c)

-- The answer without its evidence.
payments-of : {t b c : Nat} → Solved t b c → List Payment
payments-of (solutions v vs _) = v ∷ vs
payments-of (impossible _)     = []

solve-lists : (t b c : Nat) → payments-of (solve t b c) ≡ interval t b c
solve-lists t b c = same (interval t b c) (interval≅ t b c)
  where
  same : (vs : List Payment) (h : {w : Payment} → w ∈ vs ≅ Solution t b c w) → payments-of (classify {t} {b} {c} vs h) ≡ vs
  same []       h = refl
  same (v ∷ vs) h = refl
