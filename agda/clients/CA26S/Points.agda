{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26S: the numbered points are CA25L's list of solutions, for all worths, targets and
-- bounds, and what is needed later about stretches of points.
module CA26S.Points where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_; ≤-refl; ≤-suc)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.General using (size)
open import CA24G.Runs using (sift)
open import CA25L.Draws using (Solves₂)
open import CA25L.Enumerate
open import CA25L.Right using (step-worth; line₂-lists)
open import CA26S.Line

------------------------------------------------------------------------
-- Arithmetic

only-one : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
only-one zero    zero    p q = refl
only-one (suc m) (suc n) p q = cong suc (only-one m n p q)

private
  taken-twice : (x p q : Nat) → x - p - q ≡ x - (p + q)
  taken-twice x       zero    q = refl
  taken-twice zero    (suc p) q = nothing-left 0 q tt
  taken-twice (suc x) (suc p) q = taken-twice x p q

  -- One group more
  quotient-more : (n k : Nat) → suc k ≤ n → quotient n k ≡ suc (quotient (n - suc k) k)
  quotient-more n k l = only-one (quotient n k) (suc (quotient (n - suc k) k)) (up (quotient n k) refl) (quotient-greatest n k (suc (quotient (n - suc k) k))
      (subst (suc (quotient (n - suc k) k) * suc k ≤_) (restores n (suc k) l) (+-mono (suc k) (suc k) (quotient (n - suc k) k * suc k) (n - suc k) (≤-refl (suc k)) (quotient-fits (n - suc k) k (quotient (n - suc k) k) (≤-refl (quotient (n - suc k) k))))))
    where
    up : (h : Nat) → h ≡ quotient n k → h ≤ suc (quotient (n - suc k) k)
    up zero    q = tt
    up (suc h) q = quotient-greatest (n - suc k) k h (≤-cancel (suc k) (h * suc k) (n - suc k)
      (subst (suc h * suc k ≤_) (sym (restores n (suc k) l)) (quotient-fits n k (suc h) (reflexive q))))

  quotient-none : (n k : Nat) → suc n ≤ suc k → quotient n k ≡ 0
  quotient-none n k l = by (quotient n k) refl
    where
    by : (h : Nat) → h ≡ quotient n k → h ≡ 0
    by zero    q = refl
    by (suc h) q = ⊥-elim (never n (≤-trans (suc n) (suc h * suc k) n (≤-trans (suc n) (suc k) (suc h * suc k) l (subst (suc k ≤_) (+-comm (h * suc k) (suc k)) (more (h * suc k) (suc k))))
      (quotient-fits n k (suc h) (reflexive q))))

  smaller-more : (m n : Nat) → smaller (suc m) (suc n) ≡ suc (smaller m n)
  smaller-more m n = by (m ≤ᵇ n)
    where
    by : (d : Bool) → choose d (suc m) (suc n) ≡ suc (choose d m n)
    by true  = refl
    by false = refl

  smaller-none : (m : Nat) → smaller m 0 ≡ 0
  smaller-none m = only-one (smaller m 0) 0 (snd (smaller-fits m 0 (smaller m 0) (≤-refl (smaller m 0)))) tt

------------------------------------------------------------------------
-- Stretches

module _ (x y k j : Nat) where

  stretch-++ : (a n o : Nat) → stretch x y k j a (n + o) ≡ stretch x y k j a n ++ stretch x y k j (a + n) o
  stretch-++ a zero    o = cong (λ i → stretch x y k j i o) (sym (+-zero a))
  stretch-++ a (suc n) o = cong (point x y k j a ∷_) (trans (stretch-++ (suc a) n o) (cong (λ i → stretch x y k j (suc a) n ++ stretch x y k j i o) (sym (+-suc a n))))

  stretch-size : (a n : Nat) → size (stretch x y k j a n) ≡ n
  stretch-size a zero    = refl
  stretch-size a (suc n) = cong suc (stretch-size (suc a) n)

  module _ (P : Nat × Nat → Bool) where

    sift-all : (a n : Nat) → ((i : Nat) → a ≤ i → suc i ≤ a + n → P (point x y k j i) ≡ true) → sift P (stretch x y k j a n) ≡ stretch x y k j a n
    sift-all a zero    h = refl
    sift-all a (suc n) h = trans (cong (λ d → choose d (point x y k j a ∷ sift P (stretch x y k j (suc a) n)) (sift P (stretch x y k j (suc a) n))) (h a (≤-refl a) (subst (suc a ≤_) (sym (+-suc a n)) (subst (a ≤_) (+-comm n a) (more n a)))))
      (cong (point x y k j a ∷_) (sift-all (suc a) n λ i l u → h i (≤-trans a (suc a) i (more 1 a) l) (subst (suc i ≤_) (sym (+-suc a n)) u)))

    sift-none : (a n : Nat) → ((i : Nat) → a ≤ i → suc i ≤ a + n → P (point x y k j i) ≡ false) → sift P (stretch x y k j a n) ≡ []
    sift-none a zero    h = refl
    sift-none a (suc n) h = trans (cong (λ d → choose d (point x y k j a ∷ sift P (stretch x y k j (suc a) n)) (sift P (stretch x y k j (suc a) n))) (h a (≤-refl a) (subst (suc a ≤_) (sym (+-suc a n)) (subst (a ≤_) (+-comm n a) (more n a)))))
      (sift-none (suc a) n λ i l u → h i (≤-trans a (suc a) i (more 1 a) l) (subst (suc i ≤_) (sym (+-suc a n)) u))

sift-++ : {A : Set} (P : A → Bool) (vs ws : List A) → sift P (vs ++ ws) ≡ sift P vs ++ sift P ws
sift-++ P []       ws = refl
sift-++ P (v ∷ vs) ws = by (P v)
  where
  by : (d : Bool) → choose d (v ∷ sift P (vs ++ ws)) (sift P (vs ++ ws)) ≡ choose d (v ∷ sift P vs) (sift P vs) ++ sift P ws
  by true  = cong (v ∷_) (sift-++ P vs ws)
  by false = sift-++ P vs ws

size-++ : {A : Set} (vs ws : List A) → size (vs ++ ws) ≡ size vs + size ws
size-++ []       ws = refl
size-++ (v ∷ vs) ws = cong suc (size-++ vs ws)

------------------------------------------------------------------------
-- CA25L's list is the points

private
  -- The same points, each from the one before
  walked : (k j x y n : Nat) → List (Nat × Nat)
  walked k j x y zero    = []
  walked k j x y (suc n) = (x , y) ∷ walked k j (x - suc k) (y + suc j) n

  walked-is : (k j x y a n : Nat) → walked k j (x - a * suc k) (y + a * suc j) n ≡ stretch x y k j a n
  walked-is k j x y a zero    = refl
  walked-is k j x y a (suc n) = cong (point x y k j a ∷_) (trans
    (trans (cong (λ u → walked k j u (y + a * suc j + suc j) n) (trans (taken-twice x (a * suc k) (suc k)) (cong (x -_) (+-comm (a * suc k) (suc k)))))
           (cong (λ v → walked k j (x - suc a * suc k) v n) (trans (+-assoc y (a * suc j) (suc j)) (cong (y +_) (+-comm (a * suc j) (suc j))))))
    (walked-is k j x y (suc a) n))

module _ (e m t b c : Nat) where
  open Coins e m
  open Target t b c

  private
    k j : Nat
    k = period
    j = gain - 1

    gain-is : gain ≡ suc j
    gain-is = by gain (step-worth e m)
      where
      by : (g : Nat) → suc period * suc e ≡ g * suc m → g ≡ suc (g - 1)
      by zero    ()
      by (suc g) q = refl

    -- How many follow
    after : Nat → Nat → Nat
    after x y = smaller (quotient x k) (quotient (c - y) j)

    go-is : (n x y : Nat) → x ≤ n → go n x y ≡ choose (y ≤ᵇ c) (walked k j x y (suc (after x y))) []
    go-is n x y g = cong (λ vs → choose (y ≤ᵇ c) ((x , y) ∷ vs) []) (on (suc k ≤ᵇ x) (tested (suc k) x) n g)
      where
      next : Nat → Nat → List (Nat × Nat)
      next u v = walked k j (x - suc k) (y + suc j) (smaller u v)
      on : (d : Bool) → Means (suc k) x d → (n : Nat) → x ≤ n → more-of d n x y ≡ next (quotient x k) (quotient (c - y) j)
      on false l n       g = sym (cong (λ u → next u (quotient (c - y) j)) (quotient-none x k l))
      on true  l zero    g = ⊥-elim (never 0 (≤-trans 1 x 0 (≤-trans 1 (suc k) x tt l) g))
      on true  l (suc n) g = trans (cong (λ h → go n (x - suc k) (y + h)) gain-is)
        (trans (go-is n (x - suc k) (y + suc j) fewer) (room ((y + suc j) ≤ᵇ c) (tested (y + suc j) c)))
        where
        fewer : x - suc k ≤ n
        fewer = difference-least x (suc k) n (≤-trans x (suc n) (suc k + n) g (more k n))
        left≡ : c - (y + suc j) ≡ c - y - suc j
        left≡ = sym (taken-twice c y (suc j))
        room : (d : Bool) → Means (y + suc j) c d → choose d (walked k j (x - suc k) (y + suc j) (suc (after (x - suc k) (y + suc j)))) [] ≡ next (quotient x k) (quotient (c - y) j)
        room true  r = sym (trans (cong (λ u → next u (quotient (c - y) j)) (quotient-more x k l)) (trans (cong (next (suc (quotient (x - suc k) k))) (quotient-more (c - y) j enough))
          (cong (walked k j (x - suc k) (y + suc j)) (trans (smaller-more (quotient (x - suc k) k) (quotient (c - y - suc j) j)) (cong (λ z → suc (smaller (quotient (x - suc k) k) (quotient z j))) (sym left≡))))))
          where
          enough : suc j ≤ c - y
          enough = ≤-cancel y (suc j) (c - y) (subst (y + suc j ≤_) (sym (restores c y (≤-trans y (y + suc j) c (subst (y ≤_) (+-comm (suc j) y) (more (suc j) y)) r))) r)
        room false r = sym (trans (cong (next (quotient x k)) (quotient-none (c - y) j few)) (cong (walked k j (x - suc k) (y + suc j)) (smaller-none (quotient x k))))
          where
          few : suc (c - y) ≤ suc j
          few = difference-least c y j (≤-cancel 1 c (y + j) (subst (suc c ≤_) (+-suc y j) r))

  points-are : points (prepare e m t b c) ≡ line₂ e m t b c
  points-are = by (look period top)
    where
    by : (r : Maybe Nat) → points (started e m t b c k j r) ≡ from-first r
    by nothing  = refl
    by (just x) = trans (on (others x ≤ᵇ c)) (sym (go-is x x (others x) (≤-refl x)))
      where
      on : (d : Bool) → points (choose d (found x (others x) k j (after x (others x))) none) ≡ choose d (walked k j x (others x) (suc (after x (others x)))) []
      on true  = trans (sym (walked-is k j x (others x) 0 (suc (after x (others x))))) (cong (λ y → walked k j x y (suc (after x (others x)))) (+-zero (others x)))
      on false = refl

  -- All of the points keep the bounds, and none needs more x than there is.
  Fits : Found → Set
  Fits none              = ⊤
  Fits (found x y k j n) = (x ≤ b) × ((n * suc k ≤ x) × (y + n * suc j ≤ c))

  fits : Fits (prepare e m t b c)
  fits = by (look period top) points-are
    where
    by : (r : Maybe Nat) → points (started e m t b c k j r) ≡ line₂ e m t b c → Fits (started e m t b c k j r)
    by nothing  q = tt
    by (just x) = on (others x ≤ᵇ c) (tested (others x) c)
      where
      y = others x
      n = after x y
      both : (n ≤ quotient x k) × (n ≤ quotient (c - y) j)
      both = smaller-fits (quotient x k) (quotient (c - y) j) n (≤-refl n)
      on : (d : Bool) → Means y c d → points (choose d (found x y k j n) none) ≡ line₂ e m t b c → Fits (choose d (found x y k j n) none)
      on false l q = tt
      on true  l q = fst (fst (snd (line₂-lists e m t b c)) (x , y + 0) (subst ((x , y + 0) ∈_) q (inl refl)))
        , quotient-fits x k n (fst both)
        , subst (y + n * suc j ≤_) (restores c y l) (+-mono y y (n * suc j) (c - y) (≤-refl y) (quotient-fits (c - y) j n (snd both)))

  -- One step takes and gives the same worth.
  Worth : Found → Set
  Worth none              = ⊤
  Worth (found x y k j n) = suc k * suc e ≡ suc j * suc m

  worth : Worth (prepare e m t b c)
  worth = by (look period top)
    where
    by : (r : Maybe Nat) → Worth (started e m t b c k j r)
    by nothing  = tt
    by (just x) = on (others x ≤ᵇ c)
      where
      on : (d : Bool) → Worth (choose d (found x (others x) k j (after x (others x))) none)
      on true  = trans (step-worth e m) (cong (_* suc m) gain-is)
      on false = tt
