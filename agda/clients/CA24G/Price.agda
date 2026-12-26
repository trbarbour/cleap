{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24G, the arithmetic, without a generated program: x ones and y coins worth a = m + 1
-- that make t. The price of a pair is what the two draws take from the fuel, and it doesn't
-- fall from one solution to the next if a is 2 or more, for all bounds.
module CA24G.Price where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws
open import CA13D.Threshold using (due; due-mono; solutions; Feasible; feasible; solutions-from)
open import CA13D.General using (payments; covered)
open import CA24G.Runs

-- One draw goes down from n to u, and pays once more if u isn't the last number.
toll : Nat → Nat → Nat
toll n u = (n - u) + sign u

price : (b c : Nat) → Nat × Nat → Nat
price b c (x , y) = toll b x + toll c y

private
  toll-whole : (n u : Nat) → u ≤ n → u + toll n u ≡ n + sign u
  toll-whole n u l = trans (sym (+-assoc u (n - u) (sign u))) (cong (_+ sign u) (restores n u l))

  toll-small : (n u : Nat) → u ≤ n → toll n u ≤ n
  toll-small n zero    l = reflexive (+-zero n)
  toll-small n (suc u) l = ≤-cancel u (toll n (suc u)) n (≤-cancel 1 (u + toll n (suc u)) (u + n)
    (subst (_≤ suc (u + n)) (sym (toll-whole n (suc u) l)) (subst (_≤ suc (u + n)) (+-comm 1 n) (more u n))))

-- This is what CA13D's draw takes: a number u is reached with g left of the fuel f.
draw-price : {A : Set} (K : Nat → Nat → Outcome A) (f n : Nat) (v : A) → v ∈ answers (draw f n K)
           → Σ Nat λ u → Σ Nat λ g → (u ≤ n) × (f ≡ g + toll n u) × (v ∈ answers (K u g))
draw-price K f n v i = by (drawn-to K f n i)
  where
  by : Drawn f n K v → Σ Nat λ u → Σ Nat λ g → (u ≤ n) × (f ≡ g + toll n u) × (v ∈ answers (K u g))
  by (u , g , l , e , j) = u , g , l , +-cancel u (trans (+-comm u f) (trans e (trans (cong (g +_) (sym (toll-whole n u l)))
    (arrange (g ∷ u ∷ toll n u ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl)))) , j

-- CA13D's charge is this price with the target added.
charged : (m t b c x y : Nat) → Solves m t b c x y → charge m b c x y ≡ t + price b c (x , y)
charged m t b c x y (l , k , e) = trans (arrange (b ∷ c ∷ y * m ∷ sign x ∷ sign y ∷ []) (# 0 ⊕ # 1 ⊕ (# 2 ⊕ (# 3 ⊕ # 4))) (# 2 ⊕ ((# 0 ⊕ # 3) ⊕ (# 1 ⊕ # 4))) refl)
  (trans (cong (y * m +_) (trans (cong (_+ (c + sign y)) (sym (toll-whole b x l))) (cong ((x + toll b x) +_) (sym (toll-whole c y k)))))
  (trans (arrange (y * m ∷ x ∷ toll b x ∷ y ∷ toll c y ∷ []) (# 0 ⊕ ((# 1 ⊕ # 2) ⊕ (# 3 ⊕ # 4))) ((# 1 ⊕ (# 3 ⊕ # 0)) ⊕ (# 2 ⊕ # 4)) refl)
    (cong (_+ price b c (x , y)) (trans (cong (x +_) (sym (*-suc y m))) e))))

price-small : (b c x y : Nat) → x ≤ b → y ≤ c → price b c (x , y) ≤ b + c
price-small b c x y l k = +-mono (toll b x) b (toll c y) c (toll-small b x l) (toll-small c y k)

------------------------------------------------------------------------
-- All solutions, with the most ones first: CA13D's list, for any coin

line : (m t b c : Nat) → List (Nat × Nat)
line m t b c = payments m t (solutions m t b c)

module _ (m t b c : Nat) where
  private
    enough : answers (request m t b c (b + c)) ≡ line m t b c
    enough = cong answers (covered m t b c (b + c) (≤-refl (b + c)))

  line-to : (v : Nat × Nat) → v ∈ line m t b c → Solves m t b c (fst v) (snd v)
  line-to v i = fst (request-to m t b c (b + c) (fst v) (snd v) (subst (v ∈_) (sym enough) i))

  line-from : (v : Nat × Nat) → Solves m t b c (fst v) (snd v) → v ∈ line m t b c
  line-from v s = subst (v ∈_) enough (request-from m t b c (b + c) (fst v) (snd v)
    (s , subst (_≤ t + (b + c)) (sym (charged m t b c (fst v) (snd v) s)) (+-mono t t _ (b + c) (≤-refl t) (price-small b c (fst v) (snd v) (fst s) (fst (snd s))))))

  line-ordered : Ordered (line m t b c)
  line-ordered = subst Ordered enough (request-ordered m t b c (b + c))

  -- The two draws return what the fuel pays for, in the order of the line, each once, for
  -- every coin, also for one worth 1.
  request-sifted : (fuel : Nat) → answers (request m t b c fuel) ≡ sift (within (price b c) fuel) (line m t b c)
  request-sifted fuel = one-order _ _ (request-ordered m t b c fuel) (sift-ordered (line m t b c) line-ordered) into back
    where
    P : Nat × Nat → Bool
    P = within (price b c) fuel
    sift-ordered : (vs : List (Nat × Nat)) → Ordered vs → Ordered (sift P vs)
    sift-ordered []       o       = tt
    sift-ordered (v ∷ vs) (l , o) = by (P v)
      where
      by : (d : Bool) → Ordered (choose d (v ∷ sift P vs) (sift P vs))
      by true  = (λ w i → l w (fst (in-sift-to (price b c) fuel w vs i))) , sift-ordered vs o
      by false = sift-ordered vs o
    into : (v : Nat × Nat) → v ∈ answers (request m t b c fuel) → v ∈ sift P (line m t b c)
    into v i = in-sift-from (price b c) fuel v (line m t b c) (line-from v (fst a))
      (≤-cancel t _ fuel (subst (_≤ t + fuel) (charged m t b c (fst v) (snd v) (fst a)) (snd a)))
      where
      a : Affords m t b c fuel (fst v) (snd v)
      a = request-to m t b c fuel (fst v) (snd v) i
    back : (v : Nat × Nat) → v ∈ sift P (line m t b c) → v ∈ answers (request m t b c fuel)
    back v i = request-from m t b c fuel (fst v) (snd v) (s , subst (_≤ t + fuel) (sym (charged m t b c (fst v) (snd v) s)) (+-mono t t _ fuel (≤-refl t) (snd j)))
      where
      j : (v ∈ line m t b c) × (price b c v ≤ fuel)
      j = in-sift-to (price b c) fuel v (line m t b c) i
      s : Solves m t b c (fst v) (snd v)
      s = line-to v (fst j)

------------------------------------------------------------------------
-- The price along the line, for a coin worth 2 or more

module _ (p t b c : Nat) where
  private
    m = suc p

    due-is : (v : Nat × Nat) → Solves m t b c (fst v) (snd v) → due m t b c (snd v) ≡ t + price b c v
    due-is v s = trans (cong (λ x → charge m b c x (snd v)) (sym (snd (feasible m t b c (fst v) (snd v) s)))) (charged m t b c (fst v) (snd v) s)

  -- The solution with more coins is never cheaper.
  price-mono : (v w : Nat × Nat) → Solves m t b c (fst v) (snd v) → Solves m t b c (fst w) (snd w) → snd v ≤ snd w → price b c v ≤ price b c w
  price-mono v w s r l = ≤-cancel t (price b c v) (price b c w) (subst (_≤ t + price b c w) (due-is v s) (subst (due m t b c (snd v) ≤_) (due-is w r) (due-mono p t b c (snd v) (snd w) l)))

  private
    -- A solution that comes later has no fewer coins, since it has no more ones.
    more-coins : (v w : Nat × Nat) → Solves m t b c (fst v) (snd v) → Solves m t b c (fst w) (snd w) → Before v w → snd v ≤ snd w
    more-coins (x , y) (x′ , y′) (_ , _ , e) (_ , _ , e′) o = by (y ≤ᵇ y′) (tested y y′)
      where
      fewer : Before (x , y) (x′ , y′) → x′ ≤ x
      fewer (inl l)       = ≤-trans x′ (suc x′) x (≤-suc x′ x′ (≤-refl x′)) l
      fewer (inr (q , _)) = reflexive (sym q)
      by : (d : Bool) → Means y y′ d → y ≤ y′
      by true  l = l
      by false l = ⊥-elim (never t (subst (_≤ t) (cong suc e′) (subst (suc (x′ + y′ * suc m) ≤_) e
        (subst (_≤ x + y * suc m) (+-suc x′ (y′ * suc m)) (+-mono x′ x (suc (y′ * suc m)) (y * suc m) (fewer o)
          (≤-trans (suc (y′ * suc m)) (suc y′ * suc m) (y * suc m) (+-mono 1 (suc m) (y′ * suc m) (y′ * suc m) tt (≤-refl (y′ * suc m))) (*-mono (suc m) (suc y′) y l)))))))

  line-rises : Rises (price b c) (line m t b c)
  line-rises = by (line m t b c) (line-ordered m t b c) (line-to m t b c)
    where
    by : (vs : List (Nat × Nat)) → Ordered vs → ((v : Nat × Nat) → v ∈ vs → Solves m t b c (fst v) (snd v)) → Rises (price b c) vs
    by []       o       h = tt
    by (v ∷ vs) (l , o) h = (λ w i → price-mono v w (h v (inl refl)) (h w (inr i)) (more-coins v w (h v (inl refl)) (h w (inr i)) (l w i)))
      , by vs o (λ w i → h w (inr i))

  -- With the coins first, the same line is read from its other end, and its price never rises.
  coins-first-falls : Falls (price b c) (backwards (line m t b c))
  coins-first-falls = backwards-falls (price b c) (line m t b c) line-rises

  -- So one failed test ends the list, and in the other order one passed test ends the search for its start.
  request-front : (fuel : Nat) → answers (request m t b c fuel) ≡ front (within (price b c) fuel) (line m t b c)
  request-front fuel = trans (request-sifted m t b c fuel) (rising (price b c) fuel (line m t b c) line-rises)

  coins-first-end : (fuel : Nat) → sift (within (price b c) fuel) (backwards (line m t b c)) ≡ end (within (price b c) fuel) (backwards (line m t b c))
  coins-first-end fuel = falling (price b c) fuel (backwards (line m t b c)) coins-first-falls
