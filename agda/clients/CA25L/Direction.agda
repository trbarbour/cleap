{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25L, the direction of the price. Two solutions differ by k coins of the first kind
-- and j of the second, with k a = j d. If d is more than a, then k is more than j, and the
-- one unit that a number at 0 can save doesn't make up for it. No common divisor is needed.
module CA25L.Direction where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws using (sign; Before; Ordered)
open import CA13D.Threshold using (sign-one; sign-mono)
open import CA24G.Price using (toll; price)
open import CA24G.Runs using (Rises; Falls; within; front; end; rising; falling)
open import CA25L.Draws

*-plus : (a b n : Nat) → (a + b) * n ≡ a * n + b * n
*-plus zero    b n = refl
*-plus (suc a) b n = trans (cong (n +_) (*-plus a b n)) (sym (+-assoc n (a * n) (b * n)))

-- A factor above 0 can be cancelled.
*-least : (m a b : Nat) → a * suc m ≤ b * suc m → a ≤ b
*-least m zero    b       l = tt
*-least m (suc a) (suc b) l = *-least m a b (≤-cancel (suc m) (a * suc m) (b * suc m) l)

module _ (e m t : Nat) where

  -- A solution with no more of the first coin has no fewer of the second, and the
  -- differences are worth the same.
  apart : (x y x′ y′ : Nat) → amount e m x y ≡ t → amount e m x′ y′ ≡ t → x′ ≤ x
        → Σ Nat λ k → Σ Nat λ j → (x′ + k ≡ x) × (y + j ≡ y′) × (k * suc e ≡ j * suc m)
  apart x y x′ y′ s s′ l = by (rest x′ x l)
    where
    by : (Σ Nat λ k → x′ + k ≡ x) → Σ Nat λ k → Σ Nat λ j → (x′ + k ≡ x) × (y + j ≡ y′) × (k * suc e ≡ j * suc m)
    by (k , p) = next (rest y y′ (*-least m y y′ (subst (y * suc m ≤_) worth (more (k * suc e) (y * suc m)))))
      where
      worth : k * suc e + y * suc m ≡ y′ * suc m
      worth = +-cancel (x′ * suc e) (trans (sym (+-assoc (x′ * suc e) (k * suc e) (y * suc m)))
        (trans (cong (_+ y * suc m) (trans (sym (*-plus x′ k (suc e))) (cong (_* suc e) p))) (trans s (sym s′))))
      next : (Σ Nat λ j → y + j ≡ y′) → Σ Nat λ k → Σ Nat λ j → (x′ + k ≡ x) × (y + j ≡ y′) × (k * suc e ≡ j * suc m)
      next (j , q) = k , j , p , q , +-cancel (y * suc m) (trans (+-comm (y * suc m) (k * suc e)) (trans worth (trans (cong (_* suc m) (sym q)) (*-plus y j (suc m)))))

module _ (e m t b c : Nat) where

  -- If the second coin is worth more, fewer first coins never cost less.
  dearer : suc e ≤ m → (x y x′ y′ : Nat) → Solves₂ e m t b c (x , y) → Solves₂ e m t b c (x′ , y′) → x′ ≤ x → price b c (x , y) ≤ price b c (x′ , y′)
  dearer h x y x′ y′ s s′ l = by (apart e m t x y x′ y′ (snd (snd s)) (snd (snd s′)) l)
    where
    by : (Σ Nat λ k → Σ Nat λ j → (x′ + k ≡ x) × (y + j ≡ y′) × (k * suc e ≡ j * suc m)) → price b c (x , y) ≤ price b c (x′ , y′)
    by (zero  , zero  , p , q , w) = reflexive (trans (cong (λ u → price b c (u , y)) (sym (trans (sym (+-zero x′)) p))) (cong (λ u → price b c (x′ , u)) (trans (sym (+-zero y)) q)))
    by (zero  , suc j , p , q , ())
    by (suc k , j     , p , q , w) = ≤-cancel (x + y′) (price b c (x , y)) (price b c (x′ , y′)) (subst (_≤ (x + y′) + price b c (x′ , y′)) (sym old) (subst ((b + c) + (sign x + sign y + j) ≤_) (sym new)
      (+-mono (b + c) (b + c) (sign x + sign y + j) (sign x′ + sign y′ + suc k) (≤-refl (b + c)) signs)))
      where
      fewer : j ≤ k
      fewer = least (suc k ≤ᵇ j) (tested (suc k) j)
        where
        least : (d : Bool) → Means (suc k) j d → j ≤ k
        least false r = r
        least true  r = ⊥-elim (never (j * suc e) (≤-trans (suc (j * suc e)) (j * suc m) (j * suc e)
          (≤-trans (suc (j * suc e)) (j + j * suc e) (j * suc m) (+-mono 1 j (j * suc e) (j * suc e) (≤-trans 1 (suc k) j tt r) (≤-refl (j * suc e)))
            (subst (_≤ j * suc m) (*-suc j (suc e)) (times j (suc (suc e)) (suc m) h)))
          (subst (_≤ j * suc e) w (*-mono (suc e) (suc k) j r))))
          where
          times : (j p q : Nat) → p ≤ q → j * p ≤ j * q
          times zero    p q l = tt
          times (suc j) p q l = +-mono p q (j * p) (j * q) l (times j p q l)
      signs : sign x + sign y + j ≤ sign x′ + sign y′ + suc k
      signs = subst (sign x + sign y + j ≤_) (arrange (1 ∷ sign y′ ∷ k ∷ sign x′ ∷ []) (# 3 ⊕ (# 0 ⊕ # 1 ⊕ # 2)) (# 3 ⊕ # 1 ⊕ (# 0 ⊕ # 2)) refl)
        (≤-trans (sign x + sign y + j) (1 + sign y′ + k) (sign x′ + (1 + sign y′ + k))
          (+-mono (sign x + sign y) (1 + sign y′) j k (+-mono (sign x) 1 (sign y) (sign y′) (sign-one x) (sign-mono y y′ (subst (y ≤_) q (subst (y ≤_) (+-comm j y) (more j y))))) fewer)
          (more (sign x′) (1 + sign y′ + k)))
      old : (x + y′) + price b c (x , y) ≡ (b + c) + (sign x + sign y + j)
      old = trans (cong (λ u → (x + u) + price b c (x , y)) (sym q)) (trans (arrange (x ∷ y ∷ j ∷ toll b x ∷ toll c y ∷ []) ((# 0 ⊕ (# 1 ⊕ # 2)) ⊕ (# 3 ⊕ # 4)) ((# 0 ⊕ # 3) ⊕ (# 1 ⊕ # 4) ⊕ # 2) refl)
        (trans (cong (_+ j) (trans (cong (_+ (y + toll c y)) (toll-whole b x (fst s))) (cong ((b + sign x) +_) (toll-whole c y (fst (snd s))))))
          (arrange (b ∷ sign x ∷ c ∷ sign y ∷ j ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3) ⊕ # 4) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3 ⊕ # 4)) refl)))
      new : (x + y′) + price b c (x′ , y′) ≡ (b + c) + (sign x′ + sign y′ + suc k)
      new = trans (cong (λ u → (u + y′) + price b c (x′ , y′)) (sym p)) (trans (arrange (x′ ∷ suc k ∷ y′ ∷ toll b x′ ∷ toll c y′ ∷ []) ((# 0 ⊕ # 1 ⊕ # 2) ⊕ (# 3 ⊕ # 4)) ((# 0 ⊕ # 3) ⊕ (# 2 ⊕ # 4) ⊕ # 1) refl)
        (trans (cong (_+ suc k) (trans (cong (_+ (y′ + toll c y′)) (toll-whole b x′ (fst s′))) (cong ((b + sign x′) +_) (toll-whole c y′ (fst (snd s′))))))
          (arrange (b ∷ sign x′ ∷ c ∷ sign y′ ∷ suc k ∷ []) ((# 0 ⊕ # 1) ⊕ (# 2 ⊕ # 3) ⊕ # 4) ((# 0 ⊕ # 2) ⊕ (# 1 ⊕ # 3 ⊕ # 4)) refl)))

private
  turned : (e m t b c x y : Nat) → Solves₂ e m t b c (x , y) → Solves₂ m e t c b (y , x)
  turned e m t b c x y (l , k , s) = k , l , trans (+-comm (y * suc m) (x * suc e)) s

  no-more : (v w : Nat × Nat) → Before v w → fst w ≤ fst v
  no-more (x , y) (x′ , y′) (inl l)       = ≤-trans x′ (suc x′) x (≤-suc x′ x′ (≤-refl x′)) l
  no-more (x , y) (x′ , y′) (inr (q , _)) = reflexive (sym q)

-- If the first coin is worth more, it is the same with the two draws exchanged.
cheaper : (e m t b c : Nat) → suc m ≤ e → (x y x′ y′ : Nat) → Solves₂ e m t b c (x , y) → Solves₂ e m t b c (x′ , y′) → x′ ≤ x → price b c (x′ , y′) ≤ price b c (x , y)
cheaper e m t b c h x y x′ y′ s s′ l = subst (_≤ price b c (x , y)) (+-comm (toll c y′) (toll b x′)) (subst (price c b (y′ , x′) ≤_) (+-comm (toll c y) (toll b x))
  (dearer m e t c b h y′ x′ y x (turned e m t b c x′ y′ s′) (turned e m t b c x y s) (others (apart e m t x y x′ y′ (snd (snd s)) (snd (snd s′)) l))))
  where
  others : (Σ Nat λ k → Σ Nat λ j → (x′ + k ≡ x) × (y + j ≡ y′) × (k * suc e ≡ j * suc m)) → y ≤ y′
  others (_ , j , _ , q , _) = subst (y ≤_) q (subst (y ≤_) (+-comm j y) (more j y))

module _ (e m t b c : Nat) where

  rises : suc e ≤ m → (vs : List (Nat × Nat)) → Lists e m t b c vs → Rises (price b c) vs
  rises h vs (o , f , _) = by vs o f
    where
    by : (vs : List (Nat × Nat)) → Ordered vs → ((v : Nat × Nat) → v ∈ vs → Solves₂ e m t b c v) → Rises (price b c) vs
    by []       o       f = tt
    by (v ∷ vs) (l , o) f = (λ w i → dearer e m t b c h (fst v) (snd v) (fst w) (snd w) (f v (inl refl)) (f w (inr i)) (no-more v w (l w i))) , by vs o (λ w i → f w (inr i))

  falls : suc m ≤ e → (vs : List (Nat × Nat)) → Lists e m t b c vs → Falls (price b c) vs
  falls h vs (o , f , _) = by vs o f
    where
    by : (vs : List (Nat × Nat)) → Ordered vs → ((v : Nat × Nat) → v ∈ vs → Solves₂ e m t b c v) → Falls (price b c) vs
    by []       o       f = tt
    by (v ∷ vs) (l , o) f = (λ w i → cheaper e m t b c h (fst v) (snd v) (fst w) (snd w) (f v (inl refl)) (f w (inr i)) (no-more v w (l w i))) , by vs o (λ w i → f w (inr i))

  -- With the coin of less worth drawn first, a cut leaves the front of the solutions,
  small-first : suc e ≤ m → (vs : List (Nat × Nat)) → Lists e m t b c vs → (fuel : Nat) → answers (request₂ e m t b c fuel) ≡ front (within (price b c) fuel) vs
  small-first h vs l fuel = trans (by-price e m t b c vs l fuel) (rising (price b c) fuel vs (rises h vs l))

  -- and with the other one first, their end.
  large-first : suc m ≤ e → (vs : List (Nat × Nat)) → Lists e m t b c vs → (fuel : Nat) → answers (request₂ e m t b c fuel) ≡ end (within (price b c) fuel) vs
  large-first h vs l fuel = trans (by-price e m t b c vs l fuel) (falling (price b c) fuel vs (falls h vs l))
