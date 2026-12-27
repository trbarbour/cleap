{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25L, the model: x coins worth a = e + 1, drawn first, and y coins worth d = m + 1,
-- with x up to b and y up to c, that make t. The draws and their prices are CA13D's and
-- CA24G's. What the draws return is known by membership and by its order.
module CA25L.Draws where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws using (draw; matching; matching-to; matching-from; drawn-to; drawn-from; sign; Before; Ordered; one-order; ended; draw-status; matching-status)
open import CA24G.Price using (toll; price; draw-price)
open import CA24G.Runs using (sift; within; in-sift-to; in-sift-from)

amount : (e m x y : Nat) → Nat
amount e m x y = x * suc e + y * suc m

request₂ : (e m t b c fuel : Nat) → Outcome (Nat × Nat)
request₂ e m t b c fuel = draw fuel b λ x f → draw f c λ y _ → matching t (amount e m x y) (x , y)

Solves₂ : (e m t b c : Nat) → Nat × Nat → Set
Solves₂ e m t b c (x , y) = (x ≤ b) × (y ≤ c) × (amount e m x y ≡ t)

toll-whole : (n u : Nat) → u ≤ n → u + toll n u ≡ n + sign u
toll-whole n u l = trans (sym (+-assoc u (n - u) (sign u))) (cong (_+ sign u) (restores n u l))

------------------------------------------------------------------------
-- What is returned: the solutions whose price is within the fuel

module _ (e m t b c fuel : Nat) where

  request₂-to : (v : Nat × Nat) → v ∈ answers (request₂ e m t b c fuel) → Solves₂ e m t b c v × (price b c v ≤ fuel)
  request₂-to v i = outer (draw-price _ fuel b v i)
    where
    inner : (u g : Nat) → u ≤ b → fuel ≡ g + toll b u
          → (Σ Nat λ w → Σ Nat λ h → (w ≤ c) × (g ≡ h + toll c w) × (v ∈ answers (matching t (amount e m u w) (u , w))))
          → Solves₂ e m t b c v × (price b c v ≤ fuel)
    inner u g l p (w , h , k , q , j) = subst (λ z → Solves₂ e m t b c z × (price b c z ≤ fuel)) (snd found)
      ((l , k , sym (fst found)) , subst (price b c (u , w) ≤_) (sym whole) (more h (price b c (u , w))))
      where
      found : (t ≡ amount e m u w) × ((u , w) ≡ v)
      found = matching-to t (amount e m u w) (u , w) j
      whole : fuel ≡ h + price b c (u , w)
      whole = trans p (trans (cong (_+ toll b u) q) (arrange (h ∷ toll c w ∷ toll b u ∷ []) (# 0 ⊕ # 1 ⊕ # 2) (# 0 ⊕ (# 2 ⊕ # 1)) refl))
    outer : (Σ Nat λ u → Σ Nat λ g → (u ≤ b) × (fuel ≡ g + toll b u) × (v ∈ answers (draw g c λ y _ → matching t (amount e m u y) (u , y))))
          → Solves₂ e m t b c v × (price b c v ≤ fuel)
    outer (u , g , l , p , j) = inner u g l p (draw-price _ g c v j)

  request₂-from : (v : Nat × Nat) → Solves₂ e m t b c v → price b c v ≤ fuel → v ∈ answers (request₂ e m t b c fuel)
  request₂-from (x , y) (l , k , s) p = by (rest (price b c (x , y)) fuel p)
    where
    last : (x , y) ∈ answers (matching t (amount e m x y) (x , y))
    last = subst (λ z → (x , y) ∈ answers (matching t z (x , y))) (sym s) (matching-from t (x , y))
    by : (Σ Nat λ h → price b c (x , y) + h ≡ fuel) → (x , y) ∈ answers (request₂ e m t b c fuel)
    by (h , q) = drawn-from _ fuel b (x , h + toll c y , l , first , drawn-from _ _ c (y , h , k , second , last))
      where
      first : fuel + x ≡ (h + toll c y) + (b + sign x)
      first = trans (cong (_+ x) (sym q)) (trans (arrange (toll b x ∷ toll c y ∷ h ∷ x ∷ []) (# 0 ⊕ # 1 ⊕ # 2 ⊕ # 3) ((# 2 ⊕ # 1) ⊕ (# 3 ⊕ # 0)) refl)
        (cong ((h + toll c y) +_) (toll-whole b x l)))
      second : (h + toll c y) + y ≡ h + (c + sign y)
      second = trans (arrange (h ∷ toll c y ∷ y ∷ []) (# 0 ⊕ # 1 ⊕ # 2) (# 0 ⊕ (# 2 ⊕ # 1)) refl) (cong (h +_) (toll-whole c y k))

  request₂-status : status (request₂ e m t b c fuel) ≡ ended ((b + c) ≤ᵇ fuel)
  request₂-status = draw-status _ c fuel b λ u g →
    trans (draw-status _ 0 g c λ y _ → matching-status t (amount e m u y) (u , y)) (cong (λ n → ended (n ≤ᵇ g)) (+-zero c))

------------------------------------------------------------------------
-- The order, by CA13D's argument, which is private there

private
  joined : (vs ws : List (Nat × Nat)) → Ordered vs → Ordered ws → ((v w : Nat × Nat) → v ∈ vs → w ∈ ws → Before v w) → Ordered (vs ++ ws)
  joined []       ws o p h = p
  joined (v ∷ vs) ws (l , o) p h = (λ w i → by w (∈-++⁻ vs i)) , joined vs ws o p λ u w i → h u w (inr i)
    where
    by : (w : Nat × Nat) → (w ∈ vs) ⊎ (w ∈ ws) → Before v w
    by w (inl i) = l w i
    by w (inr i) = h v w (inl refl) i

  in-order : (K : Nat → Nat → Outcome (Nat × Nat)) (f n : Nat) → ((u g : Nat) → Ordered (answers (K u g)))
           → ((u g u′ g′ : Nat) (v w : Nat × Nat) → suc u′ ≤ u → v ∈ answers (K u g) → w ∈ answers (K u′ g′) → Before v w)
           → Ordered (answers (draw f n K))
  in-order K f       zero    o h = o 0 f
  in-order K zero    (suc n) o h = tt
  in-order K (suc f) (suc n) o h = joined (answers (K (suc n) f)) (answers (draw f n K)) (o (suc n) f) (in-order K f n o h)
    λ v w i j → let u , g , l , e , k = drawn-to K f n j in h (suc n) f u g v w l i k

  alone : (k n : Nat) (v : Nat × Nat) → Ordered (answers (matching k n v))
  alone zero    zero    v = (λ w ()) , tt
  alone zero    (suc n) v = tt
  alone (suc k) zero    v = tt
  alone (suc k) (suc n) v = alone k n v

request₂-ordered : (e m t b c fuel : Nat) → Ordered (answers (request₂ e m t b c fuel))
request₂-ordered e m t b c fuel = in-order _ fuel b
  (λ u g → in-order _ g c (λ y _ → alone t (amount e m u y) (u , y))
    λ y _ z _ v w l i j → subst (λ a → Before a w) (snd (matching-to t _ (u , y) i)) (subst (Before (u , y)) (snd (matching-to t _ (u , z) j)) (inr (refl , l))))
  λ u g u′ g′ v w l i j → inl (subst (suc (fst w) ≤_) (first-of u g v i) (subst (λ a → suc a ≤ u) (first-of u′ g′ w j) l))
  where
  first-of : (u g : Nat) (v : Nat × Nat) → v ∈ answers (draw g c λ y _ → matching t (amount e m u y) (u , y)) → u ≡ fst v
  first-of u g v i = let y , h , l , q , j = drawn-to _ g c i in cong fst (snd (matching-to t _ (u , y) j))

------------------------------------------------------------------------
-- Any list of the solutions in this order

Lists : (e m t b c : Nat) → List (Nat × Nat) → Set
Lists e m t b c vs = Ordered vs × (((v : Nat × Nat) → v ∈ vs → Solves₂ e m t b c v) × ((v : Nat × Nat) → Solves₂ e m t b c v → v ∈ vs))

-- There is one only.
one-list : (e m t b c : Nat) (vs ws : List (Nat × Nat)) → Lists e m t b c vs → Lists e m t b c ws → vs ≡ ws
one-list e m t b c vs ws (o , f , g) (p , h , k) = one-order vs ws o p (λ v i → k v (f v i)) (λ v i → g v (h v i))

sift-ordered : (P : Nat × Nat → Bool) (vs : List (Nat × Nat)) → Ordered vs → Ordered (sift P vs)
sift-ordered P vs o = fst (two vs o)
  where
  two : (vs : List (Nat × Nat)) → Ordered vs → Ordered (sift P vs) × ((w : Nat × Nat) → w ∈ sift P vs → w ∈ vs)
  two []       o       = tt , λ w i → i
  two (v ∷ vs) (l , o) = by (P v) (two vs o)
    where
    by : (d : Bool) → Ordered (sift P vs) × ((w : Nat × Nat) → w ∈ sift P vs → w ∈ vs)
       → Ordered (choose d (v ∷ sift P vs) (sift P vs)) × ((w : Nat × Nat) → w ∈ choose d (v ∷ sift P vs) (sift P vs) → w ∈ (v ∷ vs))
    by true  (p , f) = ((λ w i → l w (f w i)) , p) , λ { w (inl q) → inl q ; w (inr i) → inr (f w i) }
    by false (p , f) = p , λ w i → inr (f w i)

-- The draws choose from it by price, in order and each solution once, for all worths.
by-price : (e m t b c : Nat) (vs : List (Nat × Nat)) → Lists e m t b c vs → (fuel : Nat)
         → answers (request₂ e m t b c fuel) ≡ sift (within (price b c) fuel) vs
by-price e m t b c vs (o , f , g) fuel = one-order _ _ (request₂-ordered e m t b c fuel) (sift-ordered _ vs o)
  (λ v i → let s , p = request₂-to e m t b c fuel v i in in-sift-from (price b c) fuel v vs (g v s) p)
  (λ v i → let j , p = in-sift-to (price b c) fuel v vs i in request₂-from e m t b c fuel v (f v j) p)
