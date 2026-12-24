{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13D, the model: two draws and a test, for a coin of any worth. It names no generated
-- program and no search tree; CA13D.Tied connects it, at a coin worth 2, to CA11H's `change`.
module CA13D.Draws where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic

-- One draw from m down to 0 with a budget: the numbers in order, each with the budget left. Every
-- number above 0 takes one unit to look at, and 0 comes free after 1, as the only one left.
draw : {A : Set} → Nat → Nat → (Nat → Nat → Outcome A) → Outcome A
draw f       zero    K = K zero f
draw zero    (suc m) K = outcome [] cut
draw (suc f) (suc m) K = join (K (suc m) f) (draw f m K)

one : {A : Set} → A → Outcome A
one a = outcome (a ∷ []) exhausted

-- `a` if the two numbers are the same.
matching : {A : Set} → Nat → Nat → A → Outcome A
matching zero    zero    a = one a
matching zero    (suc n) a = outcome [] exhausted
matching (suc m) zero    a = outcome [] exhausted
matching (suc m) (suc n) a = matching m n a

-- x ones and y coins worth m + 1, with x ≤ b and y ≤ c, that make t.
request : (m t b c fuel : Nat) → Outcome (Nat × Nat)
request m t b c fuel = draw fuel b λ x f → draw f c λ y _ → matching t (x + y * suc m) (x , y)

------------------------------------------------------------------------
-- What a draw returns, and what it costs. Nothing is subtracted: g is what is left of f.

sign : Nat → Nat
sign zero    = 0
sign (suc _) = 1

Drawn : {A : Set} → Nat → Nat → (Nat → Nat → Outcome A) → A → Set
Drawn f m K v = Σ Nat λ u → Σ Nat λ g → (u ≤ m) × (f + u ≡ g + (m + sign u)) × (v ∈ answers (K u g))

module _ {A : Set} (K : Nat → Nat → Outcome A) {v : A} where

  drawn-to : (f m : Nat) → v ∈ answers (draw f m K) → Drawn f m K v
  drawn-to f       zero    i = 0 , f , tt , refl , i
  drawn-to (suc f) (suc m) i = by (∈-++⁻ (answers (K (suc m) f)) i)
    where
    later : Drawn f m K v → Drawn (suc f) (suc m) K v
    later (u , g , l , e , j) = u , g , ≤-suc u m l
      , trans (cong suc e) (arrange (1 ∷ g ∷ m ∷ sign u ∷ []) (# 0 ⊕ (# 1 ⊕ (# 2 ⊕ # 3))) (# 1 ⊕ (# 0 ⊕ # 2 ⊕ # 3)) refl) , j
    by : (v ∈ answers (K (suc m) f)) ⊎ (v ∈ answers (draw f m K)) → Drawn (suc f) (suc m) K v
    by (inl j) = suc m , f , ≤-refl m , arrange (1 ∷ f ∷ m ∷ []) (# 0 ⊕ # 1 ⊕ (# 0 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2 ⊕ # 0)) refl , j
    by (inr j) = later (drawn-to f m j)

  drawn-from : (f m : Nat) → Drawn f m K v → v ∈ answers (draw f m K)
  drawn-from f       zero    (zero  , g , l , e , j) = subst (λ h → v ∈ answers (K 0 h)) (trans (sym (+-zero g)) (trans (sym e) (+-zero f))) j
  drawn-from zero    (suc m) (zero  , g , l , e , j) = ⊥-elim (nought g _ (trans e (+-suc g _)))
    where
    nought : (g n : Nat) → 0 ≡ suc n → ⊥
    nought g n ()
  drawn-from zero    (suc m) (suc u , g , l , e , j) = ⊥-elim (never m (≤-trans (suc m) u m short l))
    where
    short : suc (suc m) ≤ suc u
    short = subst (suc (suc m) ≤_) (trans (arrange (1 ∷ g ∷ m ∷ []) (# 1 ⊕ (# 0 ⊕ (# 0 ⊕ # 2))) (# 1 ⊕ (# 0 ⊕ # 2 ⊕ # 0)) refl) (sym e)) (more g (suc (suc m)))
  drawn-from (suc f) (suc m) (u     , g , l , e , j) = by (splits u (suc m) l)
    where
    by : (u ≡ suc m) ⊎ (suc u ≤ suc m) → v ∈ answers (join (K (suc m) f) (draw f m K))
    by (inl r) = ∈-++ˡ (answers (K (suc m) f)) (subst (λ h → v ∈ answers (K (suc m) h)) g≡f (subst (λ w → v ∈ answers (K w g)) r j))
      where
      e′ : suc f + suc m ≡ g + (suc m + 1)
      e′ = subst (λ w → suc f + w ≡ g + (suc m + sign w)) r e
      g≡f : g ≡ f
      g≡f = +-cancel (m + 2) (trans (arrange (1 ∷ g ∷ m ∷ []) (# 2 ⊕ (# 0 ⊕ # 0) ⊕ # 1) (# 1 ⊕ (# 0 ⊕ # 2 ⊕ # 0)) refl)
        (trans (sym e′) (arrange (1 ∷ f ∷ m ∷ []) (# 0 ⊕ # 1 ⊕ (# 0 ⊕ # 2)) (# 2 ⊕ (# 0 ⊕ # 0) ⊕ # 1) refl)))
    by (inr k) = ∈-++ʳ (answers (K (suc m) f)) (drawn-from f m (u , g , k
      , +-cancel 1 (trans e (arrange (1 ∷ g ∷ m ∷ sign u ∷ []) (# 1 ⊕ (# 0 ⊕ # 2 ⊕ # 3)) (# 0 ⊕ (# 1 ⊕ (# 2 ⊕ # 3))) refl)) , j))

matching-to : {A : Set} {v : A} (m n : Nat) (a : A) → v ∈ answers (matching m n a) → (m ≡ n) × (a ≡ v)
matching-to zero    zero    a (inl e) = refl , e
matching-to zero    zero    a (inr ())
matching-to zero    (suc n) a ()
matching-to (suc m) zero    a ()
matching-to (suc m) (suc n) a i = let e , j = matching-to m n a i in cong suc e , j

matching-from : {A : Set} (m : Nat) (a : A) → a ∈ answers (matching m m a)
matching-from zero    a = inl refl
matching-from (suc m) a = matching-from m a

------------------------------------------------------------------------
-- The two draws together: a pair is returned if it is a solution and the budget covers its price.

Solves : (m t b c x y : Nat) → Set
Solves m t b c x y = (x ≤ b) × (y ≤ c) × (x + y * suc m ≡ t)

-- The price of the solution at y with t added, so that nothing is subtracted from the bounds:
-- the bounds, m for every coin, and one for each number that isn't 0.
charge : (m b c x y : Nat) → Nat
charge m b c x y = (b + c) + (y * m + (sign x + sign y))

Affords : (m t b c fuel x y : Nat) → Set
Affords m t b c fuel x y = Solves m t b c x y × (charge m b c x y ≤ t + fuel)

module _ (m t b c fuel x y : Nat) where

  request-to : (x , y) ∈ answers (request m t b c fuel) → Affords m t b c fuel x y
  request-to i = outer (drawn-to _ fuel b i)
    where
    inner : (u g : Nat) → u ≤ b → fuel + u ≡ g + (b + sign u) → Drawn g c (λ z _ → matching t (u + z * suc m) (u , z)) (x , y)
          → Affords m t b c fuel x y
    inner u g l e (w , h , k , d , j) = subst (λ z → Affords m t b c fuel z y) u≡x (subst (λ z → Affords m t b c fuel u z) w≡y
      ((l , k , sym t≡) , subst (charge m b c u w ≤_) (sym balance) (more h (charge m b c u w))))
      where
      t≡ : t ≡ u + w * suc m
      t≡ = fst (matching-to t _ (u , w) j)
      u≡x : u ≡ x
      u≡x = cong fst (snd (matching-to t _ (u , w) j))
      w≡y : w ≡ y
      w≡y = cong snd (snd (matching-to t _ (u , w) j))
      balance : t + fuel ≡ h + charge m b c u w
      balance = trans (cong (_+ fuel) (trans t≡ (cong (u +_) (*-suc w m))))
        (trans (arrange (u ∷ w ∷ w * m ∷ fuel ∷ []) (# 0 ⊕ (# 1 ⊕ # 2) ⊕ # 3) (# 3 ⊕ # 0 ⊕ (# 1 ⊕ # 2)) refl)
        (trans (cong (_+ (w + w * m)) e)
        (trans (arrange (g ∷ b ∷ sign u ∷ w ∷ w * m ∷ []) (# 0 ⊕ (# 1 ⊕ # 2) ⊕ (# 3 ⊕ # 4)) (# 0 ⊕ # 3 ⊕ (# 1 ⊕ # 2 ⊕ # 4)) refl)
        (trans (cong (_+ (b + sign u + w * m)) d)
          (arrange (h ∷ b ∷ c ∷ sign u ∷ sign w ∷ w * m ∷ []) (# 0 ⊕ (# 2 ⊕ # 4) ⊕ (# 1 ⊕ # 3 ⊕ # 5)) (# 0 ⊕ (# 1 ⊕ # 2 ⊕ (# 5 ⊕ (# 3 ⊕ # 4)))) refl)))))
    outer : Drawn fuel b (λ u f → draw f c λ z _ → matching t (u + z * suc m) (u , z)) (x , y) → Affords m t b c fuel x y
    outer (u , g , l , e , j) = inner u g l e (drawn-to _ g c j)

  request-from : Affords m t b c fuel x y → (x , y) ∈ answers (request m t b c fuel)
  request-from ((l , k , s) , p) = drawn-from _ fuel b (x , h + (c + sign y) - y , l , first , drawn-from _ _ c (y , h , k , second , last))
    where
    h : Nat
    h = fst (rest (charge m b c x y) (t + fuel) p)
    left≡ : charge m b c x y + h ≡ t + fuel
    left≡ = snd (rest (charge m b c x y) (t + fuel) p)
    second : (h + (c + sign y) - y) + y ≡ h + (c + sign y)
    second = trans (+-comm _ y) (restores (h + (c + sign y)) y (≤-trans y c _ k (subst (c ≤_) (arrange (h ∷ c ∷ sign y ∷ []) (# 0 ⊕ # 2 ⊕ # 1) (# 0 ⊕ (# 1 ⊕ # 2)) refl) (more (h + sign y) c))))
    first : fuel + x ≡ (h + (c + sign y) - y) + (b + sign x)
    first = +-cancel (y + y * m)
      (trans (arrange (y ∷ y * m ∷ fuel ∷ x ∷ []) (# 0 ⊕ # 1 ⊕ (# 2 ⊕ # 3)) (# 3 ⊕ (# 0 ⊕ # 1) ⊕ # 2) refl)
      (trans (cong (_+ fuel) (trans (cong (x +_) (sym (*-suc y m))) s))
      (trans (sym left≡)
      (trans (arrange (b ∷ c ∷ y * m ∷ sign x ∷ sign y ∷ h ∷ []) (# 0 ⊕ # 1 ⊕ (# 2 ⊕ (# 3 ⊕ # 4)) ⊕ # 5) (# 5 ⊕ (# 1 ⊕ # 4) ⊕ (# 2 ⊕ (# 0 ⊕ # 3))) refl)
      (trans (cong (_+ (y * m + (b + sign x))) (sym second))
        (arrange ((h + (c + sign y) - y) ∷ y ∷ y * m ∷ b ∷ sign x ∷ []) (# 0 ⊕ # 1 ⊕ (# 2 ⊕ (# 3 ⊕ # 4))) (# 1 ⊕ # 2 ⊕ (# 0 ⊕ (# 3 ⊕ # 4))) refl))))))
    last : (x , y) ∈ answers (matching t (x + y * suc m) (x , y))
    last = subst (λ z → (x , y) ∈ answers (matching t z (x , y))) (sym s) (matching-from t (x , y))

------------------------------------------------------------------------
-- The status asks for the two bounds together and for nothing else.

ended : Bool → Status
ended true  = exhausted
ended false = cut

draw-status : {A : Set} (K : Nat → Nat → Outcome A) (c f m : Nat) → ((u g : Nat) → status (K u g) ≡ ended (c ≤ᵇ g))
            → status (draw f m K) ≡ ended ((m + c) ≤ᵇ f)
draw-status K c f       zero    h = h 0 f
draw-status K c zero    (suc m) h = refl
draw-status K c (suc f) (suc m) h = trans (cong (λ s → both s (status (draw f m K))) (h (suc m) f))
  (trans (cong (both (ended (c ≤ᵇ f))) (draw-status K c f m h)) (by (c ≤ᵇ f) (tested c f)))
  where
  by : (d : Bool) → Means c f d → both (ended d) (ended ((m + c) ≤ᵇ f)) ≡ ended ((m + c) ≤ᵇ f)
  by true  p = refl
  by false p = sym (cong ended (test-false (m + c) f (≤-trans (suc f) c (m + c) p (more m c))))

matching-status : {A : Set} (m n : Nat) (a : A) → status (matching m n a) ≡ exhausted
matching-status zero    zero    a = refl
matching-status zero    (suc n) a = refl
matching-status (suc m) zero    a = refl
matching-status (suc m) (suc n) a = matching-status m n a

request-status : (m t b c fuel : Nat) → status (request m t b c fuel) ≡ ended ((b + c) ≤ᵇ fuel)
request-status m t b c fuel = draw-status _ c fuel b λ u g →
  trans (draw-status _ 0 g c λ z _ → matching-status t (u + z * suc m) (u , z)) (cong (λ n → ended (n ≤ᵇ g)) (+-zero c))

------------------------------------------------------------------------
-- The order: x falls, and for one x so does y. Two lists in this order with the same members are equal.

Before : Nat × Nat → Nat × Nat → Set
Before (x , y) (x′ , y′) = (suc x′ ≤ x) ⊎ ((x ≡ x′) × (suc y′ ≤ y))

asymmetric : (v w : Nat × Nat) → Before v w → Before w v → ⊥
asymmetric (x , y) (x′ , y′) (inl p)       (inl q)       = never x (≤-trans (suc x) x′ x q (≤-trans x′ (suc x′) x (≤-suc x′ x′ (≤-refl x′)) p))
asymmetric (x , y) (x′ , y′) (inl p)       (inr (e , q)) = never x (subst (λ z → suc z ≤ x) e p)
asymmetric (x , y) (x′ , y′) (inr (e , p)) (inl q)       = never x (subst (suc x ≤_) (sym e) q)
asymmetric (x , y) (x′ , y′) (inr (e , p)) (inr (d , q)) = never y (≤-trans (suc y) y′ y q (≤-trans y′ (suc y′) y (≤-suc y′ y′ (≤-refl y′)) p))

Ordered : List (Nat × Nat) → Set
Ordered []       = ⊤
Ordered (v ∷ vs) = ((w : Nat × Nat) → w ∈ vs → Before v w) × Ordered vs

one-order : (vs ws : List (Nat × Nat)) → Ordered vs → Ordered ws
          → ((v : Nat × Nat) → v ∈ vs → v ∈ ws) → ((v : Nat × Nat) → v ∈ ws → v ∈ vs) → vs ≡ ws
one-order []       []       o p f g = refl
one-order []       (w ∷ ws) o p f g = ⊥-elim (g w (inl refl))
one-order (v ∷ vs) []       o p f g = ⊥-elim (f v (inl refl))
one-order (v ∷ vs) (w ∷ ws) (l , o) (k , p) f g = trans (cong (_∷ vs) v≡w) (cong (w ∷_) (one-order vs ws o p
  (λ z i → tail (subst (λ a → Before a z) v≡w (l z i)) (f z (inr i)))
  (λ z i → tail (subst (λ a → Before a z) (sym v≡w) (k z i)) (g z (inr i)))))
  where
  v≡w : v ≡ w
  v≡w = by (f v (inl refl)) (g w (inl refl))
    where
    by : v ∈ (w ∷ ws) → w ∈ (v ∷ vs) → v ≡ w
    by (inl e) _       = sym e
    by (inr i) (inl e) = e
    by (inr i) (inr j) = ⊥-elim (asymmetric v w (l w j) (k v i))
  tail : {a z : Nat × Nat} {as : List (Nat × Nat)} → Before a z → z ∈ (a ∷ as) → z ∈ as
  tail {a} {z} b (inl e) = ⊥-elim (asymmetric z z (subst (λ u → Before u z) e b) (subst (λ u → Before u z) e b))
  tail         b (inr i) = i

private
  ordered-++ : (vs ws : List (Nat × Nat)) → Ordered vs → Ordered ws → ((v w : Nat × Nat) → v ∈ vs → w ∈ ws → Before v w) → Ordered (vs ++ ws)
  ordered-++ []       ws o p h = p
  ordered-++ (v ∷ vs) ws (l , o) p h = (λ w i → by w (∈-++⁻ vs i)) , ordered-++ vs ws o p λ u w i → h u w (inr i)
    where
    by : (w : Nat × Nat) → (w ∈ vs) ⊎ (w ∈ ws) → Before v w
    by w (inl i) = l w i
    by w (inr i) = h v w (inl refl) i

  -- One draw is in order if the results of a larger number come before those of a smaller one.
  draw-ordered : (K : Nat → Nat → Outcome (Nat × Nat)) (f m : Nat) → ((u g : Nat) → Ordered (answers (K u g)))
               → ((u g u′ g′ : Nat) (v w : Nat × Nat) → suc u′ ≤ u → v ∈ answers (K u g) → w ∈ answers (K u′ g′) → Before v w)
               → Ordered (answers (draw f m K))
  draw-ordered K f       zero    o h = o 0 f
  draw-ordered K zero    (suc m) o h = tt
  draw-ordered K (suc f) (suc m) o h = ordered-++ (answers (K (suc m) f)) (answers (draw f m K)) (o (suc m) f) (draw-ordered K f m o h)
    λ v w i j → let u , g , l , e , k = drawn-to K f m j in h (suc m) f u g v w l i k

request-ordered : (m t b c fuel : Nat) → Ordered (answers (request m t b c fuel))
request-ordered m t b c fuel = draw-ordered _ fuel b
  (λ u g → draw-ordered _ g c (λ z _ → alone t (u + z * suc m) (u , z))
    λ z _ z′ _ v w l i j → subst (λ a → Before a w) (snd (matching-to t _ (u , z) i)) (subst (Before (u , z)) (snd (matching-to t _ (u , z′) j)) (inr (refl , l))))
  λ u g u′ g′ v w l i j → inl (subst (suc (fst w) ≤_) (fst-of u g v i) (subst (λ a → suc a ≤ u) (fst-of u′ g′ w j) l))
  where
  alone : (k n : Nat) (a : Nat × Nat) → Ordered (answers (matching k n a))
  alone zero    zero    a = (λ w ()) , tt
  alone zero    (suc n) a = tt
  alone (suc k) zero    a = tt
  alone (suc k) (suc n) a = alone k n a
  fst-of : (u g : Nat) (v : Nat × Nat) → v ∈ answers (draw g c λ z _ → matching t (u + z * suc m) (u , z)) → u ≡ fst v
  fst-of u g v i = let z , h , l , e , j = drawn-to _ g c i in cong fst (snd (matching-to t _ (u , z) j))
