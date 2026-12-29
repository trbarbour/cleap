{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33B: which numbers a draw has left, in what order, and which pairs a search returns.
module CA33B.Members where

open import Agda.Builtin.Nat using (_-_; _==_; _*_)
open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10F.Closed using (next)
open import CA11H.Direct using (when)
open import CA32A.Loops using (_fits_)
open import CA33B.Draws
open import CA33B.Loops

------------------------------------------------------------------------
-- 1. The numbers left strictly fall, so each is there once and in the search's order.

Falling : Nat → List (Nat × Nat) → Set
Falling m []             = ⊤
Falling m ((v , q) ∷ ps) = (v ≤ m) × ((w p : Nat) → (w , p) ∈ ps → suc w ≤ v) × Falling m ps

private
  up : (m : Nat) (ps : List (Nat × Nat)) → Falling m ps → Falling (suc m) ps
  up m []             h           = tt
  up m ((v , q) ∷ ps) (a , b , c) = ≤-suc v m a , b , up m ps c

  bounded : (m : Nat) (ps : List (Nat × Nat)) → Falling m ps → (w p : Nat) → (w , p) ∈ ps → w ≤ m
  bounded m (_ ∷ ps) (a , b , c) w p (inl e) = subst (λ r → fst r ≤ m) e a
  bounded m (_ ∷ ps) (a , b , c) w p (inr i) = bounded m ps c w p i

  later : List (Nat × Nat) → List (Nat × Nat)
  later ps = each ps λ { (w , q) → one (w , suc q) }

  back : (ps : List (Nat × Nat)) (w p : Nat) → (w , p) ∈ later ps → Σ Nat λ q → (w , q) ∈ ps
  back ((v , q) ∷ ps) w p (inl e) = q , inl (cong (λ r → fst r , q) e)
  back ((v , q) ∷ ps) w p (inr i) = let r , j = back ps w p i in r , inr j

  later-falls : (m : Nat) (ps : List (Nat × Nat)) → Falling m ps → Falling m (later ps)
  later-falls m []             h           = tt
  later-falls m ((v , q) ∷ ps) (a , b , c) = a , (λ w p i → let r , j = back ps w p i in b w r j) , later-falls m ps c

rest-falls : (m : Nat) (s : Supply) (δ : Decisions) → Falling m (paths (rest δ s m))
rest-falls zero    s δ = tt , (λ _ _ ()) , tt
rest-falls (suc m) s δ = go (decided s δ)
  where
  ih = rest-falls m (next s) δ
  go : (d : Maybe Bool) → Falling (suc m) (paths (restC d δ s m))
  go (just false) = ≤-refl m , (λ _ _ ()) , tt
  go (just true)  = up m _ ih
  go nothing      = ≤-refl m , (λ w p i → let r , j = back (paths (rest δ (next s) m)) w p i in bounded m _ ih w r j) , up m _ (later-falls m _ ih)

rest-below : (m : Nat) (s : Supply) (δ : Decisions) (w p : Nat) → (w , p) ∈ paths (rest δ s m) → w ≤ m
rest-below m s δ = bounded m _ (rest-falls m s δ)

-- Decisions never add questions.
most-below : (m : Nat) (s : Supply) (δ : Decisions) → most (rest δ s m) ≤ m
most-below zero    s δ = tt
most-below (suc m) s δ = go (decided s δ)
  where
  go : (d : Maybe Bool) → most (restC d δ s m) ≤ suc m
  go (just false) = tt
  go (just true)  = ≤-suc (most (rest δ (next s) m)) m (most-below m (next s) δ)
  go nothing      = most-below m (next s) δ

------------------------------------------------------------------------
-- 2. The pairs returned: both numbers are left, the equation holds, the questions fit.

Left : Draw → Nat → Nat → Set
Left d v q = (v , q) ∈ paths d

private
  out-of-when : {A : Set} (b : Bool) (xs : List A) (x : A) → x ∈ when b xs → (b ≡ true) × (x ∈ xs)
  out-of-when true xs x i = refl , i

  into-when : {A : Set} (b : Bool) (xs : List A) (x : A) → b ≡ true → x ∈ xs → x ∈ when b xs
  into-when b xs x e i = subst (λ c → x ∈ when c xs) (sym e) i

module _ (price : Nat → Nat) (t : Nat) (dx dy : Draw) (fuel : Nat) where

  Found : Nat × Nat → Set
  Found (x , y) = Σ Nat λ p → Σ Nat λ q → Left dx x p × Left dy y q × (((p + q) fits fuel) ≡ true) × ((t == (x + price y)) ≡ true)

  returned : (x y : Nat) → (x , y) ∈ pairs-in price t dx dy fuel → Found (x , y)
  returned x y i with to (∈-each (paths dx) _) i
  ... | (u , p) , a , j with to (∈-each (paths dy) _) j
  ... | (v , q) , b , k with out-of-when ((p + q) fits fuel) (when (t == (u + price v)) (one (u , v))) (x , y) k
  ... | e , l with out-of-when (t == (u + price v)) (one (u , v)) (x , y) l
  ... | e′ , inl h = subst Found h (p , q , a , b , e , e′)

  private
    at-y : (x p : Nat) → Nat × Nat → List (Nat × Nat)
    at-y x p (y , q) = when ((p + q) fits fuel) (when (t == (x + price y)) (one (x , y)))

    at-x : Nat × Nat → List (Nat × Nat)
    at-x (x , p) = each (paths dy) (at-y x p)

  returns : (x y : Nat) → Found (x , y) → (x , y) ∈ pairs-in price t dx dy fuel
  returns x y (p , q , a , b , e , e′) = from (∈-each (paths dx) at-x) ((x , p) , a , from (∈-each (paths dy) (at-y x p)) ((y , q) , b ,
    into-when ((p + q) fits fuel) (when (t == (x + price y)) (one (x , y))) (x , y) e (into-when (t == (x + price y)) (one (x , y)) (x , y) e′ (inl refl))))
