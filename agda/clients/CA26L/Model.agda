{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26L, the model without a generated program: u coins worth e + 1, drawn first, and v
-- coins worth m + 1 that make t. The draws are CA13D's, and the price is CA24G's. `rows`
-- lists the solutions directly: for each u from the bound down, the one v that fits.
module CA26L.Model where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws using (draw; matching; matching-to; matching-from; drawn-to; drawn-from; sign; Before; Ordered; one-order; ended; draw-status; matching-status)
open import CA24G.Price using (toll; price; draw-price)
open import CA24G.Runs using (sift; within; in-sift-to; in-sift-from; backwards)

amount : (e m u v : Nat) → Nat
amount e m u v = suc e * u + suc m * v

request : (e m t b c fuel : Nat) → Outcome (Nat × Nat)
request e m t b c fuel = draw fuel b λ u f → draw f c λ v _ → matching t (amount e m u v) (u , v)

Solves : (e m t b c : Nat) → Nat × Nat → Set
Solves e m t b c (u , v) = (u ≤ b) × (v ≤ c) × (amount e m u v ≡ t)

------------------------------------------------------------------------
-- The direct list

partner : (e m t u : Nat) → Nat
partner e m t u = quotient (t - suc e * u) m

row : (e m t c u : Nat) → List (Nat × Nat)
row e m t c u = choose (partner e m t u ≤ᵇ c) (answers (matching t (amount e m u (partner e m t u)) (u , partner e m t u))) []

rows : (e m t b c : Nat) → List (Nat × Nat)
rows e m t zero    c = row e m t c 0
rows e m t (suc b) c = row e m t c (suc b) ++ rows e m t b c

------------------------------------------------------------------------
-- Arithmetic

turn : (a b : Nat) → a * b ≡ b * a
turn a zero    = none a
  where
  none : (a : Nat) → a * 0 ≡ 0
  none zero    = refl
  none (suc a) = none a
turn a (suc b) = trans (*-suc a b) (cong (a +_) (turn a b))

private
  *-least : (m a b : Nat) → a * suc m ≤ b * suc m → a ≤ b
  *-least m zero    b       l = tt
  *-least m (suc a) (suc b) l = *-least m a b (≤-cancel (suc m) (a * suc m) (b * suc m) l)

  only-one : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  only-one zero    zero    p q = refl
  only-one (suc m) (suc n) p q = cong suc (only-one m n p q)

  later : (n : Nat) → n ≤ suc n
  later n = more 1 n

  toll-whole : (n u : Nat) → u ≤ n → u + toll n u ≡ n + sign u
  toll-whole n u l = trans (sym (+-assoc u (n - u) (sign u))) (cong (_+ sign u) (restores n u l))

-- The only v that goes with u is the one that `row` tries.
partner-is : (e m t u v : Nat) → amount e m u v ≡ t → partner e m t u ≡ v
partner-is e m t u v s = trans (cong (λ n → quotient n m) (trans left≡ (turn (suc m) v)))
  (only-one h v (*-least m h v (quotient-fits (v * suc m) m h (≤-refl h))) (quotient-greatest (v * suc m) m v (≤-refl (v * suc m))))
  where
  h : Nat
  h = quotient (v * suc m) m
  left≡ : t - suc e * u ≡ suc m * v
  left≡ = +-cancel (suc e * u) (trans (restores t (suc e * u) (subst (suc e * u ≤_) s (subst (suc e * u ≤_) (+-comm (suc m * v) (suc e * u)) (more (suc m * v) (suc e * u))))) (sym s))

------------------------------------------------------------------------
-- The list has the solutions, each once, with the most u first

module _ (e m t c : Nat) where

  row-to : (u : Nat) (w : Nat × Nat) → w ∈ row e m t c u → (u ≡ fst w) × ((snd w ≤ c) × (amount e m (fst w) (snd w) ≡ t))
  row-to u w = by (partner e m t u ≤ᵇ c) (tested (partner e m t u) c)
    where
    by : (d : Bool) → Means (partner e m t u) c d → w ∈ choose d (answers (matching t (amount e m u (partner e m t u)) (u , partner e m t u))) []
       → (u ≡ fst w) × ((snd w ≤ c) × (amount e m (fst w) (snd w) ≡ t))
    by true l i = on (matching-to t _ (u , partner e m t u) i)
      where
      on : (t ≡ amount e m u (partner e m t u)) × ((u , partner e m t u) ≡ w) → (u ≡ fst w) × ((snd w ≤ c) × (amount e m (fst w) (snd w) ≡ t))
      on (s , q) = subst (λ z → (u ≡ fst z) × ((snd z ≤ c) × (amount e m (fst z) (snd z) ≡ t))) q (refl , l , sym s)

  row-from : (u v : Nat) → v ≤ c → amount e m u v ≡ t → (u , v) ∈ row e m t c u
  row-from u v l s = subst (λ z → (u , v) ∈ choose (z ≤ᵇ c) (answers (matching t (amount e m u z) (u , z))) []) (sym (partner-is e m t u v s))
    (subst (λ d → (u , v) ∈ choose d (answers (matching t (amount e m u v) (u , v))) []) (sym (test-true v c l))
      (subst (λ z → (u , v) ∈ answers (matching t z (u , v))) (sym s) (matching-from t (u , v))))

  rows-to : (b : Nat) (w : Nat × Nat) → w ∈ rows e m t b c → Solves e m t b c w
  rows-to zero    w i = let q , l , s = row-to 0 w i in subst (_≤ 0) q tt , l , s
  rows-to (suc b) w i = by (∈-++⁻ (row e m t c (suc b)) i)
    where
    by : (w ∈ row e m t c (suc b)) ⊎ (w ∈ rows e m t b c) → Solves e m t (suc b) c w
    by (inl j) = let q , l , s = row-to (suc b) w j in subst (_≤ suc b) q (≤-refl (suc b)) , l , s
    by (inr j) = let k , l , s = rows-to b w j in ≤-trans (fst w) b (suc b) k (later b) , l , s

  rows-from : (b : Nat) (w : Nat × Nat) → Solves e m t b c w → w ∈ rows e m t b c
  rows-from zero    (zero , v) (k , l , s) = row-from 0 v l s
  rows-from (suc b) (u , v) (k , l , s) = by (splits u (suc b) k)
    where
    by : (u ≡ suc b) ⊎ (suc u ≤ suc b) → (u , v) ∈ (row e m t c (suc b) ++ rows e m t b c)
    by (inl q) = ∈-++ˡ (row e m t c (suc b)) (subst (λ z → (u , v) ∈ row e m t c z) q (row-from u v l s))
    by (inr r) = ∈-++ʳ (row e m t c (suc b)) (rows-from b (u , v) (r , l , s))

private
  joined : (vs ws : List (Nat × Nat)) → Ordered vs → Ordered ws → ((v w : Nat × Nat) → v ∈ vs → w ∈ ws → Before v w) → Ordered (vs ++ ws)
  joined []       ws o p h = p
  joined (v ∷ vs) ws (l , o) p h = (λ w i → by w (∈-++⁻ vs i)) , joined vs ws o p λ u w i → h u w (inr i)
    where
    by : (w : Nat × Nat) → (w ∈ vs) ⊎ (w ∈ ws) → Before v w
    by w (inl i) = l w i
    by w (inr i) = h v w (inl refl) i

  alone : (k n : Nat) (v : Nat × Nat) → Ordered (answers (matching k n v))
  alone zero    zero    v = (λ w ()) , tt
  alone zero    (suc n) v = tt
  alone (suc k) zero    v = tt
  alone (suc k) (suc n) v = alone k n v

  -- Two draws in turn give an ordered list.
  in-order : (K : Nat → Nat → Outcome (Nat × Nat)) (f n : Nat) → ((u g : Nat) → Ordered (answers (K u g)))
           → ((u g u′ g′ : Nat) (v w : Nat × Nat) → suc u′ ≤ u → v ∈ answers (K u g) → w ∈ answers (K u′ g′) → Before v w)
           → Ordered (answers (draw f n K))
  in-order K f       zero    o h = o 0 f
  in-order K zero    (suc n) o h = tt
  in-order K (suc f) (suc n) o h = joined (answers (K (suc n) f)) (answers (draw f n K)) (o (suc n) f) (in-order K f n o h)
    λ v w i j → let u , g , l , e , k = drawn-to K f n j in h (suc n) f u g v w l i k

rows-ordered : (e m t b c : Nat) → Ordered (rows e m t b c)
rows-ordered e m t b c = by b
  where
  one-row : (u : Nat) → Ordered (row e m t c u)
  one-row u = on (partner e m t u ≤ᵇ c)
    where
    on : (d : Bool) → Ordered (choose d (answers (matching t (amount e m u (partner e m t u)) (u , partner e m t u))) [])
    on true  = alone t _ _
    on false = tt
  by : (b : Nat) → Ordered (rows e m t b c)
  by zero    = one-row 0
  by (suc b) = joined (row e m t c (suc b)) (rows e m t b c) (one-row (suc b)) (by b)
    λ v w i j → inl (subst (suc (fst w) ≤_) (fst (row-to e m t c (suc b) v i)) (fst (rows-to e m t c b w j)))

------------------------------------------------------------------------
-- What the draws return: the solutions that the fuel pays for

module _ (e m t b c fuel : Nat) where

  request-to : (w : Nat × Nat) → w ∈ answers (request e m t b c fuel) → Solves e m t b c w × (price b c w ≤ fuel)
  request-to w i = outer (draw-price _ fuel b w i)
    where
    Good : Nat × Nat → Set
    Good z = Solves e m t b c z × (price b c z ≤ fuel)
    inner : (u g : Nat) → u ≤ b → fuel ≡ g + toll b u → (Σ Nat λ v → Σ Nat λ h → (v ≤ c) × (g ≡ h + toll c v) × (w ∈ answers (matching t (amount e m u v) (u , v)))) → Good w
    inner u g l p (v , h , k , q , j) = subst Good (snd found) ((l , k , sym (fst found)) , subst (price b c (u , v) ≤_) (sym whole) (more h (price b c (u , v))))
      where
      found : (t ≡ amount e m u v) × ((u , v) ≡ w)
      found = matching-to t (amount e m u v) (u , v) j
      whole : fuel ≡ h + price b c (u , v)
      whole = trans p (trans (cong (_+ toll b u) q) (arrange (h ∷ toll c v ∷ toll b u ∷ []) (# 0 ⊕ # 1 ⊕ # 2) (# 0 ⊕ (# 2 ⊕ # 1)) refl))
    outer : (Σ Nat λ u → Σ Nat λ g → (u ≤ b) × (fuel ≡ g + toll b u) × (w ∈ answers (draw g c λ v _ → matching t (amount e m u v) (u , v)))) → Good w
    outer (u , g , l , p , j) = inner u g l p (draw-price _ g c w j)

  request-from : (w : Nat × Nat) → Solves e m t b c w → price b c w ≤ fuel → w ∈ answers (request e m t b c fuel)
  request-from (u , v) (l , k , s) p = by (rest (price b c (u , v)) fuel p)
    where
    by : (Σ Nat λ h → price b c (u , v) + h ≡ fuel) → (u , v) ∈ answers (request e m t b c fuel)
    by (h , q) = drawn-from _ fuel b (u , h + toll c v , l , first , drawn-from _ _ c (v , h , k , second , subst (λ z → (u , v) ∈ answers (matching t z (u , v))) (sym s) (matching-from t (u , v))))
      where
      first : fuel + u ≡ (h + toll c v) + (b + sign u)
      first = trans (cong (_+ u) (sym q)) (trans (arrange (toll b u ∷ toll c v ∷ h ∷ u ∷ []) (# 0 ⊕ # 1 ⊕ # 2 ⊕ # 3) ((# 2 ⊕ # 1) ⊕ (# 3 ⊕ # 0)) refl)
        (cong ((h + toll c v) +_) (toll-whole b u l)))
      second : (h + toll c v) + v ≡ h + (c + sign v)
      second = trans (arrange (h ∷ toll c v ∷ v ∷ []) (# 0 ⊕ # 1 ⊕ # 2) (# 0 ⊕ (# 2 ⊕ # 1)) refl) (cong (h +_) (toll-whole c v k))

  request-status : status (request e m t b c fuel) ≡ ended ((b + c) ≤ᵇ fuel)
  request-status = draw-status _ c fuel b λ u g →
    trans (draw-status _ 0 g c λ v _ → matching-status t (amount e m u v) (u , v)) (cong (λ n → ended (n ≤ᵇ g)) (+-zero c))

  request-ordered : Ordered (answers (request e m t b c fuel))
  request-ordered = in-order _ fuel b
    (λ u g → in-order _ g c (λ v _ → alone t (amount e m u v) (u , v))
      λ v _ v′ _ y z l i j → subst (λ a → Before a z) (snd (matching-to t _ (u , v) i)) (subst (Before (u , v)) (snd (matching-to t _ (u , v′) j)) (inr (refl , l))))
    λ u g u′ g′ y z l i j → inl (subst (suc (fst z) ≤_) (first-of u g y i) (subst (λ a → suc a ≤ u) (first-of u′ g′ z j) l))
    where
    first-of : (u g : Nat) (w : Nat × Nat) → w ∈ answers (draw g c λ v _ → matching t (amount e m u v) (u , v)) → u ≡ fst w
    first-of u g w i = let v , h , l , q , j = drawn-to _ g c i in cong fst (snd (matching-to t _ (u , v) j))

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

-- The same list, in the same order, for every fuel
request-rows : (e m t b c fuel : Nat) → answers (request e m t b c fuel) ≡ sift (within (price b c) fuel) (rows e m t b c)
request-rows e m t b c fuel = one-order _ _ (request-ordered e m t b c fuel) (sift-ordered _ _ (rows-ordered e m t b c))
  (λ w i → let s , p = request-to e m t b c fuel w i in in-sift-from (price b c) fuel w (rows e m t b c) (rows-from e m t c b w s) p)
  (λ w i → let j , p = in-sift-to (price b c) fuel w (rows e m t b c) i in request-from e m t b c fuel w (rows-to e m t c b w j) p)

------------------------------------------------------------------------
-- The other coin first: the same solutions from the other end

swap : Nat × Nat → Nat × Nat
swap (u , v) = v , u

mapped : {A B : Set} → (A → B) → List A → List B
mapped f []       = []
mapped f (v ∷ vs) = f v ∷ mapped f vs

in-mapped : {A B : Set} (f : A → B) {v : A} (vs : List A) → v ∈ vs → f v ∈ mapped f vs
in-mapped f (w ∷ vs) (inl e) = inl (cong f e)
in-mapped f (w ∷ vs) (inr i) = inr (in-mapped f vs i)

from-mapped : (v : Nat × Nat) (vs : List (Nat × Nat)) → v ∈ mapped swap vs → swap v ∈ vs
from-mapped v (w ∷ vs) (inl e) = inl (cong swap e)
from-mapped v (w ∷ vs) (inr i) = inr (from-mapped v vs i)

swapped-solves : (e m t b c : Nat) (w : Nat × Nat) → Solves e m t b c w → Solves m e t c b (swap w)
swapped-solves e m t b c (u , v) (l , k , s) = k , l , trans (+-comm (suc m * v) (suc e * u)) s

swapped-price : (b c : Nat) (w : Nat × Nat) → price c b (swap w) ≡ price b c w
swapped-price b c (u , v) = +-comm (toll c v) (toll b u)

private
  in-backwards : {v : Nat × Nat} (vs : List (Nat × Nat)) → v ∈ backwards vs → v ∈ vs
  in-backwards (w ∷ vs) i = by (∈-++⁻ (backwards vs) i)
    where
    by : _ ⊎ _ → _
    by (inl j)       = inr (in-backwards vs j)
    by (inr (inl q)) = inl q
  to-backwards : {v : Nat × Nat} (vs : List (Nat × Nat)) → v ∈ vs → v ∈ backwards vs
  to-backwards (w ∷ vs) (inl q) = ∈-++ʳ (backwards vs) (inl q)
  to-backwards (w ∷ vs) (inr i) = ∈-++ˡ (backwards vs) (to-backwards vs i)

  mapped-++ : (vs ws : List (Nat × Nat)) → mapped swap (vs ++ ws) ≡ mapped swap vs ++ mapped swap ws
  mapped-++ []       ws = refl
  mapped-++ (v ∷ vs) ws = cong (swap v ∷_) (mapped-++ vs ws)

  -- Of two solutions the one with less u has more v.
  other-way : (e m t b c : Nat) (v w : Nat × Nat) → Solves e m t b c v → Solves e m t b c w → Before v w → Before (swap w) (swap v)
  other-way e m t b c (u , v) (u′ , v′) (_ , _ , s) (_ , _ , s′) (inl l) = inl (by (v′ ≤ᵇ v) (tested v′ v))
    where
    by : (d : Bool) → Means v′ v d → suc v ≤ v′
    by false k = k
    by true  k = ⊥-elim (never t (subst (_≤ t) (cong suc s′) (subst (suc (amount e m u′ v′) ≤_) s (+-mono (suc (suc e * u′)) (suc e * u) (suc m * v′) (suc m * v) less (up m k)))))
      where
      up : (m : Nat) → v′ ≤ v → suc m * v′ ≤ suc m * v
      up m k = subst (suc m * v′ ≤_) (turn v (suc m)) (subst (_≤ v * suc m) (turn v′ (suc m)) (*-mono (suc m) v′ v k))
      less : suc (suc e * u′) ≤ suc e * u
      less = +-mono (suc u′) u (e * u′) (e * u) l (subst (e * u′ ≤_) (turn u e) (subst (_≤ u * e) (turn u′ e) (*-mono e u′ u (≤-trans u′ (suc u′) u (later u′) l))))
  other-way e m t b c (u , v) (u′ , v′) (_ , _ , s) (_ , _ , s′) (inr (q , l)) = ⊥-elim (never (v′ * suc m) (≤-trans (suc (v′ * suc m)) (v * suc m) (v′ * suc m)
      (≤-trans (suc (v′ * suc m)) (suc v′ * suc m) (v * suc m) (+-mono 1 (suc m) (v′ * suc m) (v′ * suc m) tt (≤-refl (v′ * suc m))) (*-mono (suc m) (suc v′) v l))
      (reflexive (trans (turn v (suc m)) (trans same (turn (suc m) v′))))))
    where
    same : suc m * v ≡ suc m * v′
    same = +-cancel (suc e * u) (trans s (trans (sym s′) (cong (λ z → suc e * z + suc m * v′) (sym q))))

  backwards-ordered : (e m t b c : Nat) (vs : List (Nat × Nat)) → ((w : Nat × Nat) → w ∈ vs → Solves e m t b c w) → Ordered vs → Ordered (mapped swap (backwards vs))
  backwards-ordered e m t b c []       h o       = tt
  backwards-ordered e m t b c (v ∷ vs) h (l , o) = subst Ordered (sym (mapped-++ (backwards vs) (v ∷ [])))
    (joined (mapped swap (backwards vs)) (swap v ∷ []) (backwards-ordered e m t b c vs (λ w i → h w (inr i)) o) ((λ w ()) , tt) earlier)
    where
    earlier : (x y : Nat × Nat) → x ∈ mapped swap (backwards vs) → y ∈ (swap v ∷ []) → Before x y
    earlier x y i (inl q) = subst (Before x) q (other-way e m t b c v (swap x) (h v (inl refl)) (h (swap x) (inr j)) (l (swap x) j))
      where
      j : swap x ∈ vs
      j = in-backwards vs (from-mapped x (backwards vs) i)

-- At every fuel the draws in the other order return the same answers, and exactly reversed.
request-turned : (e m t b c fuel : Nat) → answers (request m e t c b fuel) ≡ mapped swap (backwards (answers (request e m t b c fuel)))
request-turned e m t b c fuel = one-order _ _ (request-ordered m e t c b fuel)
  (backwards-ordered e m t b c (answers (request e m t b c fuel)) (λ w i → fst (request-to e m t b c fuel w i)) (request-ordered e m t b c fuel))
  (λ w i → let s , p = request-to m e t c b fuel w i in in-mapped swap (backwards (answers (request e m t b c fuel)))
     (to-backwards (answers (request e m t b c fuel)) (request-from e m t b c fuel (swap w) (swapped-solves m e t c b w s) (subst (_≤ fuel) (sym (swapped-price c b w)) p))))
  (λ w i → let s , p = request-to e m t b c fuel (swap w) (in-backwards (answers (request e m t b c fuel)) (from-mapped w _ i)) in
     request-from m e t c b fuel w (swapped-solves e m t b c (swap w) s) (subst (_≤ fuel) (sym (swapped-price b c (swap w))) p))
