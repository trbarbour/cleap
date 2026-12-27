{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25L: the enumeration has exactly the bounded solutions, in the order of the draws,
-- for all worths above 0, with or without a common divisor. No divisor is computed or named.
module CA25L.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound; exact)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws using (Before; Ordered; ended)
open import CA24G.Price using (price)
open import CA24G.Runs using (within; sift; front; end)
open import CA25L.Draws
open import CA25L.Direction
open import CA25L.Enumerate

private
  only-one : (m n : Nat) → m ≤ n → n ≤ m → m ≡ n
  only-one zero    zero    p q = refl
  only-one (suc m) (suc n) p q = cong suc (only-one m n p q)

  below : (k n : Nat) → k ≤ n → (n - k) + k ≡ n
  below k n l = trans (+-comm (n - k) k) (restores n k l)

  less : (p x : Nat) → suc p ≤ x → suc (x - suc p) ≤ x
  less p x l = subst (suc (x - suc p) ≤_) (restores x (suc p) l) (more p (x - suc p))

module _ (e m : Nat) where
  open Coins e m

  -- Worth the same as some coins of the second kind
  Exact : Nat → Set
  Exact k = Σ Nat λ j → k * suc e ≡ j * suc m

  private
    exact-means : (k : Nat) → (d : Bool) → d ≡ exact k → Means (k * suc e) (quotient (k * suc e) m * suc m) d
    exact-means k d r = subst (Means (k * suc e) (quotient (k * suc e) m * suc m)) (sym r) (tested (k * suc e) (quotient (k * suc e) m * suc m))

    -- If the quotient is as much, it is exact, and otherwise nothing is.
    is-exact : (n : Nat) → n ≤ quotient n m * suc m → n ≡ quotient n m * suc m
    is-exact n l = only-one n (quotient n m * suc m) l (quotient-fits n m (quotient n m) (≤-refl (quotient n m)))

    not-exact : (n j : Nat) → suc (quotient n m * suc m) ≤ n → n ≡ j * suc m → ⊥
    not-exact n j l q = never (quotient n m * suc m) (≤-trans (suc (quotient n m * suc m)) n (quotient n m * suc m) l
      (subst (_≤ quotient n m * suc m) (sym q) (*-mono (suc m) j (quotient n m) (quotient-greatest n m j (subst (_≤ n) q (≤-refl n))))))

    Least : Nat → Nat → Set
    Least k p = Exact (suc p) × ((i : Nat) → suc k ≤ i → Exact i → suc p ≤ i)

    least-right : (n k : Nat) → n + k ≡ m → Least k (least-from n k)
    least-right zero    k q = (suc e , trans (cong (λ u → suc u * suc e) q) (turn (suc m) (suc e))) , λ i l _ → l
      where
      turn : (a b : Nat) → a * b ≡ b * a
      turn a zero    = none a
        where
        none : (a : Nat) → a * 0 ≡ 0
        none zero    = refl
        none (suc a) = none a
      turn a (suc b) = trans (*-suc a b) (cong (a +_) (turn a b))
    least-right (suc n) k q = by (exact (suc k)) refl
      where
      by : (d : Bool) → d ≡ exact (suc k) → Least k (choose d k (least-from n (suc k)))
      by true  r = (quotient (suc k * suc e) m , is-exact (suc k * suc e) (exact-means (suc k) true r)) , λ i l _ → l
      by false r = on (least-right n (suc k) (trans (+-suc n k) q))
        where
        on : Least (suc k) (least-from n (suc k)) → Least k (least-from n (suc k))
        on (x , h) = x , λ i l w → pick i w (splits (suc k) i l)
          where
          pick : (i : Nat) → Exact i → (suc k ≡ i) ⊎ (suc (suc k) ≤ i) → suc (least-from n (suc k)) ≤ i
          pick i w (inr s) = h i s w
          pick i (j , w) (inl s) = ⊥-elim (not-exact (suc k * suc e) j (exact-means (suc k) false r) (trans (cong (_* suc e) s) w))

  -- The step is the least one there is.
  step-least : (i : Nat) → 1 ≤ i → Exact i → suc period ≤ i
  step-least = snd (least-right m 0 (+-zero m))

  step-worth : suc period * suc e ≡ gain * suc m
  step-worth = by (fst (least-right m 0 (+-zero m)))
    where
    by : Exact (suc period) → suc period * suc e ≡ gain * suc m
    by (j , w) = is-exact (suc period * suc e) (subst (_≤ gain * suc m) (sym w) (*-mono (suc m) j gain (quotient-greatest (suc period * suc e) m j (subst (_≤ suc period * suc e) w (≤-refl (suc period * suc e))))))

  module _ (t b c : Nat) where
    open Target t b c

    -- u of the first kind can be completed, whatever the bounds are.
    Free : Nat → Set
    Free u = Σ Nat λ y → amount e m u y ≡ t

    private
      top-low : top ≤ b
      top-low = fst (smaller-fits b (quotient t e) top (≤-refl top))

      top-fits : (u : Nat) → u ≤ top → u * suc e ≤ t
      top-fits u l = quotient-fits t e u (snd (smaller-fits b (quotient t e) u l))

      to-top : (x y : Nat) → x ≤ b → amount e m x y ≡ t → x ≤ top
      to-top x y l s = smaller-greatest b (quotient t e) x l (quotient-greatest t e x (subst (x * suc e ≤_) s (subst (x * suc e ≤_) (+-comm (y * suc m) (x * suc e)) (more (y * suc m) (x * suc e)))))

      makes-means : (u : Nat) (d : Bool) → d ≡ makes u → Means t (u * suc e + others u * suc m) d
      makes-means u d r = subst (Means t (u * suc e + others u * suc m)) (sym r) (tested t (u * suc e + others u * suc m))

      made : (u : Nat) → u ≤ top → t ≤ u * suc e + others u * suc m → amount e m u (others u) ≡ t
      made u l h = only-one (u * suc e + others u * suc m) t (subst (u * suc e + others u * suc m ≤_) (restores t (u * suc e) (top-fits u l))
        (+-mono (u * suc e) (u * suc e) (others u * suc m) (t - u * suc e) (≤-refl (u * suc e)) (quotient-fits (t - u * suc e) m (others u) (≤-refl (others u))))) h

      not-made : (u : Nat) → u ≤ top → suc (u * suc e + others u * suc m) ≤ t → Free u → ⊥
      not-made u l h (y , s) = never (u * suc e + others u * suc m) (≤-trans (suc (u * suc e + others u * suc m)) t (u * suc e + others u * suc m) h
        (subst (_≤ u * suc e + others u * suc m) s (+-mono (u * suc e) (u * suc e) (y * suc m) (others u * suc m) (≤-refl (u * suc e))
          (*-mono (suc m) y (others u) (quotient-greatest (t - u * suc e) m y (≤-cancel (u * suc e) (y * suc m) (t - u * suc e)
            (subst (_≤ u * suc e + (t - u * suc e)) (sym s) (reflexive (sym (restores t (u * suc e) (top-fits u l)))))))))))

      Looked : (n u : Nat) → Maybe Nat → Set
      Looked n u (just z) = (z ≤ u) × ((amount e m z (others z) ≡ t) × ((x : Nat) → x ≤ u → Free x → x ≤ z))
      Looked n u nothing  = (x : Nat) → x ≤ u → u ≤ x + n → Free x → ⊥

      looked : (n u : Nat) → u ≤ top → Looked n u (look n u)
      looked n u l = by (makes u) refl n u l (λ d r → makes-means u d r)
        where
        by : (d : Bool) → d ≡ makes u → (n u : Nat) → u ≤ top → ((d′ : Bool) → d′ ≡ d → Means t (u * suc e + others u * suc m) d′) → Looked n u (look-on d n u)
        by true  _ n       u       l h = ≤-refl u , made u l (h true refl) , λ x k _ → k
        by false _ zero    u       l h = λ x k k′ w → not-made u l (h false refl) (subst Free (only-one x u k (subst (u ≤_) (+-zero x) k′)) w)
        by false _ (suc n) zero    l h = λ x k _ w → not-made 0 l (h false refl) (subst Free (only-one x 0 k tt) w)
        by false _ (suc n) (suc u) l h = on (look n u) (looked n u (≤-trans u (suc u) top (≤-suc u u (≤-refl u)) l))
          where
          here : Free (suc u) → ⊥
          here = not-made (suc u) l (h false refl)
          on : (r : Maybe Nat) → Looked n u r → Looked (suc n) (suc u) r
          on (just z) (k , s , g) = ≤-suc z u k , s , λ x i w → pick x w (splits x (suc u) i)
            where
            pick : (x : Nat) → Free x → (x ≡ suc u) ⊎ (suc x ≤ suc u) → x ≤ z
            pick x w (inl q) = ⊥-elim (here (subst Free q w))
            pick x w (inr i) = g x i w
          on nothing g = λ x i i′ w → pick x w (subst (suc u ≤_) (+-suc x n) i′) (splits x (suc u) i)
            where
            pick : (x : Nat) → Free x → suc u ≤ suc (x + n) → (x ≡ suc u) ⊎ (suc x ≤ suc u) → ⊥
            pick x w i′ (inl q) = here (subst Free q w)
            pick x w i′ (inr i) = g x i i′ w

      -- A completion that lies further down can be moved up by whole steps.
      up : (r x : Nat) → x ≤ top → top ≤ x + r → Free x → Σ Nat λ z → (z ≤ top) × ((top ≤ z + period) × Free z)
      up r x l h w = by (top ≤ᵇ (x + period)) (tested top (x + period))
        where
        by : (d : Bool) → Means top (x + period) d → Σ Nat λ z → (z ≤ top) × ((top ≤ z + period) × Free z)
        by true  k = x , l , k , w
        by false k = higher r h
          where
          x⁺ = x + suc period
          room : x⁺ ≤ top
          room = subst (_≤ top) (sym (+-suc x period)) k
          moved : Free x → Free x⁺
          moved (y , s) = have (rest gain y (*-least m gain y (subst (_≤ y * suc m) step-worth (≤-cancel (x * suc e) (suc period * suc e) (y * suc m)
            (subst (_≤ x * suc e + y * suc m) (*-plus x (suc period) (suc e)) (subst (x⁺ * suc e ≤_) (sym s) (top-fits x⁺ room)))))))
            where
            have : (Σ Nat λ i → gain + i ≡ y) → Free x⁺
            have (i , q) = i , trans (cong (_+ i * suc m) (trans (*-plus x (suc period) (suc e)) (cong (x * suc e +_) step-worth)))
              (trans (+-assoc (x * suc e) (gain * suc m) (i * suc m)) (trans (cong (x * suc e +_) (trans (sym (*-plus gain i (suc m))) (cong (_* suc m) q))) s))
          higher : (r : Nat) → top ≤ x + r → Σ Nat λ z → (z ≤ top) × ((top ≤ z + period) × Free z)
          higher zero    h = ⊥-elim (never (x + period) (≤-trans (suc (x + period)) top (x + period) k (≤-trans top (x + 0) (x + period) h (+-mono x x 0 period (≤-refl x) tt))))
          higher (suc r) h = up r x⁺ room (≤-trans top (x + suc r) (x⁺ + r) h (subst (_≤ x⁺ + r) (sym (+-suc x r))
            (subst (suc (x + r) ≤_) (trans (arrange (1 ∷ x ∷ r ∷ period ∷ []) (# 3 ⊕ (# 0 ⊕ (# 1 ⊕ # 2))) (# 1 ⊕ (# 0 ⊕ # 3) ⊕ # 2) refl) refl) (more period (suc (x + r)))))) (moved w)

      -- From a solution on
      module _ (n x y : Nat) (l : x ≤ b) (s : amount e m x y ≡ t) where

        next-amount : suc period ≤ x → amount e m (x - suc period) (y + gain) ≡ t
        next-amount k = trans (cong ((x - suc period) * suc e +_) (trans (*-plus y gain (suc m)) (trans (+-comm (y * suc m) (gain * suc m)) (cong (_+ y * suc m) (sym step-worth)))))
          (trans (sym (+-assoc ((x - suc period) * suc e) (suc period * suc e) (y * suc m)))
          (trans (cong (_+ y * suc m) (trans (sym (*-plus (x - suc period) (suc period) (suc e))) (cong (_* suc e) (below (suc period) x k)))) s))

        next-low : suc period ≤ x → x - suc period ≤ b
        next-low k = ≤-trans (x - suc period) x b (≤-trans (x - suc period) (suc (x - suc period)) x (≤-suc (x - suc period) (x - suc period) (≤-refl (x - suc period))) (less period x k)) l

      Solution : Nat × Nat → Set
      Solution = Solves₂ e m t b c

      go-to : (n x y : Nat) → x ≤ b → amount e m x y ≡ t → (v : Nat × Nat) → v ∈ go n x y → Solution v × (fst v ≤ x)
      go-to n x y l s v = by (y ≤ᵇ c) (tested y c)
        where
        after : (d : Bool) → Means (suc period) x d → (n : Nat) → v ∈ more-of d n x y → Solution v × (fst v ≤ x)
        after false k n       ()
        after true  k zero    ()
        after true  k (suc n) i = on (go-to n (x - suc period) (y + gain) (next-low n x y l s k) (next-amount n x y l s k) v i)
          where
          on : Solution v × (fst v ≤ x - suc period) → Solution v × (fst v ≤ x)
          on (w , j) = w , ≤-trans (fst v) (x - suc period) x j (≤-trans (x - suc period) (suc (x - suc period)) x (≤-suc (x - suc period) (x - suc period) (≤-refl (x - suc period))) (less period x k))
        by : (d : Bool) → Means y c d → v ∈ choose d ((x , y) ∷ more-of (suc period ≤ᵇ x) n x y) [] → Solution v × (fst v ≤ x)
        by true k (inl q) = subst (λ u → Solution u × (fst u ≤ x)) q ((l , k , s) , ≤-refl x)
        by true k (inr i) = after (suc period ≤ᵇ x) (tested (suc period) x) n i
        by false k ()

      go-ordered : (n x y : Nat) → x ≤ b → amount e m x y ≡ t → Ordered (go n x y)
      go-ordered n x y l s = by (y ≤ᵇ c)
        where
        after : (d : Bool) → Means (suc period) x d → (n : Nat) → ((v : Nat × Nat) → v ∈ more-of d n x y → Before (x , y) v) × Ordered (more-of d n x y)
        after false k n       = (λ v ()) , tt
        after true  k zero    = (λ v ()) , tt
        after true  k (suc n) = (λ v i → inl (≤-trans (suc (fst v)) (suc (x - suc period)) x (snd (go-to n (x - suc period) (y + gain) low′ same′ v i)) (less period x k)))
          , go-ordered n (x - suc period) (y + gain) low′ same′
          where
          low′ = next-low n x y l s k
          same′ = next-amount n x y l s k
        by : (d : Bool) → Ordered (choose d ((x , y) ∷ more-of (suc period ≤ᵇ x) n x y) [])
        by true  = after (suc period ≤ᵇ x) (tested (suc period) x) n
        by false = tt

      go-from : (n x y : Nat) → x ≤ b → amount e m x y ≡ t → x ≤ n → (v : Nat × Nat) → Solution v → fst v ≤ x → v ∈ go n x y
      go-from n x y l s g (x′ , y′) (l′ , k′ , s′) h = by (apart e m t x y x′ y′ s s′ h)
        where
        by : (Σ Nat λ k → Σ Nat λ j → (x′ + k ≡ x) × (y + j ≡ y′) × (k * suc e ≡ j * suc m)) → (x′ , y′) ∈ go n x y
        by (k , j , p , q , w) = subst (λ d → (x′ , y′) ∈ choose d ((x , y) ∷ more-of (suc period ≤ᵇ x) n x y) []) (sym (test-true y c low)) (which k j p q w)
          where
          low : y ≤ c
          low = ≤-trans y y′ c (subst (y ≤_) q (subst (y ≤_) (+-comm j y) (more j y))) k′
          which : (k j : Nat) → x′ + k ≡ x → y + j ≡ y′ → k * suc e ≡ j * suc m → (x′ , y′) ∈ ((x , y) ∷ more-of (suc period ≤ᵇ x) n x y)
          which zero    zero    p q w = inl (trans (cong (_, y) (trans (sym p) (+-zero x′))) (cong (x′ ,_) (trans (sym (+-zero y)) q)))
          which zero    (suc j) p q ()
          which (suc k) j       p q w = inr (subst (λ d → (x′ , y′) ∈ more-of d n x y) (sym (test-true (suc period) x far)) (deeper n g))
            where
            wide : suc period ≤ suc k
            wide = step-least (suc k) tt (j , w)
            far : suc period ≤ x
            far = ≤-trans (suc period) (suc k) x wide (subst (suc k ≤_) p (more x′ (suc k)))
            deeper : (n : Nat) → x ≤ n → (x′ , y′) ∈ more-of true n x y
            deeper zero    g = ⊥-elim (never 0 (≤-trans 1 x 0 (≤-trans 1 (suc period) x tt far) g))
            deeper (suc n) g = go-from n (x - suc period) (y + gain) (next-low n x y l s far) (next-amount n x y l s far)
              (≤-trans (suc (x - suc period)) x (suc n) (less period x far) g) (x′ , y′) (l′ , k′ , s′)
              (≤-cancel (suc period) x′ (x - suc period) (subst (suc period + x′ ≤_) (sym (restores x (suc period) far)) (subst (suc period + x′ ≤_) (trans (+-comm (suc k) x′) p) (+-mono (suc period) (suc k) x′ x′ wide (≤-refl x′)))))

    -- The bounded solutions, in the order of the draws, each once
    line₂-lists : Lists e m t b c (line₂ e m t b c)
    line₂-lists = by (look period top) (looked period top (≤-refl top))
      where
      by : (r : Maybe Nat) → Looked period top r → Lists e m t b c (from-first r)
      by nothing g = tt , (λ v ()) , λ v s → ⊥-elim (absurd v s)
        where
        absurd : (v : Nat × Nat) → Solution v → ⊥
        absurd (x , y) (l , k , s) = on (up top x (to-top x y l s) (more x top) (y , s))
          where
          on : (Σ Nat λ z → (z ≤ top) × ((top ≤ z + period) × Free z)) → ⊥
          on (z , i , i′ , w) = g z i i′ w
      by (just z) (k , s , g) = go-ordered z z (others z) low s , (λ v i → fst (go-to z z (others z) low s v i))
        , λ v w → go-from z z (others z) low s (≤-refl z) v w (g (fst v) (to-top (fst v) (snd v) (fst w) (snd (snd w))) (snd v , snd (snd w)))
        where
        low : z ≤ b
        low = ≤-trans z top b k top-low

------------------------------------------------------------------------
-- The two draws, for all worths, targets, bounds and fuels

module _ (e m t b c fuel : Nat) where

  paid : Nat × Nat → Bool
  paid = within (price b c) fuel

  private
    whole : (vs : List (Nat × Nat)) → answers (request₂ e m t b c fuel) ≡ vs → request₂ e m t b c fuel ≡ outcome vs (ended ((b + c) ≤ᵇ fuel))
    whole vs q = by (request₂ e m t b c fuel) q (request₂-status e m t b c fuel)
      where
      by : (o : Outcome (Nat × Nat)) → answers o ≡ vs → status o ≡ ended ((b + c) ≤ᵇ fuel) → o ≡ outcome vs (ended ((b + c) ≤ᵇ fuel))
      by (outcome _ _) refl r = cong (outcome vs) r

  any-worths : request₂ e m t b c fuel ≡ outcome (sift paid (line₂ e m t b c)) (ended ((b + c) ≤ᵇ fuel))
  any-worths = whole _ (by-price e m t b c (line₂ e m t b c) (line₂-lists e m t b c) fuel)

  small-first-line : suc e ≤ m → request₂ e m t b c fuel ≡ outcome (front paid (line₂ e m t b c)) (ended ((b + c) ≤ᵇ fuel))
  small-first-line h = whole _ (small-first e m t b c h (line₂ e m t b c) (line₂-lists e m t b c) fuel)

  large-first-line : suc m ≤ e → request₂ e m t b c fuel ≡ outcome (end paid (line₂ e m t b c)) (ended ((b + c) ≤ᵇ fuel))
  large-first-line h = whole _ (large-first e m t b c h (line₂ e m t b c) (line₂-lists e m t b c) fuel)
