{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13D, the general theorem: the two draws of CA13D.Draws, with their cuts, return exactly
-- the interval of CA13D.Threshold, in its order; and their status is a separate comparison.
module CA13D.General where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic
open import CA13D.Draws
open import CA13D.Threshold

steps : Nat → Nat → List Nat
steps first zero        = []
steps first (suc count) = first ∷ steps (suc first) count

coins : Span → List Nat
coins none               = []
coins (span first _ count) = steps first count

pay : (m t y : Nat) → Nat × Nat
pay m t y = t - y * suc m , y

pays : (m t : Nat) → List Nat → List (Nat × Nat)
pays m t []       = []
pays m t (y ∷ ys) = pay m t y ∷ pays m t ys

payments : (m t : Nat) → Span → List (Nat × Nat)
payments m t s = pays m t (coins s)

------------------------------------------------------------------------
-- A span as a list

steps-to : (a n y : Nat) → y ∈ steps a n → (a ≤ y) × (suc y ≤ a + n)
steps-to a (suc n) y (inl e) = subst (a ≤_) e (≤-refl a) , subst (λ z → suc z ≤ a + suc n) e (subst (suc a ≤_) (sym (+-suc a n)) (subst (a ≤_) (+-comm n a) (more n a)))
steps-to a (suc n) y (inr i) = let l , h = steps-to (suc a) n y i in ≤-trans a (suc a) y (≤-suc a a (≤-refl a)) l , subst (suc y ≤_) (sym (+-suc a n)) h

steps-from : (a n y : Nat) → a ≤ y → suc y ≤ a + n → y ∈ steps a n
steps-from a zero    y l h = never y (≤-trans (suc y) a y (subst (suc y ≤_) (+-zero a) h) l)
steps-from a (suc n) y l h = by (splits a y l)
  where
  by : (a ≡ y) ⊎ (suc a ≤ y) → y ∈ steps a (suc n)
  by (inl e) = inl e
  by (inr s) = inr (steps-from (suc a) n y s (subst (suc y ≤_) (+-suc a n) h))

coins-to : (s : Span) → Proper s → (y : Nat) → y ∈ coins s → Within s y
coins-to none               p       y ()
coins-to (span a last n) (_ , e) y i = let l , h = steps-to a n y i in l , subst (suc y ≤_) e h

coins-from : (s : Span) → Proper s → (y : Nat) → Within s y → y ∈ coins s
coins-from none               p       y ()
coins-from (span a last n) (_ , e) y (l , h) = steps-from a n y l (subst (suc y ≤_) (sym e) h)

pays-to : (m t : Nat) (ys : List Nat) (v : Nat × Nat) → v ∈ pays m t ys → (snd v ∈ ys) × (pay m t (snd v) ≡ v)
pays-to m t (y ∷ ys) v (inl e) = inl (cong snd e) , subst (λ w → pay m t (snd w) ≡ w) e refl
pays-to m t (y ∷ ys) v (inr i) = let j , e = pays-to m t ys v i in inr j , e

pays-from : (m t : Nat) (ys : List Nat) (y : Nat) → y ∈ ys → pay m t y ∈ pays m t ys
pays-from m t (z ∷ ys) y (inl e) = inl (cong (pay m t) e)
pays-from m t (z ∷ ys) y (inr i) = inr (pays-from m t ys y i)

-- With one coin more there are fewer ones, as long as the coins fit in t.
falls : (m t y z : Nat) → suc y ≤ z → z * suc m ≤ t → suc (t - z * suc m) ≤ t - y * suc m
falls m t y z l d = ≤-trans (suc (t - z * q)) (q + (t - z * q)) (t - y * q) (+-mono 1 q (t - z * q) (t - z * q) tt (≤-refl (t - z * q)))
  (≤-cancel (y * q) (q + (t - z * q)) (t - y * q)
    (subst (y * q + (q + (t - z * q)) ≤_) (trans (restores t (z * q) d) (sym (restores t (y * q) d′)))
      (subst (_≤ z * q + (t - z * q)) (arrange (q ∷ y * q ∷ t - z * q ∷ []) (# 0 ⊕ # 1 ⊕ # 2) (# 1 ⊕ (# 0 ⊕ # 2)) refl)
        (+-mono (suc y * q) (z * q) (t - z * q) (t - z * q) (*-mono q (suc y) z l) (≤-refl (t - z * q))))))
  where
  q = suc m
  d′ : y * q ≤ t
  d′ = ≤-trans (y * q) (z * q) t (*-mono q y z (≤-trans y (suc y) z (≤-suc y y (≤-refl y)) l)) d

pays-ordered : (m t a n : Nat) → ((y : Nat) → y ∈ steps a n → y * suc m ≤ t) → Ordered (pays m t (steps a n))
pays-ordered m t a zero    h = tt
pays-ordered m t a (suc n) h = first , pays-ordered m t (suc a) n (λ y i → h y (inr i))
  where
  first : (w : Nat × Nat) → w ∈ pays m t (steps (suc a) n) → Before (pay m t a) w
  first w i = let j , e = pays-to m t (steps (suc a) n) w i in
    subst (Before (pay m t a)) e (inl (falls m t a (snd w) (fst (steps-to (suc a) n (snd w) j)) (h (snd w) (inr j))))

------------------------------------------------------------------------
-- Any span with the right members is the list of answers

listed : (m t b c fuel : Nat) (s : Span) → Proper s
       → ((y : Nat) → Within s y → Affordable m t b c fuel y) → ((y : Nat) → Affordable m t b c fuel y → Within s y)
       → answers (request m t b c fuel) ≡ payments m t s
listed m t b c fuel s w f g = one-order _ _ (request-ordered m t b c fuel) (in-order s w f) into back
  where
  in-order : (s : Span) → Proper s → ((y : Nat) → Within s y → Affordable m t b c fuel y) → Ordered (payments m t s)
  in-order none            w f = tt
  in-order (span a last n) w f = pays-ordered m t a n λ y i → fst (snd (fst (f y (coins-to (span a last n) w y i))))
  into : (v : Nat × Nat) → v ∈ answers (request m t b c fuel) → v ∈ payments m t s
  into (x , y) i = subst (λ z → (z , y) ∈ payments m t s) (sym x≡) (pays-from m t (coins s) y (coins-from s w y (g y (feas
    , subst (λ z → charge m b c z y ≤ t + fuel) x≡ cost))))
    where
    solves = fst (request-to m t b c fuel x y i)
    cost   = snd (request-to m t b c fuel x y i)
    feas   = fst (feasible m t b c x y solves)
    x≡     = snd (feasible m t b c x y solves)
  back : (v : Nat × Nat) → v ∈ payments m t s → v ∈ answers (request m t b c fuel)
  back v i = subst (_∈ answers (request m t b c fuel)) (snd (pays-to m t (coins s) v i)) (request-from m t b c fuel _ (snd v)
    (solution m t b c (snd v) (fst a) , snd a))
    where
    a : Affordable m t b c fuel (snd v)
    a = f (snd v) (coins-to s w (snd v) (fst (pays-to m t (coins s) v i)))

private
  both≡ : {A : Set} {xs ys : List A} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  both≡ {xs = xs} {p = p} e d = trans (cong (λ ys → outcome ys p) e) (cong (outcome _) d)

-- The answer without a search. The status looks at the bounds and the budget and not at the span.
answer : (p t b c fuel : Nat) → Outcome (Nat × Nat)
answer p t b c fuel = outcome (payments (suc p) t (affordable p t b c fuel)) (ended ((b + c) ≤ᵇ fuel))

-- For every coin worth 2 or more, every target, both bounds and every budget.
general : (p t b c fuel : Nat) → request (suc p) t b c fuel ≡ answer p t b c fuel
general p t b c fuel = both≡
  (listed (suc p) t b c fuel (affordable p t b c fuel) (proper p t b c fuel) (sound p t b c fuel) (complete p t b c fuel))
  (request-status (suc p) t b c fuel)

-- For every coin, one worth 1 too: a budget that covers both bounds pays for all solutions.
covered : (m t b c fuel : Nat) → b + c ≤ fuel → request m t b c fuel ≡ outcome (payments m t (solutions m t b c)) exhausted
covered m t b c fuel l = both≡
  (listed m t b c fuel (solutions m t b c) whole (λ y i → let f = solutions-to m t b c y i in f , cheap y f) (λ y a → solutions-from m t b c y (fst a)))
  (trans (request-status m t b c fuel) (cong ended (test-true (b + c) fuel l)))
  where
  whole : Proper (solutions m t b c)
  whole = by (lowest m t b ≤ᵇ highest m t c) (tested (lowest m t b) (highest m t c))
    where
    by : (d : Bool) → Means (lowest m t b) (highest m t c) d → Proper (choose d (upto (lowest m t b) (highest m t c)) none)
    by true  k = k , trans (+-suc (lowest m t b) _) (cong suc (restores (highest m t c) (lowest m t b) k))
    by false _ = tt
  small : (n : Nat) → sign n ≤ n
  small zero    = tt
  small (suc n) = tt
  cheap : (y : Nat) → Feasible m t b c y → due m t b c y ≤ t + fuel
  cheap y f = subst (due m t b c y ≤_) (+-comm fuel t) (+-mono (b + c) fuel _ t l
    (subst (y * m + (sign x + sign y) ≤_) total (+-mono (y * m) (y * m) (sign x + sign y) (x + y) (≤-refl (y * m)) (+-mono (sign x) x (sign y) y (small x) (small y)))))
    where
    x = t - y * suc m
    total : y * m + (x + y) ≡ t
    total = trans (arrange (y * m ∷ x ∷ y ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 2 ⊕ # 0)) refl)
      (trans (cong (x +_) (sym (*-suc y m))) (snd (snd (solution m t b c y f))))

-- The count is the number of answers.
size : {A : Set} → List A → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

count : Span → Nat
count none         = 0
count (span _ _ n) = n

counted : (m t : Nat) (s : Span) → size (payments m t s) ≡ count s
counted m t none         = refl
counted m t (span a _ n) = steps-size a n
  where
  steps-size : (a n : Nat) → size (pays m t (steps a n)) ≡ n
  steps-size a zero    = refl
  steps-size a (suc n) = cong suc (steps-size (suc a) n)
