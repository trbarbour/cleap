{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18D, the same rows listed by key. One bit for each different open key, in the order
-- in which the keys come first, is spread over the positions. The list of these rows, `false`
-- first in each key, is the list by positions. And the case that CA14C has already.
module CA18D.Keyed where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA18D.Word
open import CA18D.Paths
open import CA18D.Order

private variable
  A B : Set

------------------------------------------------------------------------
-- Spreading

assign : (is : List ID) → Bits (length is) → Decisions
assign []       _       = []
assign (i ∷ is) (b , σ) = (i , b) ∷ assign is σ

bit-of : Maybe Bool → Bool
bit-of (just b) = b
bit-of nothing  = false                                  -- for no key of the vector, see `none-missing`

-- Each position has the bit of its key, wherever it stands.
values : (n : Nat) → Decisions → Keys n → Bits n
values zero    ε _        = tt
values (suc n) ε (i , is) = bit-of (decided i ε) , values n ε is

spread : (n : Nat) (δ : Decisions) (ks : Keys n) → Bits (need n δ ks) → Bits n
spread n δ ks σ = values n (δ ++ assign (open-keys n (shut δ) ks) σ) ks

------------------------------------------------------------------------
-- By key is by position.

private
  map-cong : {f g : A → B} → ((x : A) → f x ≡ g x) → (xs : List A) → map f xs ≡ map g xs
  map-cong e []       = refl
  map-cong e (x ∷ xs) = cons (e x) (map-cong e xs)
    where
    cons : {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    cons refl refl = refl

  map-map : {C : Set} (f : B → C) (g : A → B) (xs : List A) → map f (map g xs) ≡ map (λ x → f (g x)) xs
  map-map f g []       = refl
  map-map f g (x ∷ xs) = cong (f (g x) ∷_) (map-map f g xs)

  map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
  map-++ f []       ys = refl
  map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

  appended : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  appended refl refl = refl

  found : (i : ID) {b : Bool} (δ ε : Decisions) → decided i δ ≡ just b → decided i (δ ++ ε) ≡ just b
  found i ((j , c) ∷ δ) ε e with sameID i j
  ... | true  = e
  ... | false = found i δ ε e

  not-found : (i : ID) (δ ε : Decisions) → decided i δ ≡ nothing → decided i (δ ++ ε) ≡ decided i ε
  not-found i []            ε e = refl
  not-found i ((j , c) ∷ δ) ε e with sameID i j
  not-found i ((j , c) ∷ δ) ε () | true
  ... | false = not-found i δ ε e

  at-head : (i : ID) (b : Bool) (ε : Decisions) → decided i ((i , b) ∷ ε) ≡ just b
  at-head i b ε with sameID i i | sameID-self i
  ... | true  | _  = refl

  skipped : (j i : ID) (b : Bool) (ε : Decisions) → sameID j i ≡ false → decided j ((i , b) ∷ ε) ≡ decided j ε
  skipped j i b ε e with sameID j i
  skipped j i b ε () | true
  ... | false = refl

  -- An open key may be decided before or after the others.
  moved : (i : ID) (b : Bool) (δ ε : Decisions) → decided i δ ≡ nothing → (j : ID) → decided j ((i , b) ∷ (δ ++ ε)) ≡ decided j (δ ++ ((i , b) ∷ ε))
  moved i b δ ε u j with sameID j i in e
  ... | true  = sym (trans (cong (λ k → decided k (δ ++ ((i , b) ∷ ε))) (sameID-sound j i e)) (trans (not-found i δ _ u) (at-head i b ε)))
  ... | false = past δ
    where
    past : (δ : Decisions) → decided j (δ ++ ε) ≡ decided j (δ ++ ((i , b) ∷ ε))
    past [] = sym (skipped j i b ε e)
    past ((k , c) ∷ δ) with sameID j k
    ... | true  = refl
    ... | false = past δ

  values-cong : (n : Nat) (ε ε′ : Decisions) → ((j : ID) → decided j ε ≡ decided j ε′) → (ks : Keys n) → values n ε ks ≡ values n ε′ ks
  values-cong zero    ε ε′ e _        = refl
  values-cong (suc n) ε ε′ e (i , is) = pair (cong bit-of (e i)) (values-cong n ε ε′ e is)

  spread-by : (n : Nat) (δ : Decisions) (ks : Keys n) (os : List ID) → Bits (length os) → Bits n
  spread-by n δ ks os σ = values n (δ ++ assign os σ) ks

  walk-spread : (n : Nat) (δ : Decisions) (s : ID → Bool) → ((j : ID) → s j ≡ shut δ j) → (ks : Keys n)
              → map (spread-by n δ ks (open-keys n s ks)) (rows (length (open-keys n s ks))) ≡ walk n δ ks
  walk-spread zero    δ s h _        = refl
  walk-spread (suc n) δ s h (i , is) = go (decided i δ) refl (s i) (h i)
    where
    -- `open-keys` and `walk` look at the same decision.
    go : (m : Maybe Bool) → decided i δ ≡ m → (c : Bool) → c ≡ known (decided i δ)
       → map (spread-by (suc n) δ (i , is) (open-keysC c n s i is)) (rows (length (open-keysC c n s i is))) ≡ walkC m n δ i is
    go (just b) u false e = ⊥-elim (absurd (trans e (cong known u)))
      where
      absurd : false ≡ true → ⊥
      absurd ()
    go nothing  u true  e = ⊥-elim (absurd (trans e (cong known u)))
      where
      absurd : true ≡ false → ⊥
      absurd ()
    go (just b) u true  e = trans
      (map-cong (λ σ → cong (_, values n (δ ++ assign os σ) is) (cong bit-of (found i δ (assign os σ) u))) (rows (length os)))
      (trans (sym (map-map (b ,_) (spread-by n δ is os) (rows (length os)))) (cong (map (b ,_)) (walk-spread n δ s h is)))
      where os = open-keys n s is
    go nothing  u false e = trans (map-++ whole (map (false ,_) (rows (length os))) _) (appended (side false) (side true))
      where
      s′ : ID → Bool
      s′ j = sameID j i || s j
      os = open-keys n s′ is
      whole = spread-by (suc n) δ (i , is) (i ∷ os)
      side : (b : Bool) → map whole (map (b ,_) (rows (length os))) ≡ map (b ,_) (walk n ((i , b) ∷ δ) is)
      side b = trans (map-map whole (b ,_) (rows (length os))) (trans
        (map-cong (λ σ → pair (cong bit-of (trans (not-found i δ _ u) (at-head i b (assign os σ))))
                              (sym (values-cong n _ _ (moved i b δ (assign os σ) u) is))) (rows (length os)))
        (trans (sym (map-map (b ,_) (spread-by n ((i , b) ∷ δ) is os) (rows (length os))))
          (cong (map (b ,_)) (walk-spread n ((i , b) ∷ δ) s′ (λ j → trans (cong (sameID j i ||_) (h j)) (sym (shut-more i b δ j))) is))))

by-key : (n : Nat) (δ : Decisions) (ks : Keys n) → map (spread n δ ks) (rows (need n δ ks)) ≡ fitting n δ ks
by-key n δ ks = trans (walk-spread n δ (shut δ) (λ _ → refl) ks) (walk-fitting n δ ks)

-- Every key of the vector has a bit, so the default in `bit-of` is never used.
none-missing : (n : Nat) (δ : Decisions) (ks : Keys n) (σ : Bits (need n δ ks)) (x : Var n)
             → decided (key-at n ks x) (δ ++ assign (open-keys n (shut δ) ks) σ) ≡ nothing → ⊥
none-missing n δ ks σ x = go (decided i δ) refl
  where
  i = key-at n ks x
  assigned : (os : List ID) (σ : Bits (length os)) → i ∈ os → decided i (assign os σ) ≡ nothing → ⊥
  assigned (j ∷ os) (b , σ) m e with sameID i j in q
  assigned (j ∷ os) (b , σ) m       () | true
  assigned (j ∷ os) (b , σ) (inl h) e  | false with trans (sym (trans (cong (sameID i) h) (sameID-self i))) q
  ... | ()
  assigned (j ∷ os) (b , σ) (inr m) e  | false = assigned os σ m e
  go : (m : Maybe Bool) → decided i δ ≡ m → decided i (δ ++ assign (open-keys n (shut δ) ks) σ) ≡ nothing → ⊥
  go (just b) u e with trans (sym (found i δ _ u)) e
  ... | ()
  go nothing  u e = assigned _ σ (open-listed n (shut δ) ks x (cong known u)) (trans (sym (not-found i δ _ u)) e)

------------------------------------------------------------------------
-- Lexicographic order, defined apart from the lists

Less : (n : Nat) → Bits n → Bits n → Set
Less zero    _       _       = ⊥
Less (suc n) (a , σ) (b , τ) = ((a ≡ false) × (b ≡ true)) ⊎ ((a ≡ b) × Less n σ τ)

All : (A → Set) → List A → Set
All P []       = ⊤
All P (x ∷ xs) = P x × All P xs

-- Each member is before all later ones.
Rising : (n : Nat) → List (Bits n) → Set
Rising n []       = ⊤
Rising n (ρ ∷ ρs) = All (Less n ρ) ρs × Rising n ρs

private
  all-map : {P : B → Set} {Q : A → Set} (f : A → B) → ((x : A) → Q x → P (f x)) → (xs : List A) → All Q xs → All P (map f xs)
  all-map f h []       q       = tt
  all-map f h (x ∷ xs) (p , q) = h x p , all-map f h xs q

  all-any : {P : A → Set} → ((x : A) → P x) → (xs : List A) → All P xs
  all-any h []       = tt
  all-any h (x ∷ xs) = h x , all-any h xs

  all-++ : {P : A → Set} (xs ys : List A) → All P xs → All P ys → All P (xs ++ ys)
  all-++ []       ys p       q = q
  all-++ (x ∷ xs) ys (h , p) q = h , all-++ xs ys p q

  all-select : {P : A → Set} (p : A → Bool) (xs : List A) → All P xs → All P (select p xs)
  all-select p []       q       = tt
  all-select p (x ∷ xs) (h , q) with p x
  ... | true  = h , all-select p xs q
  ... | false = all-select p xs q

rows-rise : (n : Nat) → Rising n (rows n)
rows-rise zero    = tt , tt
rows-rise (suc n) = go (rows n) (rows-rise n)
  where
  half : (b : Bool) (ρs : List (Bits n)) → Rising n ρs → Rising (suc n) (map (b ,_) ρs)
  half b []       r       = tt
  half b (ρ ∷ ρs) (h , r) = all-map (b ,_) (λ _ l → inr (refl , l)) ρs h , half b ρs r
  go : (ρs : List (Bits n)) → Rising n ρs → Rising (suc n) (map (false ,_) ρs ++ map (true ,_) (rows n))
  go []       r       = half true (rows n) (rows-rise n)
  go (ρ ∷ ρs) (h , r) = all-++ (map (false ,_) ρs) _ (all-map (false ,_) (λ _ l → inr (refl , l)) ρs h)
    (all-map {Q = λ _ → ⊤} (true ,_) (λ _ _ → inl (refl , refl)) (rows n) (all-any (λ _ → tt) (rows n))) , go ρs r

select-rise : (n : Nat) (p : Bits n → Bool) (ρs : List (Bits n)) → Rising n ρs → Rising n (select p ρs)
select-rise n p []       r       = tt
select-rise n p (ρ ∷ ρs) (h , r) with p ρ
... | true  = all-select p ρs h , select-rise n p ρs r
... | false = select-rise n p ρs r

-- So the full rows come back in rising order, whatever the keys are.
answers-rise : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) → Rising n (consistent-models n δ ks gs)
answers-rise n δ ks gs = select-rise n _ (models n gs) (select-rise n _ (rows n) (rows-rise n))

------------------------------------------------------------------------
-- The hypothesis of CA14C: distinct keys, none of them decided

private
  open _≅_

  all-kept : (p : A → Bool) → ((x : A) → p x ≡ true) → (xs : List A) → select p xs ≡ xs
  all-kept p e []       = refl
  all-kept p e (x ∷ xs) = trans (cong (λ b → keep-if b x (select p xs)) (e x)) (cong (x ∷_) (all-kept p e xs))

  full : (n : Nat) (δ : Decisions) (s : ID → Bool) → ((j : ID) → s j ≡ shut δ j) → (ks : Keys n) → Distinct n ks → Undecided n δ ks
       → length (open-keys n s ks) ≡ n
  full zero    δ s h _        d       u       = refl
  full (suc n) δ s h (i , is) (a , d) (u , w) = trans (cong (λ c → length (open-keysC c n s i is)) (trans (h i) (cong known u)))
    (cong suc (full n ((i , false) ∷ δ) _ (λ j → trans (cong (sameID j i ||_) (h j)) (sym (shut-more i false δ j))) is d (still-undecided n i false δ is a w)))

-- Then every draw costs one unit, and every row is consistent.
distinct-need : (n : Nat) (δ : Decisions) (ks : Keys n) → Distinct n ks → Undecided n δ ks → need n δ ks ≡ n
distinct-need n δ ks = full n δ (shut δ) (λ _ → refl) ks

distinct-models : (n : Nat) (δ : Decisions) (ks : Keys n) → Distinct n ks → Undecided n δ ks → (gs : Guards n)
                → consistent-models n δ ks gs ≡ models n gs
distinct-models n δ ks d u gs = all-kept _ (λ ρ → from (consistent≅ n δ ks ρ) (fits→ n δ ks ρ (from (fits n δ ks d u ρ) tt))) (models n gs)

-- Never more than one unit for a position
need-bound : (n : Nat) (δ : Decisions) (ks : Keys n) → need n δ ks ≤ n
need-bound n δ ks = go n (shut δ) ks
  where
  step : (m n : Nat) → m ≤ n → m ≤ suc n
  step zero    n       p = tt
  step (suc m) (suc n) p = step m n p
  go  : (n : Nat) (s : ID → Bool) (ks : Keys n) → length (open-keys n s ks) ≤ n
  goC : (c : Bool) (n : Nat) (s : ID → Bool) (i : ID) (is : Keys n) → length (open-keysC c n s i is) ≤ suc n
  go zero    s _        = tt
  go (suc n) s (i , is) = goC (s i) n s i is
  goC true  n s i is = step (length (open-keys n s is)) n (go n s is)
  goC false n s i is = go n _ is
